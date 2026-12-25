//! A small transformer encoder as a Metal Performance Shaders graph.
use objc2::{AnyThread, rc::Retained, runtime::ProtocolObject};
use objc2_foundation::{NSArray, NSData, NSDictionary, NSNumber};
use objc2_metal::{
    MTLBuffer, MTLCommandQueue, MTLCreateSystemDefaultDevice, MTLDevice, MTLResourceOptions,
};
use objc2_metal_performance_shaders::MPSDataType;
use objc2_metal_performance_shaders_graph::{
    MPSGraph, MPSGraphOperation, MPSGraphTensor, MPSGraphTensorData,
};
use std::ptr::NonNull;

type Tensor = Retained<MPSGraphTensor>;
type Buffer = Retained<ProtocolObject<dyn MTLBuffer>>;

#[derive(Clone, Copy)]
pub struct Shape {
    pub vocabulary: usize,
    pub length: usize,
    pub width: usize,
    pub heads: usize,
    pub layers: usize,
    pub words: usize,
    pub batch: usize,
}

fn dims(shape: &[usize]) -> Retained<NSArray<NSNumber>> {
    let numbers: Vec<_> = shape.iter().map(|&n| NSNumber::new_usize(n)).collect();
    NSArray::from_retained_slice(&numbers)
}

fn axes(axes: &[isize]) -> Retained<NSArray<NSNumber>> {
    let numbers: Vec<_> = axes.iter().map(|&n| NSNumber::new_isize(n)).collect();
    NSArray::from_retained_slice(&numbers)
}

struct Input {
    tensor: Tensor,
    data: Retained<MPSGraphTensorData>,
    buffer: Buffer,
    bytes: usize,
}

impl Input {
    fn set<T: Copy>(&self, values: &[T]) {
        assert_eq!(size_of_val(values), self.bytes);
        // The previous run has finished: every run here waits for the GPU.
        unsafe {
            let to = self.buffer.contents().as_ptr().cast::<T>();
            to.copy_from_nonoverlapping(values.as_ptr(), values.len());
        }
    }
}

struct Parameter {
    tensor: Tensor,
    shape: Vec<usize>,
    decays: bool,
}

struct Build {
    graph: Retained<MPSGraph>,
    parameters: Vec<Parameter>,
    random: Box<dyn FnMut() -> u32>,
}

// Every call here only records a node, with shapes checked by the graph.
impl Build {
    fn variable(&self, values: &[f32], shape: &[usize]) -> Tensor {
        let bytes: Vec<u8> = values.iter().flat_map(|v| v.to_le_bytes()).collect();
        let data = NSData::with_bytes(&bytes);
        unsafe {
            self.graph.variableWithData_shape_dataType_name(
                &data,
                &dims(shape),
                MPSDataType::Float32,
                None,
            )
        }
    }

    fn parameter(&mut self, shape: &[usize], scale: f32) -> Tensor {
        let n = shape.iter().product();
        let mut uniform = || ((self.random)() as f32 + 1.) / (u32::MAX as f32 + 2.);
        let values: Vec<f32> = (0..n)
            .map(|_| {
                let (a, b) = (uniform(), uniform());
                (-2. * a.ln()).sqrt() * (std::f32::consts::TAU * b).cos() * scale
            })
            .collect();
        self.record(&values, shape, scale > 0. && shape.len() > 1)
    }

    fn record(&mut self, values: &[f32], shape: &[usize], decays: bool) -> Tensor {
        let tensor = self.variable(values, shape);
        self.parameters.push(Parameter {
            tensor: tensor.clone(),
            shape: shape.into(),
            decays,
        });
        tensor
    }

    fn scalar(&self, v: f64) -> Tensor {
        unsafe {
            self.graph
                .constantWithScalar_dataType(v, MPSDataType::Float32)
        }
    }
    fn add(&self, a: &Tensor, b: &Tensor) -> Tensor {
        unsafe {
            self.graph
                .additionWithPrimaryTensor_secondaryTensor_name(a, b, None)
        }
    }
    fn sub(&self, a: &Tensor, b: &Tensor) -> Tensor {
        unsafe {
            self.graph
                .subtractionWithPrimaryTensor_secondaryTensor_name(a, b, None)
        }
    }
    fn mul(&self, a: &Tensor, b: &Tensor) -> Tensor {
        unsafe {
            self.graph
                .multiplicationWithPrimaryTensor_secondaryTensor_name(a, b, None)
        }
    }
    fn div(&self, a: &Tensor, b: &Tensor) -> Tensor {
        unsafe {
            self.graph
                .divisionWithPrimaryTensor_secondaryTensor_name(a, b, None)
        }
    }
    fn matmul(&self, a: &Tensor, b: &Tensor) -> Tensor {
        unsafe {
            self.graph
                .matrixMultiplicationWithPrimaryTensor_secondaryTensor_name(a, b, None)
        }
    }
    fn reshape(&self, x: &Tensor, shape: &[usize]) -> Tensor {
        unsafe {
            self.graph
                .reshapeTensor_withShape_name(x, &dims(shape), None)
        }
    }
    fn swap(&self, x: &Tensor, a: usize, b: usize) -> Tensor {
        unsafe {
            self.graph
                .transposeTensor_dimension_withDimension_name(x, a, b, None)
        }
    }
    fn relu(&self, x: &Tensor) -> Tensor {
        unsafe { self.graph.reLUWithTensor_name(x, None) }
    }
    fn dropout(&self, x: &Tensor, keep: &Tensor) -> Tensor {
        // `keep` is one or zero: blend, so prediction uses the plain value.
        let dropped = unsafe { self.graph.dropoutTensor_rate_name(x, 0.3, None) };
        let change = self.sub(&dropped, x);
        self.add(x, &self.mul(&change, keep))
    }

    fn linear(&mut self, x: &Tensor, from: usize, to: usize) -> Tensor {
        let w = self.parameter(&[from, to], (1. / from as f32).sqrt());
        let b = self.parameter(&[to], 0.);
        self.add(&self.matmul(x, &w), &b)
    }

    fn norm(&mut self, x: &Tensor, width: usize) -> Tensor {
        let gain = self.record(&vec![1.; width], &[width], false);
        let bias = self.parameter(&[width], 0.);
        let last = axes(&[-1]);
        unsafe {
            let mean = self.graph.meanOfTensor_axes_name(x, &last, None);
            let centred = self.sub(x, &mean);
            let square = self.mul(&centred, &centred);
            let variance = self.graph.meanOfTensor_axes_name(&square, &last, None);
            let scale = self
                .graph
                .squareRootWithTensor_name(&self.add(&variance, &self.scalar(1e-5)), None);
            let unit = self.div(&centred, &scale);
            self.add(&self.mul(&unit, &gain), &bias)
        }
    }

    fn attention(&mut self, x: &Tensor, hide: &Tensor, s: Shape) -> Tensor {
        let each = s.width / s.heads;
        let [q, k, v] = [(); 3].map(|()| {
            let y = self.linear(x, s.width, s.width);
            let y = self.reshape(&y, &[s.batch, s.length, s.heads, each]);
            self.swap(&y, 1, 2)
        });
        let scores = self.matmul(&q, &self.swap(&k, 2, 3));
        let scores = self.mul(&scores, &self.scalar(1. / (each as f64).sqrt()));
        let scores = self.add(&scores, hide);
        let weights = unsafe { self.graph.softMaxWithTensor_axis_name(&scores, -1, None) };
        let y = self.swap(&self.matmul(&weights, &v), 1, 2);
        let y = self.reshape(&y, &[s.batch, s.length, s.width]);
        self.linear(&y, s.width, s.width)
    }
}

pub struct Model {
    graph: Retained<MPSGraph>,
    queue: Retained<ProtocolObject<dyn MTLCommandQueue>>,
    tokens: Input,
    targets: Input,
    rate: Input,
    training: Input,
    loss: Tensor,
    output: Tensor,
    update: Retained<NSArray<MPSGraphOperation>>,
    parameters: Vec<Parameter>,
    incoming: Vec<Input>,
    restore: Retained<NSArray<MPSGraphOperation>>,
    shape: Shape,
}

impl Model {
    pub fn new(s: Shape, checkpoint: Option<&[u8]>) -> Self {
        let device = MTLCreateSystemDefaultDevice().expect("no Metal device");
        let queue = device.newCommandQueue().expect("no Metal queue");
        let graph = unsafe { MPSGraph::new() };
        let input = |shape: &[usize], kind: MPSDataType| {
            let bytes = 4 * shape.iter().product::<usize>();
            let buffer = device
                .newBufferWithLength_options(bytes, MTLResourceOptions::StorageModeShared)
                .expect("no Metal memory");
            unsafe {
                Input {
                    tensor: graph.placeholderWithShape_dataType_name(
                        Some(&dims(shape)),
                        kind,
                        None,
                    ),
                    data: MPSGraphTensorData::initWithMTLBuffer_shape_dataType(
                        MPSGraphTensorData::alloc(),
                        &buffer,
                        &dims(shape),
                        kind,
                    ),
                    buffer,
                    bytes,
                }
            }
        };
        let tokens = input(&[s.batch, s.length], MPSDataType::Int32);
        let targets = input(&[s.batch, s.words], MPSDataType::Float32);
        let rate = input(&[1], MPSDataType::Float32);
        let training = input(&[1], MPSDataType::Float32);
        let mut b = Build {
            graph: graph.clone(),
            parameters: vec![],
            random: Box::new(crate::rows::generator(0x2545_f491)),
        };

        // Zero marks an empty slot. Attention and pooling both skip it.
        let zero = unsafe { graph.constantWithScalar_dataType(0., MPSDataType::Int32) };
        let empty = unsafe {
            let e = graph.equalWithPrimaryTensor_secondaryTensor_name(&tokens.tensor, &zero, None);
            graph.castTensor_toType_name(&e, MPSDataType::Float32, None)
        };
        let hide = b.mul(
            &b.reshape(&empty, &[s.batch, 1, 1, s.length]),
            &b.scalar(-1e9),
        );
        let table = b.parameter(&[s.vocabulary, s.width], 0.02);
        let places = b.parameter(&[1, s.length, s.width], 0.02);
        let mut x = unsafe {
            graph.gatherWithUpdatesTensor_indicesTensor_axis_batchDimensions_name(
                &table,
                &tokens.tensor,
                0,
                0,
                None,
            )
        };
        x = b.dropout(&b.add(&x, &places), &training.tensor);
        for _ in 0..s.layers {
            let y = b.norm(&x, s.width);
            let y = b.attention(&y, &hide, s);
            x = b.add(&x, &b.dropout(&y, &training.tensor));
            let y = b.norm(&x, s.width);
            let y = b.linear(&y, s.width, 3 * s.width);
            let y = b.linear(&b.relu(&y), 3 * s.width, s.width);
            x = b.add(&x, &b.dropout(&y, &training.tensor));
        }
        let x = b.norm(&x, s.width);
        let filled = b.reshape(&b.sub(&b.scalar(1.), &empty), &[s.batch, s.length, 1]);
        let sum = |t: &Tensor| unsafe {
            graph.reductionSumWithTensor_axes_name(t, Some(&axes(&[1])), None)
        };
        let count = b.add(&sum(&filled), &b.scalar(1e-6));
        let pooled = b.div(&sum(&b.mul(&x, &filled)), &count);
        let pooled = b.reshape(&pooled, &[s.batch, s.width]);
        // Most words are absent from most names, so start from that belief.
        let w = b.parameter(&[s.width, s.words], 0.02);
        let bias = b.record(&vec![-5.; s.words], &[s.words], false);
        let logits = b.add(&b.matmul(&pooled, &w), &bias);
        let output = unsafe { graph.sigmoidWithTensor_name(&logits, None) };
        // Binary cross-entropy from logits: max(x, 0) - xy + ln(1 + e^-|x|).
        let loss = unsafe {
            let size = graph.absoluteWithTensor_name(&logits, None);
            let small = graph.exponentWithTensor_name(&b.sub(&b.scalar(0.), &size), None);
            let log = graph.logarithmWithTensor_name(&b.add(&b.scalar(1.), &small), None);
            let hit = b.sub(&b.relu(&logits), &b.mul(&logits, &targets.tensor));
            let each = b.add(&hit, &log);
            let total = graph.reductionSumWithTensor_axes_name(&each, Some(&axes(&[0, 1])), None);
            b.div(&total, &b.scalar(s.batch as f64))
        };

        let all: Vec<&MPSGraphTensor> = b.parameters.iter().map(|p| &*p.tensor).collect();
        let gradients = unsafe {
            graph.gradientForPrimaryTensor_withTensors_name(&loss, &NSArray::from_slice(&all), None)
        };
        let gradients: Vec<Tensor> = b
            .parameters
            .iter()
            .map(|p| gradients.objectForKey(&p.tensor).expect("no gradient"))
            .collect();
        // Clip the whole step, so one odd batch can't throw the weights.
        let mut norm = b.scalar(1e-12);
        for (g, p) in gradients.iter().zip(&b.parameters) {
            let every: Vec<isize> = (0..p.shape.len() as isize).collect();
            let square = unsafe {
                graph.reductionSumWithTensor_axes_name(&b.mul(g, g), Some(&axes(&every)), None)
            };
            norm = b.add(&norm, &b.reshape(&square, &[1]));
        }
        let norm = unsafe { graph.squareRootWithTensor_name(&norm, None) };
        let limit = unsafe {
            graph.maximumWithPrimaryTensor_secondaryTensor_name(&norm, &b.scalar(1.), None)
        };
        let mut update = vec![];
        for (g, p) in gradients.iter().zip(&b.parameters) {
            let g = b.div(g, &limit);
            let zeros = vec![0.; p.shape.iter().product()];
            let (m, v) = (b.variable(&zeros, &p.shape), b.variable(&zeros, &p.shape));
            let blend = |old: &Tensor, new: &Tensor, keep: f64| {
                b.add(
                    &b.mul(old, &b.scalar(keep)),
                    &b.mul(new, &b.scalar(1. - keep)),
                )
            };
            let next_m = blend(&m, &g, 0.9);
            let next_v = blend(&v, &b.mul(&g, &g), 0.999);
            let mut step = unsafe {
                let root = graph.squareRootWithTensor_name(&next_v, None);
                b.div(&next_m, &b.add(&root, &b.scalar(1e-8)))
            };
            if p.decays {
                step = b.add(&step, &b.mul(&p.tensor, &b.scalar(0.02)));
            }
            let next = b.sub(&p.tensor, &b.mul(&step, &rate.tensor));
            for (to, from) in [(&p.tensor, &next), (&m, &next_m), (&v, &next_v)] {
                update.push(unsafe { graph.assignVariable_withValueOfTensor_name(to, from, None) });
            }
        }
        let mut restore = vec![];
        let incoming: Vec<Input> = b
            .parameters
            .iter()
            .map(|p| {
                let from = input(&p.shape, MPSDataType::Float32);
                restore.push(unsafe {
                    graph.assignVariable_withValueOfTensor_name(&p.tensor, &from.tensor, None)
                });
                from
            })
            .collect();
        let model = Self {
            queue,
            tokens,
            targets,
            rate,
            training,
            loss,
            output,
            update: NSArray::from_retained_slice(&update),
            parameters: b.parameters,
            incoming,
            restore: NSArray::from_retained_slice(&restore),
            shape: s,
            graph,
        };
        if let Some(bytes) = checkpoint {
            model.load(bytes);
        }
        model
    }

    pub fn count(&self) -> usize {
        self.parameters
            .iter()
            .map(|p| p.shape.iter().product::<usize>())
            .sum()
    }

    fn run(
        &self,
        inputs: &[&Input],
        targets: &[&MPSGraphTensor],
        operations: Option<&NSArray<MPSGraphOperation>>,
    ) -> Vec<Retained<MPSGraphTensorData>> {
        let keys: Vec<&MPSGraphTensor> = inputs.iter().map(|i| &*i.tensor).collect();
        let values: Vec<&MPSGraphTensorData> = inputs.iter().map(|i| &*i.data).collect();
        let feeds = NSDictionary::from_slices(&keys, &values);
        let found = unsafe {
            self.graph
                .runWithMTLCommandQueue_feeds_targetTensors_targetOperations(
                    &self.queue,
                    &feeds,
                    &NSArray::from_slice(targets),
                    operations,
                )
        };
        targets
            .iter()
            .map(|t| found.objectForKey(t).expect("no result"))
            .collect()
    }

    fn read(data: &MPSGraphTensorData, n: usize) -> Vec<f32> {
        let mut out = vec![0f32; n];
        // `out` holds exactly the tensor's elements in row-major order.
        unsafe {
            data.mpsndarray().readBytes_strideBytes(
                NonNull::new(out.as_mut_ptr().cast()).unwrap(),
                std::ptr::null_mut(),
            );
        }
        out
    }

    pub fn step(&self, batch: &crate::Batch, rate: f32) -> f32 {
        objc2::rc::autoreleasepool(|_| {
            self.tokens.set(&batch.tokens);
            self.targets.set(&batch.targets);
            self.rate.set(&[rate]);
            self.training.set(&[1f32]);
            let inputs = [&self.tokens, &self.targets, &self.rate, &self.training];
            let out = self.run(&inputs, &[&self.loss], Some(&self.update));
            Self::read(&out[0], 1)[0]
        })
    }

    pub fn predict(&self, tokens: &[i32]) -> Vec<f32> {
        objc2::rc::autoreleasepool(|_| {
            self.tokens.set(tokens);
            self.training.set(&[0f32]);
            let out = self.run(&[&self.tokens, &self.training], &[&self.output], None);
            Self::read(&out[0], self.shape.batch * self.shape.words)
        })
    }

    /// Little-endian `f32` values, in the order the parameters were built.
    pub fn weights(&self) -> Vec<u8> {
        objc2::rc::autoreleasepool(|_| {
            let all: Vec<&MPSGraphTensor> = self.parameters.iter().map(|p| &*p.tensor).collect();
            let found = self.run(&[], &all, None);
            let sizes = self.parameters.iter().map(|p| p.shape.iter().product());
            let values = found.iter().zip(sizes).flat_map(|(d, n)| Self::read(d, n));
            values.flat_map(f32::to_le_bytes).collect()
        })
    }

    pub fn load(&self, bytes: &[u8]) {
        assert_eq!(bytes.len(), 4 * self.count(), "checkpoint size");
        let mut rest = bytes;
        for input in &self.incoming {
            let (mine, after) = rest.split_at(input.bytes);
            let values: Vec<f32> = mine
                .as_chunks::<4>()
                .0
                .iter()
                .map(|b| f32::from_le_bytes(*b))
                .collect();
            input.set(&values);
            rest = after;
        }
        let inputs: Vec<&Input> = self.incoming.iter().collect();
        objc2::rc::autoreleasepool(|_| self.run(&inputs, &[], Some(&self.restore)));
    }
}
