//! An invocation owns one reservation in its thread's current frame.
//! The evaluator can push a child frame while this reservation stays live.
#[derive(Clone, Copy)]
pub struct Expression(pub u32);

pub struct ScriptNode {
    pub result_type: i16,
    pub next: Expression,
    pub first_child: Expression,
}

pub struct ArgumentList<'a> {
    pub values: &'a mut [i32],
    pub next_parameter: i16,
    pub expression: Expression,
}

pub struct ScriptThread<'a> {
    pub frame_expression: Expression,
    pub cursor: u16,
    pub arguments: ArgumentList<'a>,
}

impl Expression {
    fn node(self, nodes: &[ScriptNode]) -> &ScriptNode {
        &nodes[usize::from(self.0 as u16)]
    }
}

impl ScriptThread<'_> {
    /// Reserve the values, parameter index and expression in that order.
    /// A type mismatch returns the reserved values without scheduling a call.
    // original 00209d50: arg_1=thread, arg_2=count, arg_3=parameters, arg_4=first -> own
    pub fn evaluate_arguments(
        &mut self,
        thread: u32,
        count: i16,
        parameters: &[i16],
        first: bool,
        nodes: &[ScriptNode],
        evaluate: impl FnOnce(u32, Expression, &mut i32),
    ) -> Option<&[i32]> {
        let arguments = &mut self.arguments;
        let values = &mut arguments.values[..count as usize];
        let value_bytes = (count as u16).wrapping_mul(size_of::<i32>() as u16);
        let state_bytes = (size_of::<i16>() + size_of::<u32>()) as u16;
        self.cursor = self
            .cursor
            .wrapping_add(value_bytes)
            .wrapping_add(state_bytes);

        if first {
            arguments.next_parameter = 0;
            let function = self.frame_expression.node(nodes).first_child;
            arguments.expression = function.node(nodes).next;
        }
        if arguments.next_parameter >= count {
            return Some(values);
        }
        let index = arguments.next_parameter as usize;
        if arguments.expression.node(nodes).result_type != parameters[index] {
            return Some(values);
        }

        evaluate(thread, arguments.expression, &mut values[index]);
        arguments.expression = arguments.expression.node(nodes).next;
        arguments.next_parameter += 1;
        None
    }
}
