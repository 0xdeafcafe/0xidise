// BitmapData offsets and widths from tables42 fields.tsv (Zword bitm).
// The names for runtime state inside pad_50 and pad_5c are proposed.
// sig-full.tsv supplies the four call signatures. The XMM0 bias and the
// three priority branches are visible in the instructions at 12ce39..12cf6f.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Texture(pub u32);

pub struct BitmapData {
    pub kind: i16,
    pub flags: u16,
    pub lod_bias: u8,
    pub cache_policy: u8,
    pub cache_handles: [i32; 3],
    pub hardware: Option<Texture>,
    pub cached_mip_level: f32,
    pub reduced: Texture,
    pub reduced_state: i32,
    pub reduced_image_size: i32,
}
pub struct CacheSlot {
    pub resident: bool,
    pub texture: Texture,
    pub last_used: u32,
}
pub struct TextureCache<'a> {
    pub slots: &'a mut [CacheSlot],
    pub frame: u32,
    pub defaults: [Texture; 3],
    pub adjust_bias: bool,
    pub bias_step: f32,
    pub bias_offset: f32,
    pub force_zero: bool,
    pub force_one: bool,
    pub allow_reduced: bool,
    pub force_mode: i32,
    pub policy_filter: i32,
    pub check_game: bool,
    pub missed: bool,
}
pub struct Request {
    pub size: u32,
    pub wait: bool,
    pub load: bool,
    pub forced: bool,
    pub priority: u32,
}

pub trait TextureServices {
    fn initialize_reduced(&mut self, bitmap: &mut BitmapData);
    fn game_usage(&mut self, policy: u8) -> bool;
    fn ideal_size(&mut self, bitmap: &BitmapData, level: f32) -> u32;
    fn specified(
        &mut self,
        bitmap: &mut BitmapData,
        slots: &mut [CacheSlot],
        request: Request,
        waited: &mut bool,
        failed: &mut bool,
    ) -> Option<Texture>;
}

impl TextureCache<'_> {
    // original 0012ce00: arg_1=bitmap, arg_2=flags, xmm1_0=level -> own
    pub fn hardware_format(
        &mut self,
        bitmap: &mut BitmapData,
        flags: u32,
        level: f32,
        services: &mut impl TextureServices,
    ) -> Option<Texture> {
        if bitmap.flags & 0x200 == 0 {
            return bitmap.hardware;
        }
        let mut biased = level;
        if self.adjust_bias {
            biased = f32::from(bitmap.lod_bias) * self.bias_step + level + self.bias_offset;
        }
        if self.force_zero {
            biased = 0.0;
        }
        if self.force_one {
            biased = 1.0;
        }

        let mut wait = flags & 1 != 0;
        let mut forced = false;
        let full = flags & 4 != 0;
        let mut result = None;
        if !full {
            if self.allow_reduced && (bitmap.reduced_state != 0 || bitmap.reduced_image_size > 0) {
                if bitmap.reduced_state <= 0 {
                    services.initialize_reduced(bitmap);
                }
                result = Some(bitmap.reduced);
            }
            if self.force_mode > 0
                && (self.policy_filter == 0 || self.policy_filter == 1 && bitmap.cache_policy == 3)
            {
                forced = true;
                wait = self.force_mode == 1;
            } else if result.is_some() && bitmap.flags & 0x80 == 0 {
                wait = false;
            }
        }
        // COMISS followed by JB takes the load path on unordered values.
        if (self.check_game && services.game_usage(bitmap.cache_policy)
            || level >= bitmap.cached_mip_level)
            && result.is_some()
        {
            return result;
        }
        let size = if full {
            0
        } else {
            services.ideal_size(bitmap, biased)
        };
        let priority = if forced {
            2
        } else if wait {
            7
        } else if flags & 8 != 0 {
            5
        } else if flags & 16 != 0 {
            1
        } else {
            2
        };
        let request = Request {
            size,
            wait,
            load: flags & 2 != 0,
            forced,
            priority,
        };
        let mut failed = false;
        let mut waited = false;
        if let Some(texture) =
            services.specified(bitmap, self.slots, request, &mut waited, &mut failed)
        {
            result = Some(texture);
        } else if !full {
            for handle in bitmap.cache_handles {
                if handle == -1 {
                    continue;
                }
                let slot = &mut self.slots[handle as u16 as usize];
                slot.last_used = self.frame;
                if slot.resident {
                    result = Some(slot.texture);
                }
            }
            if wait && result.is_none() {
                self.missed = true;
                return Some(
                    self.defaults[match bitmap.kind {
                        0 => 0,
                        1 => 1,
                        _ => 2,
                    }],
                );
            }
        }
        self.missed |= failed;
        result
    }
}
