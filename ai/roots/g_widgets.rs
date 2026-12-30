//! Interface memory, list widgets, screen widgets and bitmap precaching.
//! Names marked "proposed" have no source in the symbols or tables.

use std::num::NonZeroU32;

pub struct UiMemory;

impl UiMemory {
    /// The tracked allocator receives no file name and line zero.
    // original 001a47fd: arg_1=size -> own
    pub fn allocate<P>(
        &mut self,
        size: u32,
        allocate_tracked: impl FnOnce(u32, Option<&'static str>, i32) -> P,
    ) -> P {
        allocate_tracked(size, None, 0)
    }
}

/// Proposed: the variant names of `e_widget_type` are not in the symbols.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WidgetType {
    List = 1,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WidgetClass {
    Other,
    List,
}

/// The `c_list_widget` part that follows its `c_user_interface_widget` base.
/// `data` is the item array; the other field names are proposed.
pub struct ListWidget {
    pub class: WidgetClass,
    pub data: Option<NonZeroU32>,
    pub first_visible_item: u16,
    pub visible_item_count: u16,
    pub item_source: Option<NonZeroU32>,
    pub is_scrolling: bool,
    pub scrolling_up: bool,
    pub scrolling_down: bool,
    pub wraps: bool,
    pub item_selected_signal: Option<NonZeroU32>,
    pub item_focused_signal: Option<NonZeroU32>,
}

impl ListWidget {
    // original 0024bb00: eax=self, arg_1=user_flags -> self
    pub fn construct(&mut self, user_flags: i16, construct_base: impl FnOnce(WidgetType, i16)) {
        construct_base(WidgetType::List, user_flags);

        self.data = None;
        self.first_visible_item = 0;
        self.visible_item_count = 0;
        self.item_source = None;
        self.is_scrolling = false;
        self.scrolling_up = false;
        self.scrolling_down = false;
        self.class = WidgetClass::List;
        self.wraps = true;
        self.item_selected_signal = None;
        self.item_focused_signal = None;
    }
}

#[derive(Clone, Copy)]
pub struct TextWidgetId(pub NonZeroU32);

#[derive(Clone, Copy)]
pub struct DataArrayId(pub u32);

#[derive(Clone, Copy)]
pub struct DatumIndex(pub u32);

pub struct ListItemWidget {
    pub datum: DatumIndex,
}

pub struct ListDatum {
    pub kind: i16,
}

pub struct TextItemFormat {
    pub kind: i16,
    pub string_id: u32,
}

pub trait TextItemCalls {
    fn nth_text_widget(&mut self, item: &ListItemWidget, index: i32) -> Option<TextWidgetId>;
    fn datum(&mut self, data: DataArrayId, index: DatumIndex) -> Option<ListDatum>;
    fn set_string(&mut self, text: TextWidgetId, format: &TextItemFormat);
}

/// The item data of a `c_list_widget`.
pub struct ListItems {
    pub data: DataArrayId,
}

impl ListItems {
    // original 0024c75c: ecx=item, eax=formats, arg_1=self, arg_2=text_index, arg_3=format_count -> own
    pub fn format_text_item(
        &self,
        item: Option<&ListItemWidget>,
        text_index: i32,
        formats: &[TextItemFormat],
        calls: &mut impl TextItemCalls,
    ) -> bool {
        let Some(item) = item else {
            return false;
        };
        let Some(text) = calls.nth_text_widget(item, text_index) else {
            return false;
        };
        let Some(datum) = calls.datum(self.data, item.datum) else {
            return false;
        };
        let Some(format) = formats.iter().find(|format| format.kind == datum.kind) else {
            return false;
        };

        calls.set_string(text, format);
        true
    }
}

#[derive(Clone, Copy)]
pub struct BitmapTagId(pub u32);

impl BitmapTagId {
    fn index(self) -> usize {
        usize::from(self.0 as u16)
    }
}

pub struct BitmapData;

pub struct BitmapGroup<'a> {
    pub bitmaps: &'a [BitmapData],
}

pub struct BitmapTags<'a> {
    pub groups: &'a [BitmapGroup<'a>],
}

impl BitmapTags<'_> {
    // original 0023625d: eax=tag -> nothing
    pub fn precache_bitmaps(
        &self,
        tag: Option<BitmapTagId>,
        mut precache: impl FnMut(&BitmapData, f32),
    ) {
        let Some(tag) = tag else {
            return;
        };

        for bitmap in self.groups[tag.index()].bitmaps {
            precache(bitmap, 0.0);
        }
    }
}

/// Proposed names for the two tested bits of the screen definition flags.
pub const SCREEN_ALWAYS_SET_UP_PANE: u32 = 1 << 1;
pub const SCREEN_LARGE_LAYOUT: u32 = 1 << 5;
/// The string id handed to the button key setup.
pub const BUTTON_KEY_STRING: u32 = 0xc10b_be5d;

pub struct ScreenPaneDefinition {
    /// One based. Proposed name.
    pub initial_focus: i16,
}

pub struct ScreenDefinition<'a> {
    pub flags: u32,
    /// One based. Proposed name.
    pub shape_group: i16,
    pub panes: &'a [ScreenPaneDefinition],
}

pub struct PaneWidget {
    pub current_pane: i16,
}

/// The widget that holds the child panes, listed in sibling order.
pub struct PaneGroup<'a> {
    pub id: NonZeroU32,
    pub panes: &'a mut [PaneWidget],
}

pub struct ScreenLayoutMap<'a> {
    pub group: Option<PaneGroup<'a>>,
    pub layout_index: i32,
}

#[derive(Clone, Copy)]
pub enum PaneTarget {
    Screen,
    Child(usize),
}

pub trait ScreenSetupCalls<'d> {
    fn screen_definition(&mut self) -> Option<&'d ScreenDefinition<'d>>;
    fn setup_header_text(&mut self);
    fn setup_button_key_text(&mut self, string_id: u32);
    fn add_child_widget(&mut self, group: NonZeroU32);
    fn setup_from_pane_reference(&mut self, target: PaneTarget, mirrored: bool);
    fn add_shapes(&mut self, shape_group: i16);
}

pub struct ScreenWidget {
    /// Proposed name.
    pub initial_focus: i16,
    pub current_pane: i16,
    /// Proposed name.
    pub large_layout: bool,
}

impl ScreenWidget {
    // original 0022f8df: ecx=self, eax=layout -> nothing
    pub fn setup_from_tag<'d>(
        &mut self,
        layout: &mut ScreenLayoutMap<'_>,
        calls: &mut impl ScreenSetupCalls<'d>,
    ) {
        let definition = calls.screen_definition();
        calls.setup_header_text();
        calls.setup_button_key_text(BUTTON_KEY_STRING);

        let Some(definition) = definition else {
            return;
        };
        let mirrored = layout.layout_index == -1;
        self.large_layout = definition.flags & SCREEN_LARGE_LAYOUT != 0;

        let pane_count = definition.panes.len();
        if pane_count == 0 {
            return;
        }

        match &mut layout.group {
            Some(group) if pane_count >= 2 => {
                self.current_pane = 0;
                self.initial_focus = definition.panes[0].initial_focus.wrapping_sub(1);
                calls.add_child_widget(group.id);

                for (index, pane) in group.panes.iter_mut().take(pane_count).enumerate() {
                    pane.current_pane = index as i16;
                    calls.setup_from_pane_reference(PaneTarget::Child(index), mirrored);
                }
            }
            _ => {
                if pane_count == 1 || definition.flags & SCREEN_ALWAYS_SET_UP_PANE != 0 {
                    self.current_pane = 0;
                    calls.setup_from_pane_reference(PaneTarget::Screen, mirrored);
                }
            }
        }

        calls.add_shapes(definition.shape_group.wrapping_sub(1));
    }
}
