//! Toy engines that show the arena traits go through Charon, Aeneas and Lean.
//!
//! A toy handle, a toy packet arena, two toy engines and a toy host,
//! translated with the crate, that `verification/Arena.lean` states its
//! theorems about. Nothing else in the crate uses them.

use super::{Arena, Build, Bytes, Need, Slots};

/// The octets a `Buf` can hold.
pub const BUF_BYTES: usize = 64;

/// A toy packet handle: its own copy of the octets, and a range of them.
/// A real handle shares the octets; this one copies them on `clone`.
#[derive(Clone, Copy, Debug)]
pub struct Buf {
    bytes: [u8; BUF_BYTES],
    start: usize,
    end: usize,
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        let bytes: &[u8] = &self.bytes;
        match bytes.get(self.start..self.end) {
            Some(part) => part,
            None => &[],
        }
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        let bytes: &mut [u8] = &mut self.bytes;
        let (start, end) = if self.start <= self.end && self.end <= bytes.len() {
            (self.start, self.end)
        } else {
            (0, 0)
        };
        &mut bytes[start..end]
    }
}

impl Bytes for Buf {
    fn part(&self, start: usize, end: usize) -> Self {
        let len = self.end.saturating_sub(self.start);
        let end = if end < len { end } else { len };
        let start = if start < end { start } else { end };
        Self {
            bytes: self.bytes,
            start: self.start + start,
            end: self.start + end,
        }
    }
}

/// A toy packet arena: a count of free slots, at most `K`. A real arena
/// gets a slot back when the last handle to it is dropped; this one never
/// does.
#[derive(Debug)]
pub struct Stock<const K: usize> {
    free: usize,
}

impl<const K: usize> Stock<K> {
    /// An arena with `K` free slots.
    #[must_use]
    pub const fn new() -> Self {
        Self { free: K }
    }
}

impl<const K: usize> Default for Stock<K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const K: usize> Arena<Buf> for Stock<K> {
    type Draft = Buf;

    fn take(&mut self, len: usize) -> Option<Buf> {
        if self.free == 0 {
            return None;
        }
        if len > BUF_BYTES {
            return None;
        }
        self.free -= 1;
        Some(Buf {
            bytes: [0; BUF_BYTES],
            start: 0,
            end: len,
        })
    }

    fn seal(draft: Buf) -> Buf {
        draft
    }

    fn slots(&self) -> (usize, usize) {
        (self.free, BUF_BYTES)
    }
}

/// One row of the maker's table: the last value it sent for the row.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Row {
    /// The value.
    pub last: u8,
}

/// The octets one `Row` takes.
pub const ROW_BYTES: usize = 1;

/// Where the toy engines keep what they own: one parameter that names the
/// handle type and every arena.
pub trait Storage {
    /// The packet handle.
    type Handle: Bytes;
    /// The table arena.
    type Rows: Slots<Row>;
    /// The byte arena.
    type Window: Slots<u8>;
    /// The packet sub-arena.
    type Packets: Arena<Self::Handle>;
}

/// Storage with every part inline: `R` rows, a window of `W` octets and
/// `K` packet slots.
#[derive(Debug)]
pub struct Inline<const R: usize, const W: usize, const K: usize>;

impl<const R: usize, const W: usize, const K: usize> Storage for Inline<R, W, K> {
    type Handle = Buf;
    type Rows = [Row; R];
    type Window = [u8; W];
    type Packets = Stock<K>;
}

/// An engine that builds packets in its packet sub-arena and queues them.
pub mod maker {
    use super::{Arena, Build, Bytes, Need, ROW_BYTES, Row, Slots, Storage};
    use crate::Queue;

    /// The handles the maker's queue holds at most.
    pub const QUEUE: usize = 4;

    /// The octets of a packet the maker builds.
    pub const PACKET_BYTES: usize = 2;

    /// What the caller chooses.
    #[derive(Clone, Copy, Debug)]
    pub struct Config {
        /// The rows of the table.
        pub rows: usize,
    }

    /// The size of each of the maker's arenas.
    #[derive(Clone, Copy, Debug)]
    pub struct Layout {
        /// Table arena: rows.
        pub rows: usize,
        /// Packet slots the maker builds into.
        pub builds: usize,
        /// The octets of one such slot.
        pub packet_bytes: usize,
        /// The most handles the maker holds at once.
        pub holds: usize,
    }

    /// The layout for `config`.
    #[must_use]
    pub const fn layout(config: &Config) -> Layout {
        Layout {
            rows: config.rows,
            builds: QUEUE,
            packet_bytes: PACKET_BYTES,
            holds: QUEUE,
        }
    }

    impl Layout {
        /// The layout as a need, summed by function.
        #[must_use]
        pub const fn need(&self) -> Need {
            Need {
                table_bytes: self.rows * ROW_BYTES,
                buffer_bytes: 0,
                builds: self.builds,
                holds: self.holds,
                packet_bytes: self.builds * self.packet_bytes,
            }
        }
    }

    /// The maker's arenas.
    pub struct Arenas<S: Storage> {
        /// The table arena.
        pub rows: S::Rows,
        /// The packet sub-arena.
        pub packets: S::Packets,
    }

    /// What `Maker::make` did.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Made {
        /// A packet was built and queued.
        Queued,
        /// The queue or the packet sub-arena had no room.
        NoRoom,
        /// The table has no such row.
        NoRow,
    }

    /// Builds two-octet packets and queues their handles.
    pub struct Maker<S: Storage> {
        rows: S::Rows,
        packets: S::Packets,
        queue: Queue<S::Handle, QUEUE>,
    }

    impl<S: Storage> Build for Maker<S> {
        type Config = Config;
        type Arenas = Arenas<S>;

        fn need(config: &Config) -> Need {
            layout(config).need()
        }

        fn build(config: Config, arenas: Arenas<S>) -> Option<Self> {
            let wanted = layout(&config);
            if arenas.rows.all().len() < wanted.rows {
                return None;
            }
            let (free, size) = arenas.packets.slots();
            if (free < wanted.builds) | (size < wanted.packet_bytes) {
                return None;
            }
            Some(Self {
                rows: arenas.rows,
                packets: arenas.packets,
                queue: Queue::new(),
            })
        }
    }

    impl<S: Storage> Maker<S> {
        /// Builds the packet `[kind, value]` in a slot of the packet
        /// sub-arena, queues its handle and notes `value` in `row`.
        pub fn make(&mut self, row: usize, kind: u8, value: u8) -> Made {
            if self.queue.len() >= QUEUE {
                return Made::NoRoom;
            }
            if row >= self.rows.all().len() {
                return Made::NoRow;
            }
            let Some(mut draft) = self.packets.take(PACKET_BYTES) else {
                return Made::NoRoom;
            };
            let bytes = draft.as_mut();
            if bytes.len() < PACKET_BYTES {
                return Made::NoRoom;
            }
            bytes[0] = kind;
            bytes[1] = value;
            let handle = S::Packets::seal(draft);
            self.rows.all_mut()[row] = Row { last: value };
            match self.queue.push(handle) {
                Ok(()) => Made::Queued,
                Err(_) => Made::NoRoom,
            }
        }

        /// The oldest queued packet's octets from `start` up to `end`, as
        /// a handle.
        pub fn next(&mut self, start: usize, end: usize) -> Option<S::Handle> {
            match self.queue.pop() {
                Some(handle) => Some(handle.part(start, end)),
                None => None,
            }
        }

        /// The table.
        pub fn rows(&self) -> &[Row] {
            self.rows.all()
        }
    }
}

/// An engine that copies a packet's octets into its byte arena.
pub mod keeper {
    use super::{Build, Need, Slots, Storage};

    /// What the caller chooses.
    #[derive(Clone, Copy, Debug)]
    pub struct Config {
        /// The octets of the window.
        pub window_bytes: usize,
    }

    /// The size of each of the keeper's arenas.
    #[derive(Clone, Copy, Debug)]
    pub struct Layout {
        /// Byte arena: octets.
        pub window_bytes: usize,
    }

    /// The layout for `config`.
    #[must_use]
    pub const fn layout(config: &Config) -> Layout {
        Layout {
            window_bytes: config.window_bytes,
        }
    }

    impl Layout {
        /// The layout as a need, summed by function.
        #[must_use]
        pub const fn need(&self) -> Need {
            Need {
                table_bytes: 0,
                buffer_bytes: self.window_bytes,
                builds: 0,
                holds: 0,
                packet_bytes: 0,
            }
        }
    }

    /// The keeper's arenas.
    pub struct Arenas<S: Storage> {
        /// The byte arena.
        pub window: S::Window,
    }

    /// Keeps the octets of the last packet it was shown.
    pub struct Keeper<S: Storage> {
        window: S::Window,
        kept_bytes: usize,
    }

    impl<S: Storage> Build for Keeper<S> {
        type Config = Config;
        type Arenas = Arenas<S>;

        fn need(config: &Config) -> Need {
            layout(config).need()
        }

        fn build(config: Config, arenas: Arenas<S>) -> Option<Self> {
            let wanted = layout(&config);
            if arenas.window.all().len() < wanted.window_bytes {
                return None;
            }
            Some(Self {
                window: arenas.window,
                kept_bytes: 0,
            })
        }
    }

    impl<S: Storage> Keeper<S> {
        /// Copies the octets of `handle` into the window, as many as fit,
        /// and returns how many.
        pub fn keep(&mut self, handle: &S::Handle) -> usize {
            let bytes = handle.as_ref();
            let window = self.window.all_mut();
            let count = if bytes.len() < window.len() {
                bytes.len()
            } else {
                window.len()
            };
            let mut at = 0;
            while at < count {
                window[at] = bytes[at];
                at += 1;
            }
            self.kept_bytes = count;
            count
        }

        /// The octets kept.
        pub fn kept(&self) -> &[u8] {
            match self.window.all().get(..self.kept_bytes) {
                Some(kept) => kept,
                None => &[],
            }
        }
    }
}

/// The octets one row of a host's table takes.
pub const HOST_ROW_BYTES: usize = 8;

/// What the caller chooses for a host of machines `C`.
pub struct HostConfig<C: Build> {
    /// Each machine's configuration.
    pub each: C::Config,
    /// How many machines.
    pub count: usize,
}

/// A toy host: a table of at most `N` machines `C`, each built from its
/// own arenas.
pub struct Host<C, const N: usize> {
    machines: [Option<C>; N],
    count: usize,
}

impl<C, const N: usize> Host<C, N> {
    /// How many machines the host holds.
    pub const fn count(&self) -> usize {
        self.count
    }

    /// Machine `index`.
    pub const fn machine(&self, index: usize) -> Option<&C> {
        if index >= N {
            return None;
        }
        match &self.machines[index] {
            Some(machine) => Some(machine),
            None => None,
        }
    }
}

/// A host needs its table and, for each machine, what the machine needs.
impl<C: Build, const N: usize> Build for Host<C, N>
where
    C::Config: Clone,
{
    type Config = HostConfig<C>;
    type Arenas = [Option<C::Arenas>; N];

    fn need(config: &HostConfig<C>) -> Need {
        let table = Need {
            table_bytes: config.count * HOST_ROW_BYTES,
            buffer_bytes: 0,
            builds: 0,
            holds: 0,
            packet_bytes: 0,
        };
        table.and(C::need(&config.each).times(config.count))
    }

    fn build(config: HostConfig<C>, arenas: [Option<C::Arenas>; N]) -> Option<Self> {
        if config.count > N {
            return None;
        }
        let mut arenas = arenas;
        let mut machines: [Option<C>; N] = core::array::from_fn(|_| None);
        let mut built = 0;
        let mut index = 0;
        // No early return in the loop: Aeneas does not translate one.
        while index < config.count {
            if let Some(own) = arenas[index].take()
                && let Some(machine) = C::build(config.each.clone(), own)
            {
                machines[index] = Some(machine);
                built += 1;
            }
            index += 1;
        }
        if built < config.count {
            return None;
        }
        Some(Self {
            machines,
            count: config.count,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::keeper::{self, Keeper};
    use super::maker::{self, Made, Maker};
    use super::{Buf, Host, HostConfig, Inline, Row, Stock};
    use crate::arena::{Build, Need};
    use crate::{Convert, Fork, Stack};

    const MAKER: maker::Config = maker::Config { rows: 3 };
    const KEEPER: keeper::Config = keeper::Config { window_bytes: 16 };

    /// The whole need as a constant, from each engine's own `const fn`.
    const NEED: Need = maker::layout(&MAKER)
        .need()
        .and(keeper::layout(&KEEPER).need());
    const ROWS: usize = maker::layout(&MAKER).rows;
    const WINDOW_BYTES: usize = keeper::layout(&KEEPER).window_bytes;
    const SLOTS: usize = NEED.builds;

    /// Statics sized from the constant need.
    static MEMORY: [u8; NEED.bytes()] = [0; NEED.bytes()];
    static WINDOW: [u8; NEED.buffer_bytes] = [0; NEED.buffer_bytes];
    static TABLE: [Row; ROWS] = [Row { last: 0 }; ROWS];

    type Store = Inline<ROWS, WINDOW_BYTES, SLOTS>;
    type Plain = Convert<(), (), (), ()>;
    type Net = Stack<Maker<Store>, Keeper<Store>, Plain>;

    fn maker_arenas() -> maker::Arenas<Store> {
        maker::Arenas {
            rows: TABLE,
            packets: Stock::new(),
        }
    }

    #[test]
    fn statics_are_sized_from_the_constant_need() {
        assert_eq!(MEMORY.len(), 3 + 16 + 4 * 2);
        assert_eq!(WINDOW.len(), 16);
        assert_eq!(TABLE.len(), 3);
    }

    #[test]
    fn a_stack_needs_what_its_parts_need_and_builds_from_a_pair() {
        let config = (MAKER, KEEPER);
        assert_eq!(Net::need(&config), NEED);
        assert_eq!(
            Net::need(&config),
            Maker::<Store>::need(&MAKER).and(Keeper::<Store>::need(&KEEPER))
        );
        let arenas = (maker_arenas(), keeper::Arenas { window: WINDOW });
        assert!(Net::build(config, arenas).is_some());
    }

    #[test]
    fn a_stack_refuses_an_arena_that_is_too_small() {
        type Small = Inline<ROWS, 8, SLOTS>;
        type SmallNet = Stack<Maker<Store>, Keeper<Small>, Plain>;
        let arenas = (maker_arenas(), keeper::Arenas { window: [0; 8] });
        assert!(SmallNet::build((MAKER, KEEPER), arenas).is_none());
    }

    #[test]
    fn a_maker_refuses_a_packet_arena_with_too_few_slots() {
        type Short = Inline<ROWS, WINDOW_BYTES, 3>;
        let arenas = maker::Arenas {
            rows: TABLE,
            packets: Stock::<3>::new(),
        };
        assert!(Maker::<Short>::build(MAKER, arenas).is_none());
    }

    #[test]
    fn a_fork_needs_what_its_three_parts_need() {
        type Three = Fork<Maker<Store>, Keeper<Store>, Keeper<Store>, Plain, Plain>;
        let config = (MAKER, KEEPER, KEEPER);
        assert_eq!(
            Three::need(&config),
            NEED.and(keeper::layout(&KEEPER).need())
        );
        let arenas = (
            maker_arenas(),
            keeper::Arenas { window: WINDOW },
            keeper::Arenas { window: WINDOW },
        );
        assert!(Three::build(config, arenas).is_some());
    }

    #[test]
    fn a_packet_goes_from_a_draft_to_the_window() {
        let Some(mut maker) = Maker::<Store>::build(MAKER, maker_arenas()) else {
            panic!("the arenas fit the layout");
        };
        let Some(mut keeper) = Keeper::<Store>::build(KEEPER, keeper::Arenas { window: WINDOW })
        else {
            panic!("the arenas fit the layout");
        };
        assert_eq!(maker.make(1, 7, 9), Made::Queued);
        assert_eq!(maker.make(3, 7, 9), Made::NoRow);
        assert_eq!(maker.rows()[1], Row { last: 9 });
        let Some(whole): Option<Buf> = maker.next(0, 2) else {
            panic!("a packet is queued");
        };
        assert_eq!(keeper.keep(&whole), 2);
        assert_eq!(keeper.kept(), &[7, 9]);
        for _ in 0..3 {
            assert_eq!(maker.make(0, 1, 2), Made::Queued);
        }
        // The arena's four slots are taken; the queue still has room.
        assert_eq!(maker.make(0, 1, 2), Made::NoRoom);
        let Some(tail) = maker.next(1, 2) else {
            panic!("a packet is queued");
        };
        assert_eq!(keeper.keep(&tail), 1);
        assert_eq!(keeper.kept(), &[2]);
    }

    #[test]
    fn a_host_needs_its_table_and_each_machine() {
        type Two = Host<Keeper<Store>, 2>;
        let config = HostConfig {
            each: KEEPER,
            count: 2,
        };
        let table = Need {
            table_bytes: 2 * super::HOST_ROW_BYTES,
            ..Need::NONE
        };
        assert_eq!(
            Two::need(&config),
            table.and(Keeper::<Store>::need(&KEEPER).times(2))
        );
        let arenas = [
            Some(keeper::Arenas { window: WINDOW }),
            Some(keeper::Arenas { window: WINDOW }),
        ];
        let Some(host) = Two::build(config, arenas) else {
            panic!("the arenas fit the layout");
        };
        assert_eq!(host.count(), 2);
        assert!(host.machine(1).is_some());
        let three = HostConfig {
            each: KEEPER,
            count: 3,
        };
        assert!(Two::build(three, [None, None]).is_none());
    }
}
