//! Packets through the allocator, measured: through an `Each` to one of
//! its children and back, and up and down an `Over` of two machines, on
//! the heap and on fixed memory.
//!
//! Each world is made and warmed once, outside the measurement, so every
//! sample is the steady state. Divan reports the packets per second, and
//! with its allocation profiler the heap allocations of each sample: a
//! sample is [`PACKETS`] packets, and the steady state makes none.

use divan::counter::ItemsCount;
use divan::{AllocProfiler, Bencher};
use fictionet_core::{
    Backing, Buffer, By, Cx, Driver, Each, Gave, Gives, In, Input, Machine, Mem, Never, Next, Out,
    Output, Over, Rise, Route, Side, Takes, Time, frames, messages,
};

#[global_allocator]
static ALLOCATIONS: AllocProfiler = AllocProfiler::system();

/// The packets of one sample, the bytes of each, and the children of the
/// `Each` they are spread over.
const PACKETS: usize = 1_000;
const LENGTH: usize = 64;
const CHILDREN: u8 = 16;
/// The memory of a world.
const MEMORY: usize = 1 << 16;
/// The header the lower machine of the `Over` takes off on the way up and
/// writes back, into the room that left, on the way down.
const HEADER: [u8; 4] = [0xF1, 0xC7, 0x10, 0x4E];

fn main() {
    divan::main();
}

fn side<K>(takes: bool, gives: bool) -> Side<K> {
    Side {
        takes: if takes { Takes::Next } else { Takes::Nothing },
        gives: if gives { Gives::Item } else { Gives::Nothing },
    }
}

/// Sends back every frame it is given. It holds one frame at a time and
/// takes no other until that one is pulled.
#[derive(Default)]
struct Turn {
    held: Option<Buffer>,
    seen: u64,
}

impl Machine for Turn {
    type FromBelow = frames::Up<Never>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Never>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Never;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                self.seen += 1;
                if let Some(untaken) = self.held.replace(frame) {
                    mem.free(untaken);
                }
            }
            Input::Below(Rise::Fact(never)) | Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(frame) = self.held.take() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output::gave(
            gave,
            Next {
                below: side(self.held.is_none(), self.held.is_some()),
                ..Next::IDLE
            },
        )
    }
}

/// Takes a header off every frame going up and writes it back on every
/// frame going down. Neither moves the frame's bytes: going up the header
/// is trimmed, and going down it is written into the headroom.
#[derive(Default)]
struct Shim {
    up: Option<Buffer>,
    down: Option<Buffer>,
    dropped: u64,
}

impl Machine for Shim {
    type FromBelow = frames::Up<Never>;
    type ToBelow = frames::Down;
    type FromAbove = frames::Down;
    type ToAbove = frames::Up<Never>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Never;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(mut frame)) => {
                if mem.bytes(&frame).starts_with(&HEADER) && self.up.is_none() {
                    frame.skip(HEADER.len());
                    self.up = Some(frame);
                } else {
                    self.dropped += 1;
                    mem.free(frame);
                }
            }
            Input::Below(Rise::Fact(never)) => match never {},
            Input::Above(mut frame) => {
                if mem.prepend(&mut frame, &HEADER) && self.down.is_none() {
                    self.down = Some(frame);
                } else {
                    self.dropped += 1;
                    mem.free(frame);
                }
            }
            Input::PullUp(_) => {
                if let Some(frame) = self.up.take() {
                    gave = Gave::Up(Rise::Item(frame));
                }
            }
            Input::PullDown(_) => {
                if let Some(frame) = self.down.take() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output::gave(
            gave,
            Next {
                below: side(self.up.is_none(), self.down.is_some()),
                above: side(self.down.is_none(), self.up.is_some()),
                ..Next::IDLE
            },
        )
    }
}

type Make = fn(&u8, &Cx) -> Option<Turn>;
type Children = Each<u8, By<AfterHeader, Make>, Turn>;
type Stack = Over<Turn, Shim>;

/// The key of a frame: its fifth byte, the first after the header.
#[derive(Clone, Copy)]
struct AfterHeader;

impl Route<u8, Rise<Buffer, Never>> for AfterHeader {
    fn route<B: Backing>(&self, mem: &Mem<B>, up: &Rise<Buffer, Never>) -> Option<u8> {
        match up {
            Rise::Item(frame) => mem.bytes(frame).get(HEADER.len()).copied(),
            Rise::Fact(never) => match *never {},
        }
    }
}

fn make(_key: &u8, _cx: &Cx) -> Option<Turn> {
    Some(Turn::default())
}

fn children() -> Children {
    Each::new(By {
        route: AfterHeader,
        make: make as Make,
    })
}

fn stack() -> Stack {
    Over::new(Turn::default(), Shim::default())
}

/// One sample of frames: the header, the key of a child, and a payload.
fn frames() -> Vec<Vec<u8>> {
    (0..PACKETS)
        .map(|n| {
            let mut frame = HEADER.to_vec();
            frame.push(n as u8 % CHILDREN);
            frame.resize(LENGTH, n as u8);
            frame
        })
        .collect()
}

/// Sends every frame into the world, one driver step for each, and counts
/// the bytes that come back.
fn send<
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
    B: Backing,
>(
    driver: &mut Driver<R, B>,
    frames: &[Vec<u8>],
) -> usize {
    let mut back = 0usize;
    for frame in frames {
        driver.step(Time(0), [frame.as_slice()], |sent| back += sent.len());
    }
    back
}

/// Measures the world in its steady state: one sample's frames go through
/// it before the first measured sample, so every slab, record and table
/// row the samples use exists already.
fn measure<
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
    B: Backing,
>(
    bencher: Bencher,
    mut driver: Driver<R, B>,
) {
    let frames = frames();
    send(&mut driver, &frames);
    bencher
        .counter(ItemsCount::new(PACKETS))
        .bench_local(|| divan::black_box(send(&mut driver, &frames)));
}

#[divan::bench]
fn through_an_each_on_the_heap(bencher: Bencher) {
    measure(bencher, Driver::new(children(), Mem::heap(MEMORY)));
}

#[divan::bench]
fn through_an_each_on_fixed_memory(bencher: Bencher) {
    measure(
        bencher,
        Driver::new(children(), Mem::fixed(vec![0u8; MEMORY].into_boxed_slice())),
    );
}

#[divan::bench]
fn up_and_down_an_over_on_the_heap(bencher: Bencher) {
    measure(bencher, Driver::new(stack(), Mem::heap(MEMORY)));
}

#[divan::bench]
fn up_and_down_an_over_on_fixed_memory(bencher: Bencher) {
    measure(
        bencher,
        Driver::new(stack(), Mem::fixed(vec![0u8; MEMORY].into_boxed_slice())),
    );
}

/// Every frame sent comes back once, unchanged and in order, and the
/// world then holds nothing.
fn comes_back<
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
    B: Backing,
>(
    driver: &mut Driver<R, B>,
) {
    let frames = frames();
    let mut back = Vec::new();
    for frame in &frames {
        driver.step(Time(0), [frame.as_slice()], |sent| back.push(sent.to_vec()));
    }
    assert_eq!(back, frames);
    assert_eq!(driver.dropped, 0);
    assert_eq!(driver.mem.audit(), Ok(()));
}

/// The measured runs do what they are meant to.
#[divan::bench(sample_count = 1, sample_size = 1)]
fn the_measured_runs_are_echoes() {
    let mut each = Driver::new(children(), Mem::fixed(vec![0u8; MEMORY].into_boxed_slice()));
    comes_back(&mut each);
    assert_eq!(each.root.len(), CHILDREN as usize);
    assert_eq!(each.root.dropped + each.root.refused, 0);
    let seen: u64 = (0..CHILDREN)
        .filter_map(|key| each.root.get(&key))
        .map(|child| child.seen)
        .sum();
    assert_eq!(seen as usize, PACKETS);
    let held = each.root.account().map(|account| each.mem.held(account));
    assert_eq!(held, Some(0), "no child kept a buffer");

    let mut over = Driver::new(stack(), Mem::heap(MEMORY));
    comes_back(&mut over);
    assert_eq!(over.root.upper.seen as usize, PACKETS);
    assert_eq!(over.root.lower.dropped, 0);
    assert_eq!(over.mem.used(over.mem.root()), 0, "every account at zero");
}
