//! Packets through the allocator, measured: through an `Each` to one of
//! its children and back, and up and down an `Over` of two machines.
//!
//! Each world is made and warmed once, outside the measurement, so every
//! sample is the steady state. Divan reports the packets per second, and
//! with its allocation profiler the heap allocations of each sample: a
//! sample is [`PACKETS`] packets, and the steady state makes none.

// The benches use one of the machines of the shape tests, and not the
// rest.
use core::convert::Infallible;

#[allow(dead_code)]
#[path = "../tests/shape/machines.rs"]
mod machines;
#[allow(dead_code)]
#[path = "../tests/shape/stack.rs"]
mod stack;

use core::marker::PhantomData;

use divan::counter::ItemsCount;
use divan::{AllocProfiler, Bencher};
use fictionet_core::{
    Buffer, Cx, Driver, Each, Gave, Gives, In, Input, Machine, Mem, Next, Out, Output, Over, Rise,
    Side, Takes, Time,
};
use fictionet_core::{Packet, Size};

use machines::{Hoard, KEEP, Tag};
use stack::Note;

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
    if let Err(error) = addressed_packet_storage() {
        eprintln!("{error}");
        std::process::exit(1);
    }
    divan::main();
}

#[divan::bench]
fn one_buffer_datagram(bencher: Bencher) {
    bencher
        .with_inputs(|| {
            let mut mem = Mem::heap(4096);
            let buffer = mem.grant(mem.root(), Size::Small);
            (mem, buffer)
        })
        .bench_local_values(|(mem, buffer)| {
            buffer.map(|buffer| divan::black_box((mem, (7u8, buffer))))
        });
}

#[divan::bench]
fn one_buffer_packet(bencher: Bencher) {
    bencher
        .with_inputs(|| {
            let mut mem = Mem::heap(4096);
            let buffer = mem.grant(mem.root(), Size::Small);
            (mem, buffer)
        })
        .bench_local_values(|(mut mem, buffer)| {
            let buffer = buffer?;
            let mut packet = Packet::new(7u8);
            if let Err(buffer) = packet.push_back(&mut mem, buffer) {
                mem.free(buffer);
                return None;
            }
            Some(divan::black_box((mem, packet)))
        });
}

fn addressed_packet_storage() -> Result<(), &'static str> {
    let mut mem = Mem::heap(4096);
    let root = mem.root();
    let buffer = mem.grant(root, Size::Small).ok_or("missing buffer")?;
    let before = mem.used(root);
    let mut packet = Packet::new(7u8);
    packet
        .push_back(&mut mem, buffer)
        .map_err(|_| "missing chain storage")?;
    let after = mem.used(root);
    if after <= before || after.saturating_sub(before) != packet.charged() {
        return Err("chain storage must be charged with the payload");
    }
    eprintln!(
        "one-buffer addressed item: handle {} bytes, charge {} bytes; packet: handle {} bytes, charge {} bytes, chain {} bytes",
        core::mem::size_of::<(u8, Buffer)>(),
        before,
        core::mem::size_of::<Packet<u8>>(),
        after,
        packet.charged(),
    );
    packet.free(&mut mem);
    if mem.used(root) != 0 || mem.audit().is_err() {
        return Err("free must release payload and chain storage");
    }
    Ok(())
}

fn side<K>(takes: bool, gives: bool) -> Side<K> {
    Side {
        takes: if takes { Takes::Next } else { Takes::Nothing },
        gives: if gives { Gives::Item } else { Gives::Nothing },
    }
}

/// Sends back every frame it is given. It holds one frame at a time and
/// takes no other until that one is pulled. `F` is the facts of the
/// world it is in, of which it hears none.
struct Turn<F> {
    held: Option<Buffer>,
    seen: u64,
    facts: PhantomData<F>,
}

impl<F> Default for Turn<F> {
    fn default() -> Self {
        Turn {
            held: None,
            seen: 0,
            facts: PhantomData,
        }
    }
}

impl<F> Machine for Turn<F> {
    type FromBelow = Rise<Buffer, F>;
    type ToBelow = Buffer;
    type FromAbove = Infallible;
    type ToAbove = Rise<Infallible, F>;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = F;

    fn step(&mut self, mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                self.seen += 1;
                if let Some(untaken) = self.held.replace(frame) {
                    mem.free(untaken);
                }
            }
            Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(frame) = self.held.take() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                below: side(self.held.is_none(), self.held.is_some()),
                ..Next::IDLE
            },
        }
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
    type FromBelow = Rise<Buffer, Infallible>;
    type ToBelow = Buffer;
    type FromAbove = Buffer;
    type ToAbove = Rise<Buffer, Infallible>;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Infallible;

    fn step(&mut self, mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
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
        Output {
            gave,
            next: Next {
                below: side(self.up.is_none(), self.down.is_some()),
                above: side(self.down.is_none(), self.up.is_some()),
                ..Next::IDLE
            },
        }
    }
}

type Make = fn(&u8, &Cx) -> Option<Turn<Note>>;
/// An echo for each key, over the machine that names a frame's key: its
/// fifth byte, the first after the header.
type Children = Over<Each<u8, Turn<Note>, Make>, Tag>;
/// An echo over the machine that takes the header off and puts it on.
type Stack = Over<Turn<Infallible>, Shim>;

fn make(_key: &u8, _cx: &Cx) -> Option<Turn<Note>> {
    Some(Turn::default())
}

fn children() -> Children {
    Over::new(Each::new(make as Make).lossy(), Tag::at(HEADER.len()))
}

fn stack() -> Stack {
    Over::new(Turn::default(), Shim::default())
}

/// One sample of frames: the header, the key of a child, and a payload.
fn packets() -> Vec<Vec<u8>> {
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
fn send<R>(driver: &mut Driver<R>, frames: &[Vec<u8>]) -> usize
where
    R: Machine<FromBelow = Rise<Buffer, <R as Machine>::Fact>, ToBelow = Buffer>,
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    let mut back = 0usize;
    for frame in frames {
        driver.step(Time(0), [frame.as_slice()], |sent| back += sent.len());
    }
    back
}

/// Measures the world in its steady state: one sample's frames go through
/// it before the first measured sample, so every slab, record and table
/// row the samples use exists already.
fn measure<R>(bencher: Bencher, mut driver: Driver<R>)
where
    R: Machine<FromBelow = Rise<Buffer, <R as Machine>::Fact>, ToBelow = Buffer>,
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    let frames = packets();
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
fn up_and_down_an_over_on_the_heap(bencher: Bencher) {
    measure(bencher, Driver::new(stack(), Mem::heap(MEMORY)));
}

/// One child waits while the others are idle. Retrying it needs no search
/// through the idle children and allocates no storage.
#[divan::bench(args = [1, 16, 256, 4096])]
fn retries_through_an_each(bencher: Bencher, children: u32) {
    fn make(_key: &u32, _cx: &Cx) -> Option<Hoard> {
        Some(Hoard::default())
    }

    let mut mem = Mem::heap(1 << 26);
    let mut cx = Cx {
        now: Time(0),
        account: mem.root(),
    };
    let mut each = Each::new(make as fn(&u32, &Cx) -> Option<Hoard>).child_limit(0, 2048 + 1024);
    for key in 0..children {
        each.step(
            &mut mem,
            &mut cx,
            Input::Below(fictionet_core::Told::Ready(key)),
        );
    }
    let key = children.saturating_sub(1);
    for _ in 0..2 {
        if let Some(mut frame) = mem.grant(cx.account, fictionet_core::Size::Small) {
            mem.append(&mut frame, &[0, KEEP]);
            each.step(
                &mut mem,
                &mut cx,
                Input::Below(fictionet_core::Told::Item(key, Rise::Item(frame))),
            );
        }
    }
    assert!(mem.waiting() > 0);
    bencher.counter(ItemsCount::new(PACKETS)).bench_local(|| {
        for _ in 0..PACKETS {
            divan::black_box(each.step(&mut mem, &mut cx, Input::Retry));
        }
    });
}

/// Every frame sent comes back once, unchanged and in order.
fn comes_back<R>(driver: &mut Driver<R>)
where
    R: Machine<FromBelow = Rise<Buffer, <R as Machine>::Fact>, ToBelow = Buffer>,
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    let frames = packets();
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
    let mut each = Driver::new(children(), Mem::heap(MEMORY));
    comes_back(&mut each);
    assert_eq!(each.root.upper.len(), CHILDREN as usize);
    assert_eq!(each.root.upper.dropped + each.root.upper.refused, 0);
    assert_eq!(each.root.lower.dropped, 0);
    let seen: u64 = (0..CHILDREN)
        .filter_map(|key| each.root.upper.get(&key))
        .map(|child| child.seen)
        .sum();
    assert_eq!(seen as usize, PACKETS);
    for key in 0..CHILDREN {
        let child = each.root.upper.account_of(&key).expect("a child");
        assert_eq!(each.mem.used(child), 0, "no child kept a buffer");
    }

    let mut over = Driver::new(stack(), Mem::heap(MEMORY));
    comes_back(&mut over);
    assert_eq!(over.root.upper.seen as usize, PACKETS);
    assert_eq!(over.root.lower.dropped, 0);
    assert_eq!(over.mem.used(over.mem.root()), 0, "every account at zero");
}
