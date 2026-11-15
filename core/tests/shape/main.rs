//! The shape, shown on running worlds: the one `Each`, streams whose
//! buffers are handed over, an `Either` and a `Then` that build what they
//! go on with, steps with no count, and the driver. Every test states a
//! property of what the world must do. None compares against bytes the
//! code under test produced.

mod far;
mod machines;
mod stack;

mod deep;
mod driver;
mod each;
mod fair;
mod keyed;
mod siblings;
mod streams;

use fictionet_core::{Buffer, Cx, Driver, In, Machine, Mem, Out, Path, Size, Time, frames};

use stack::Note;

/// When the tests start their clocks.
pub const T0: Time = Time(1_000);

/// The world at `now`: hands it the frames and returns the frames it
/// sent, in order, and when it wants to be stepped again.
pub fn step<R>(
    driver: &mut Driver<R>,
    now: Time,
    frames: &[Vec<u8>],
) -> (Vec<Vec<u8>>, Option<Time>)
where
    R: Machine<FromBelow = frames::Up<Note>, ToBelow = frames::Down, Fact = Note>,
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    let mut out = Vec::new();
    let next = driver.step(now, frames.iter().map(Vec::as_slice), |frame| {
        out.push(frame.to_vec())
    });
    (out, next)
}

/// The frames the world sends when it is handed `frames` at [`T0`].
pub fn send<R>(driver: &mut Driver<R>, frames: &[Vec<u8>]) -> Vec<Vec<u8>>
where
    R: Machine<FromBelow = frames::Up<Note>, ToBelow = frames::Down, Fact = Note>,
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    step(driver, T0, frames).0
}

/// The frames of `all` whose first byte is `key`.
pub fn of_key(all: &[Vec<u8>], key: u8) -> Vec<Vec<u8>> {
    all.iter()
        .filter(|frame| frame[0] == key)
        .cloned()
        .collect()
}

/// What a test that steps a machine itself steps it with: the memory and
/// the context of an outermost machine.
pub struct Hand {
    pub mem: Mem,
    pub cx: Cx,
}

impl Hand {
    /// Memory of `bytes` bytes, at [`T0`].
    pub fn new(bytes: usize) -> Self {
        let mem = Mem::heap(bytes);
        let cx = Cx {
            now: T0,
            account: mem.root(),
            path: Path::new(),
            to: Path::new(),
        };
        Hand { mem, cx }
    }

    /// A buffer of the root account with these bytes.
    pub fn buffer(&mut self, bytes: &[u8]) -> Buffer {
        let size = Size::fitting(bytes.len()).expect("a size that holds the bytes");
        let mut buffer = self.mem.grant(self.mem.root(), size).expect("memory");
        assert_eq!(self.mem.append(&mut buffer, bytes), bytes.len());
        buffer
    }

    /// One step of `machine`.
    pub fn step<M: Machine>(&mut self, machine: &mut M, input: In<M>) -> Out<M> {
        machine.step(&mut self.mem, &mut self.cx, input)
    }
}
