//! The shape, proved on nine scenarios, a sub-world, and the two
//! combinators the scenarios do not reach. Every test states a property
//! of what the world must do. None compares against bytes the code under
//! test produced.

mod far;
mod machines;
mod stack;

mod a_two_keys;
mod b_either;
mod c_memory;
mod d_nested;
mod e_ask;
mod f_among;
mod g_end_fork;
mod h_kinds;
mod i_backpressure;
mod subworld;
mod then;
mod turns;

use fictionet_core::{Backing, Buffer, Driver, Machine, Mem, Rise, Route, Time, frames};

use stack::Note;

/// When the tests start their clocks.
pub const T0: Time = Time(1_000);

/// One turn: hands the world the frames and returns the frames it sent
/// and when it wants to be stepped again.
pub fn step<
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
    B: Backing,
>(
    driver: &mut Driver<R, B>,
    now: Time,
    frames: &[Vec<u8>],
) -> (Vec<Vec<u8>>, Option<Time>) {
    let mut out = Vec::new();
    let next = driver.step(now, frames.iter().map(Vec::as_slice), |frame| {
        out.push(frame.to_vec())
    });
    (out, next)
}

/// Hands the world the frames and steps it at `now` until it has no work
/// left over. Returns the frames it sent.
pub fn run<
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
    B: Backing,
>(
    driver: &mut Driver<R, B>,
    now: Time,
    frames: &[Vec<u8>],
) -> Vec<Vec<u8>> {
    let (mut out, mut next) = step(driver, now, frames);
    let mut turns = 0;
    while next == Some(now) {
        let (more, after) = step(driver, now, &[]);
        out.extend(more);
        next = after;
        turns += 1;
        assert!(turns < 10_000, "the world never came to rest");
    }
    out
}

/// The key of a frame: the byte at a place.
#[derive(Clone, Copy)]
pub struct ByteAt(usize);

/// The key of a frame: the byte at `at`.
pub fn byte(at: usize) -> ByteAt {
    ByteAt(at)
}

impl Route<u8, Rise<Buffer, Note>> for ByteAt {
    fn route<B: Backing>(&self, mem: &Mem<B>, up: &Rise<Buffer, Note>) -> Option<u8> {
        match up {
            Rise::Item(frame) => mem.bytes(frame).get(self.0).copied(),
            Rise::Fact(_) => None,
        }
    }
}

/// The frames of `all` that start with `key`.
pub fn of_key(all: &[Vec<u8>], key: u8) -> Vec<Vec<u8>> {
    all.iter()
        .filter(|frame| frame[0] == key)
        .cloned()
        .collect()
}
