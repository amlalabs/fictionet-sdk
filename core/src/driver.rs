//! The driver: the outermost machine, the memory, and the loop that steps
//! them.

use fictionet_buf::Fork;

use crate::kind::{Frames, Rise};
use crate::machine::{
    Cx, FromAbove, Gave, Gives, In, Input, Machine, Next, NextOf, Out, Takes, Time, Up, UpperKey,
};
use crate::mem::{Mem, Path, Size};

/// A world: its outermost machine and its memory.
pub struct Driver<'m, R: Machine<Lower = Frames>> {
    /// The outermost machine.
    pub root: R,
    /// The allocator.
    pub mem: Mem<'m>,
    next: NextOf<R>,
    path: Path,
    target: Path,
    turn: u64,
    /// The frames that arrived and were not taken: the root took nothing,
    /// or there was no buffer for them.
    pub dropped: u64,
}

impl<'m, R: Machine<Lower = Frames>> Driver<'m, R> {
    /// A world of `root` over `mem`.
    pub fn new(root: R, mem: Mem<'m>) -> Self {
        Driver {
            root,
            mem,
            next: Next::START,
            path: Path::new(),
            target: Path::new(),
            turn: 0,
            dropped: 0,
        }
    }

    /// What the root last said.
    pub fn next(&self) -> &NextOf<R> {
        &self.next
    }

    fn run(&mut self, now: Time, retry: bool, input: In<R>) -> Out<R> {
        self.path.clear();
        let mut cx = Cx {
            now,
            account: self.mem.root(),
            mem: &mut self.mem,
            path: &mut self.path,
            to: if retry { self.target.keys() } else { &[] },
            work: u32::MAX,
            turn: self.turn,
        };
        let out = self.root.step(&mut cx, input);
        self.next = out.next;
        out
    }

    /// One turn at time `now`. Tells the root the time when its time has
    /// come, hands it the frames that arrived, sends "try again" down the
    /// path of each waiter the allocator holds a buffer for, and gives
    /// `out` each frame the root wants sent. Returns when to call again:
    /// `now` when work is left over.
    pub fn step<'f, I, O>(&mut self, now: Time, frames: I, mut out: O) -> Option<Time>
    where
        I: IntoIterator<Item = &'f [u8]>,
        O: FnMut(&[u8]),
    {
        self.turn = self.turn.wrapping_add(1);
        if self.next.due(now) {
            self.run(now, false, Input::Time);
        }
        for frame in frames {
            let buffer = if self.next.below.takes == Takes::Nothing {
                None
            } else {
                Size::fitting(frame.len()).and_then(|size| self.mem.grant(self.mem.root(), size))
            };
            match buffer {
                Some(mut buffer) => {
                    self.mem.append(&mut buffer, frame);
                    self.run(now, false, Input::Below(Rise::Item(buffer)));
                }
                None => self.dropped = self.dropped.saturating_add(1),
            }
        }
        while self.mem.next_ready(&mut self.target) {
            self.run(now, true, Input::Retry);
        }
        while self.next.below.gives != Gives::Nothing {
            let Gave::Down(frame) = self.run(now, false, Input::PullDown(None)).gave else {
                break;
            };
            out(self.mem.bytes(&frame));
            self.mem.free(frame);
        }
        if self.next.due(now) || self.mem.ready() > 0 {
            Some(now)
        } else {
            self.next.at
        }
    }

    /// Pulls one thing from the root's upper side: what the world asks of
    /// the outside. With a key on a keyed side.
    pub fn pull(&mut self, now: Time, pick: Option<UpperKey<R>>) -> Option<Up<R>> {
        if pick.is_none() && self.next.above.gives == Gives::Nothing {
            return None;
        }
        match self.run(now, false, Input::PullUp(pick)).gave {
            Gave::Up(up) => Some(up),
            _ => None,
        }
    }

    /// Gives the root something on its upper side: the outside's answer.
    /// Handed back untouched when the root does not take from above.
    pub fn give(&mut self, now: Time, down: FromAbove<R>) -> Result<(), FromAbove<R>> {
        if self.next.above.takes == Takes::Nothing {
            return Err(down);
        }
        self.run(now, false, Input::Above(down));
        Ok(())
    }
}

impl<R: Machine<Lower = Frames> + Fork> Driver<'_, R> {
    /// A fork: a copy of the root and of the memory, on the heap. The two
    /// worlds share nothing from here on.
    pub fn fork(&self) -> Driver<'static, R> {
        Driver {
            root: self.root.fork(),
            mem: self.mem.fork(),
            next: self.next,
            path: Path::new(),
            target: Path::new(),
            turn: self.turn,
            dropped: self.dropped,
        }
    }

    /// A fork over other memory the caller owns. Nothing when that memory
    /// is smaller than this world's.
    pub fn fork_onto<'b>(&self, bytes: &'b mut [u8]) -> Option<Driver<'b, R>> {
        Some(Driver {
            root: self.root.fork(),
            mem: self.mem.fork_onto(bytes)?,
            next: self.next,
            path: Path::new(),
            target: Path::new(),
            turn: self.turn,
            dropped: self.dropped,
        })
    }
}

/// The lab loop: steps a world from `from`, jumping the clock to each time
/// the world asks for, until it asks for nothing or for a time after
/// `until`. `out` is given each frame the world sends and when. Returns
/// the time it stopped at.
pub fn lab<R, O>(driver: &mut Driver<'_, R>, from: Time, until: Time, mut out: O) -> Time
where
    R: Machine<Lower = Frames>,
    O: FnMut(Time, &[u8]),
{
    let mut now = from;
    loop {
        match driver.step(now, core::iter::empty(), |frame| out(now, frame)) {
            Some(at) if at <= until => now = now.max(at),
            _ => return now,
        }
    }
}
