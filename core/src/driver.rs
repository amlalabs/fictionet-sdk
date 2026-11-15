//! The driver: the outermost machine, the memory, and the loop that steps
//! them.

use alloc::boxed::Box;
use crate::fork::Fork;

use crate::kind::{Rise, frames};
use crate::machine::{Cx, Gave, Gives, In, Input, Machine, Next, NextOf, Out, Takes, Time};
use crate::mem::{Backing, Fixed, Heap, Mem, Path, Size};

/// A world: its outermost machine and its memory. The outermost machine
/// needs frames below.
pub struct Driver<R: Machine, B> {
    /// The outermost machine.
    pub root: R,
    /// The allocator.
    pub mem: Mem<B>,
    next: NextOf<R>,
    cx: Cx,
    /// The frames that arrived and were not taken: the root took nothing,
    /// or there was no buffer for them.
    pub dropped: u64,
}

/// The context of the outermost machine before its first turn.
fn outermost<B: Backing>(mem: &Mem<B>, turn: u64) -> Cx {
    Cx {
        now: Time(0),
        account: mem.root(),
        path: Path::new(),
        to: Path::new(),
        work: 0,
        turn,
    }
}

impl<R: Machine, B: Backing> Driver<R, B> {
    /// A world of `root` over `mem`.
    pub fn new(root: R, mem: Mem<B>) -> Self {
        let cx = outermost(&mem, 0);
        Driver {
            root,
            mem,
            next: Next::START,
            cx,
            dropped: 0,
        }
    }

    /// What the root last said.
    pub fn next(&self) -> &NextOf<R> {
        &self.next
    }

    /// Steps the root once.
    fn run(&mut self, now: Time, input: In<R>) -> Out<R> {
        self.cx.now = now;
        self.cx.work = u32::MAX;
        let out = self.root.step(&mut self.mem, &mut self.cx, input);
        self.next = out.next;
        out
    }

    /// Pulls one thing from the root's upper side: what the world asks of
    /// the outside. With a key on a keyed side.
    pub fn pull(&mut self, now: Time, pick: Option<R::UpperKey>) -> Option<R::ToAbove> {
        if pick.is_none() && self.next.above.gives == Gives::Nothing {
            return None;
        }
        match self.run(now, Input::PullUp(pick)).gave {
            Gave::Up(up) => Some(up),
            Gave::Down(_) | Gave::Nothing => None,
        }
    }

    /// Gives the root something on its upper side: the outside's answer.
    /// Handed back untouched when the root does not take from above.
    pub fn give(&mut self, now: Time, down: R::FromAbove) -> Result<(), R::FromAbove> {
        if self.next.above.takes == Takes::Nothing {
            return Err(down);
        }
        self.run(now, Input::Above(down));
        Ok(())
    }
}

impl<R, B: Backing> Driver<R, B>
where
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
{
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
        self.cx.turn = self.cx.turn.wrapping_add(1);
        if self.next.due(now) {
            self.run(now, Input::Time);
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
                    self.run(now, Input::Below(Rise::Item(buffer)));
                }
                None => self.dropped = self.dropped.saturating_add(1),
            }
        }
        while self.mem.next_ready(&mut self.cx.to) {
            self.run(now, Input::Retry);
            self.cx.to.clear();
        }
        while self.next.below.gives != Gives::Nothing {
            let Gave::Down(frame) = self.run(now, Input::PullDown(None)).gave else {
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
}

/// A fork: a copy of the memory, on the heap, and of the root. The two
/// worlds share nothing from here on.
impl<R: Machine + Fork> Clone for Driver<R, Heap> {
    fn clone(&self) -> Self {
        let (mem, root) = self.mem.fork(&self.root);
        Driver {
            root,
            mem,
            next: self.next,
            cx: outermost(&self.mem, self.cx.turn),
            dropped: self.dropped,
        }
    }
}

impl<R: Machine + Fork, B: Backing> Driver<R, B> {
    /// A fork over other memory the caller hands over. Hands that memory
    /// back when it is smaller than this world's.
    pub fn fork_onto(&self, bytes: Box<[u8]>) -> Result<Driver<R, Fixed>, Box<[u8]>> {
        let (mem, root) = self.mem.fork_onto(bytes, &self.root)?;
        Ok(Driver {
            root,
            mem,
            next: self.next,
            cx: outermost(&self.mem, self.cx.turn),
            dropped: self.dropped,
        })
    }
}

/// The lab loop: steps a world from `from`, jumping the clock to each time
/// the world asks for, until it asks for nothing or for a time after
/// `until`. `out` is given each frame the world sends and when. Returns
/// the time it stopped at.
pub fn lab<R, B, O>(driver: &mut Driver<R, B>, from: Time, until: Time, mut out: O) -> Time
where
    B: Backing,
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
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
