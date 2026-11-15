//! The driver: the outermost machine, the memory, and the loop that steps
//! them.

use crate::fork::Fork;
use crate::kind::{Rise, frames};
use crate::machine::{Cx, Gave, Gives, In, Input, Machine, Next, NextOf, Out, Takes, Time};
use crate::mem::{Mem, Path, Size};

/// A world: its outermost machine and its memory. The outermost machine
/// needs frames below.
pub struct Driver<R: Machine> {
    /// The outermost machine.
    pub root: R,
    /// The allocator.
    pub mem: Mem,
    next: NextOf<R>,
    cx: Cx,
    /// The frames that arrived and were not taken: the root took nothing,
    /// or there was no buffer for them.
    pub dropped: u64,
}

/// The context of the outermost machine.
fn outermost(mem: &Mem) -> Cx {
    Cx {
        now: Time(0),
        account: mem.root(),
        path: Path::new(),
        to: Path::new(),
    }
}

impl<R: Machine> Driver<R>
where
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    /// A world of `root` over `mem`.
    pub fn new(root: R, mem: Mem) -> Self {
        let cx = outermost(&mem);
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
        let out = self.root.step(&mut self.mem, &mut self.cx, input);
        self.next = out.next;
        out
    }

    /// Pulls one thing from the root's upper side: what the world asks of
    /// the outside. `pick` is what the outside takes. The root is stepped
    /// once: [`Driver::step`] then brings the world to rest.
    pub fn pull(&mut self, now: Time, pick: Takes<R::UpperKey>) -> Option<R::ToAbove> {
        if self.next.above.gives == Gives::Nothing && !matches!(pick, Takes::Key(_)) {
            return None;
        }
        match self.run(now, Input::PullUp(pick)).gave {
            Gave::Up(up) => Some(up),
            Gave::Down(_) | Gave::Nothing => None,
        }
    }

    /// Gives the root something on its upper side: the outside's answer.
    /// Handed back untouched when the root does not take from above. The
    /// root is stepped once: [`Driver::step`] then brings the world to
    /// rest.
    pub fn give(&mut self, now: Time, down: R::FromAbove) -> Result<(), R::FromAbove> {
        if matches!(self.next.above.takes, Takes::Nothing) {
            return Err(down);
        }
        self.run(now, Input::Above(down));
        Ok(())
    }
}

impl<R> Driver<R>
where
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    /// Brings the world to rest at `now`. Each round does three things,
    /// each when there is cause: sends "try again" down the path of a
    /// waiter the allocator holds a buffer for, gives `out` one frame the
    /// root wants sent, and steps the root with the time when it says it
    /// has more to do or its time has come. A round that did none of the
    /// three is the last. Every round offers all three, so frames going
    /// out do not hold back a machine that waits for its step. Nothing is
    /// counted: a root that always has more is stepped for ever.
    fn rest<O: FnMut(&[u8])>(&mut self, now: Time, out: &mut O) {
        loop {
            let mut acted = false;
            if self.mem.next_ready(&mut self.cx.to) {
                self.run(now, Input::Retry);
                self.cx.to.clear();
                acted = true;
            }
            if self.next.below.gives != Gives::Nothing {
                if let Gave::Down(frame) = self.run(now, Input::PullDown(Takes::Next)).gave {
                    out(self.mem.bytes(&frame));
                    self.mem.free(frame);
                }
                acted = true;
            }
            if self.next.due(now) {
                self.run(now, Input::Time);
                acted = true;
            }
            if !acted {
                return;
            }
        }
    }

    /// The world at time `now`. It is first brought to rest. Then each
    /// frame that arrived goes in alone, and the world is brought to rest
    /// again, with its frames given to `out`, before the next frame goes
    /// in. Returns when the root next wants the time, which is after
    /// `now`.
    pub fn step<'f, I, O>(&mut self, now: Time, frames: I, mut out: O) -> Option<Time>
    where
        I: IntoIterator<Item = &'f [u8]>,
        O: FnMut(&[u8]),
    {
        self.rest(now, &mut out);
        for frame in frames {
            let buffer = if matches!(self.next.below.takes, Takes::Nothing) {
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
            self.rest(now, &mut out);
        }
        self.next.at
    }
}

/// A fork: a copy of the memory and of the root. The two worlds share
/// nothing from here on.
impl<R: Machine + Fork> Clone for Driver<R>
where
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    fn clone(&self) -> Self {
        let (mem, root) = self.mem.fork(&self.root);
        Driver {
            root,
            mem,
            next: self.next,
            cx: outermost(&self.mem),
            dropped: self.dropped,
        }
    }
}

/// The lab loop: steps a world from `from`, jumping the clock to each time
/// the world asks for, until it asks for nothing or for a time after
/// `until`. `out` is given each frame the world sends and when. Returns
/// the time it stopped at.
pub fn lab<R, O>(driver: &mut Driver<R>, from: Time, until: Time, mut out: O) -> Time
where
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
    R::LowerKey: Copy,
    R::UpperKey: Copy,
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
