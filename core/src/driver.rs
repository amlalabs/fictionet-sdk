//! The outermost machine, its memory, and the loop that steps them.

use crate::fork::Fork;
use crate::kind::{Rise, frames};
use crate::machine::{Cx, Gave, Gives, In, Input, Machine, Next, NextOf, Out, Takes, Time};
use crate::mem::{Mem, Size};

/// A world: its outermost machine and its memory.
pub struct Driver<R: Machine> {
    /// The outermost machine.
    pub root: R,
    /// The allocator.
    pub mem: Mem,
    next: NextOf<R>,
    cx: Cx,
    /// Incoming frames the root could not take or memory could not hold.
    pub dropped: u64,
}

fn outermost(mem: &Mem) -> Cx {
    Cx {
        now: Time(0),
        account: mem.root(),
    }
}

impl<R: Machine> Driver<R>
where
    R::LowerKey: Copy,
    R::UpperKey: Copy,
{
    /// A world of `root` over `mem`.
    pub fn new(root: R, mem: Mem) -> Self {
        Driver {
            root,
            next: Next::START,
            cx: outermost(&mem),
            mem,
            dropped: 0,
        }
    }

    /// What the root last said.
    pub fn next(&self) -> &NextOf<R> {
        &self.next
    }

    fn run(&mut self, now: Time, input: In<R>) -> Out<R> {
        self.cx.now = now;
        let out = self.root.step(&mut self.mem, &mut self.cx, input);
        self.next = out.next;
        out
    }

    /// Pulls once from the root's upper side. Then call [`Driver::step`]
    /// to bring the world to rest.
    pub fn pull(&mut self, now: Time, pick: Takes<R::UpperKey>) -> Option<R::ToAbove> {
        if self.next.above.gives == Gives::Nothing && !matches!(pick, Takes::Key(_)) {
            return None;
        }
        match self.run(now, Input::PullUp(pick)).gave {
            Gave::Up(up) => Some(up),
            Gave::Down(_) | Gave::Nothing => None,
        }
    }

    /// Gives once to the root's upper side, returning the input untouched
    /// if it takes nothing. Then call [`Driver::step`] to bring it to rest.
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
    fn rest<C, O>(&mut self, now: Time, can_take: &mut C, out: &mut O)
    where
        C: FnMut() -> bool,
        O: FnMut(&[u8]),
    {
        loop {
            let mut acted = false;
            if self.mem.next_ready() && self.next.wait && !self.next.done {
                self.run(now, Input::Retry);
                acted = true;
            }
            if self.next.below.gives != Gives::Nothing && can_take() {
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

    /// Brings the world to rest, then gives it each incoming frame alone,
    /// bringing it to rest again before the next. Returns its next deadline.
    ///
    /// Before every outgoing pull, `can_take` says whether the host can
    /// accept one whole frame. A true answer promises that `out` will
    /// accept that frame synchronously. A false answer leaves it in the
    /// root; time and memory retries still run. Call `step` again when the
    /// host has room, even if there is no deadline or incoming frame.
    /// The driver holds no outgoing frame between calls and adds no allocation.
    pub fn step<'f, I, C, O>(
        &mut self,
        now: Time,
        frames: I,
        mut can_take: C,
        mut out: O,
    ) -> Option<Time>
    where
        I: IntoIterator<Item = &'f [u8]>,
        C: FnMut() -> bool,
        O: FnMut(&[u8]),
    {
        self.rest(now, &mut can_take, &mut out);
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
            self.rest(now, &mut can_take, &mut out);
        }
        self.next.at
    }
}

/// A copy of the memory and root. The worlds share nothing.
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

/// Steps a world, jumping to each deadline through `until`. Checks
/// `can_take` before every outgoing pull and gives `out` each frame and
/// its time. Returns the time it stopped at.
pub fn lab<R, C, O>(
    driver: &mut Driver<R>,
    from: Time,
    until: Time,
    mut can_take: C,
    mut out: O,
) -> Time
where
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
    R::LowerKey: Copy,
    R::UpperKey: Copy,
    C: FnMut() -> bool,
    O: FnMut(Time, &[u8]),
{
    let mut now = from;
    loop {
        match driver.step(now, core::iter::empty(), &mut can_take, |frame| {
            out(now, frame)
        }) {
            Some(at) if at <= until => now = now.max(at),
            _ => return now,
        }
    }
}
