//! Drives the outermost machine with owned or borrowed frames.

use crate::{Cx, Gave, Gives, In, Input, Machine, Next, Out, Rise, Takes, Time};

/// A world whose state can be cloned with its root.
#[derive(Clone)]
pub struct Driver<R: Machine> {
    /// The outermost machine.
    pub root: R,
    next: Next,
    cx: Cx,
    /// Incoming frames refused by the root.
    pub dropped: u64,
}

impl<R: Machine> Driver<R> {
    /// Starts a world with its first time step pending.
    pub fn new(root: R) -> Self {
        Self {
            root,
            next: Next::START,
            cx: Cx { now: Time(0) },
            dropped: 0,
        }
    }

    /// What the root last reported.
    pub fn next(&self) -> &Next {
        &self.next
    }

    fn run(&mut self, now: Time, input: In<R>) -> Out<R> {
        self.cx.now = now;
        let out = self.root.step(&mut self.cx, input);
        self.next = out.next;
        out
    }

    /// Pulls once from above. Call [`Self::step`] to bring the world to rest.
    pub fn pull(&mut self, now: Time, pick: Takes) -> Option<R::ToAbove> {
        if self.next.above.gives == Gives::Nothing {
            return None;
        }
        match self.run(now, Input::PullUp(pick)).gave {
            Gave::Up(up) => Some(up),
            Gave::Down(_) | Gave::Nothing => None,
        }
    }

    /// Gives once from above, returning a refused value untouched.
    pub fn give(&mut self, now: Time, down: R::FromAbove) -> Result<(), R::FromAbove> {
        if self.next.above.takes == Takes::Nothing {
            return Err(down);
        }
        self.run(now, Input::Above(down));
        Ok(())
    }
}

impl<R, B> Driver<R>
where
    R: Machine<FromBelow = Rise<B, <R as Machine>::Fact>>,
    B: AsRef<[u8]>,
    R::ToBelow: AsRef<[u8]>,
{
    fn rest<C, O>(&mut self, now: Time, can_take: &mut C, out: &mut O)
    where
        C: FnMut() -> bool,
        O: FnMut(&[u8]),
    {
        loop {
            let mut acted = false;
            if self.next.below.gives != Gives::Nothing && can_take() {
                if let Gave::Down(frame) = self.run(now, Input::PullDown(Takes::Next)).gave {
                    out(frame.as_ref());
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

    /// Brings the world to rest, then hands each incoming frame to the root
    /// by moving it and brings the world to rest again.
    ///
    /// Before each outgoing pull, `can_take` promises that `out` can accept
    /// that whole frame synchronously. A blocked host leaves output in the
    /// root while time steps continue. This method allocates nothing.
    pub fn step<I, C, O>(
        &mut self,
        now: Time,
        frames: I,
        mut can_take: C,
        mut out: O,
    ) -> Option<Time>
    where
        I: IntoIterator<Item = B>,
        C: FnMut() -> bool,
        O: FnMut(&[u8]),
    {
        self.rest(now, &mut can_take, &mut out);
        for frame in frames {
            if self.next.below.takes == Takes::Nothing {
                self.dropped = self.dropped.saturating_add(1);
            } else {
                self.run(now, Input::Below(Rise::Item(frame)));
            }
            self.rest(now, &mut can_take, &mut out);
        }
        self.next.at
    }

    /// Advances through requested deadlines until none remain before `until`.
    pub fn run_until<C, O>(&mut self, from: Time, until: Time, mut can_take: C, mut out: O) -> Time
    where
        C: FnMut() -> bool,
        O: FnMut(Time, &[u8]),
    {
        let mut now = from;
        loop {
            match self.step(now, core::iter::empty(), &mut can_take, |frame| {
                out(now, frame)
            }) {
                Some(at) if at <= until => now = now.max(at),
                _ => return now,
            }
        }
    }
}
