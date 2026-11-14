//! [`Chain`]: one layer on top of another.

use fictionet_world::time::Instant;

use crate::{Admit, CommandOf, Env, EventOf, Layer, Release};

/// `B` on top of `A`. It exists as a layer only when `B`'s lower port is
/// `A`'s upper port.
///
/// Events `A` gives go to `B`, and commands `B` gives go to `A`, in
/// [`advance`](Layer::advance). What the taker has no room for stays with
/// the chain, one event and one command, and is offered again in the next
/// pass, so nothing is lost and nothing is taken from the giver past what
/// the taker can hold.
pub struct Chain<A: Layer, B: Layer<Lower = A::Upper>> {
    lower: A,
    upper: B,
    /// An event from `lower` that `upper` had no room for.
    up: Option<EventOf<A::Upper>>,
    /// A command from `upper` that `lower` had no room for.
    down: Option<CommandOf<A::Upper>>,
}

/// One of two: the work, the result or the error of one part of a
/// [`Chain`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Either<L, U> {
    /// The lower part's.
    Lower(L),
    /// The upper part's.
    Upper(U),
}

impl<A: Layer, B: Layer<Lower = A::Upper>> Chain<A, B> {
    /// `upper` on top of `lower`.
    pub fn new(lower: A, upper: B) -> Chain<A, B> {
        Chain {
            lower,
            upper,
            up: None,
            down: None,
        }
    }

    /// The lower part.
    pub fn lower(&self) -> &A {
        &self.lower
    }

    /// The upper part.
    pub fn upper(&self) -> &B {
        &self.upper
    }
}

type ChainError<A, B> = Either<<A as Layer>::Error, <B as Layer>::Error>;

impl<A: Layer, B: Layer<Lower = A::Upper>> Layer for Chain<A, B> {
    type Lower = A::Lower;
    type Upper = B::Upper;
    type Work = Either<A::Work, B::Work>;
    type Done = Either<A::Done, B::Done>;
    type Error = ChainError<A, B>;

    fn on_event(
        &mut self,
        env: &mut Env<'_>,
        event: EventOf<A::Lower>,
    ) -> Result<Admit<EventOf<A::Lower>>, ChainError<A, B>> {
        self.lower.on_event(env, event).map_err(Either::Lower)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_>,
        command: CommandOf<B::Upper>,
    ) -> Result<Admit<CommandOf<B::Upper>>, ChainError<A, B>> {
        self.upper.on_command(env, command).map_err(Either::Upper)
    }

    fn take_command(&mut self, env: &mut Env<'_>) -> Option<CommandOf<A::Lower>> {
        self.lower.take_command(env)
    }

    fn take_event(&mut self, env: &mut Env<'_>) -> Option<EventOf<B::Upper>> {
        self.upper.take_event(env)
    }

    fn deadline(&self) -> Option<Instant> {
        match (self.lower.deadline(), self.upper.deadline()) {
            (Some(lower), Some(upper)) => Some(lower.min(upper)),
            (lower, upper) => lower.or(upper),
        }
    }

    fn on_time(&mut self, env: &mut Env<'_>) -> Result<(), ChainError<A, B>> {
        let now = env.now();
        if self.lower.deadline().is_some_and(|at| at <= now) {
            self.lower.on_time(env).map_err(Either::Lower)?;
        }
        if self.upper.deadline().is_some_and(|at| at <= now) {
            self.upper.on_time(env).map_err(Either::Upper)?;
        }
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_>) -> Result<bool, ChainError<A, B>> {
        let mut moved = self.lower.advance(env).map_err(Either::Lower)?;
        moved |= self.upper.advance(env).map_err(Either::Upper)?;
        while let Some(event) = self.up.take().or_else(|| self.lower.take_event(env)) {
            match self.upper.on_event(env, event).map_err(Either::Upper)? {
                Admit::Taken => moved = true,
                Admit::Blocked(event) => {
                    self.up = Some(event);
                    break;
                }
            }
        }
        while let Some(command) = self.down.take().or_else(|| self.upper.take_command(env)) {
            match self.lower.on_command(env, command).map_err(Either::Lower)? {
                Admit::Taken => moved = true,
                Admit::Blocked(command) => {
                    self.down = Some(command);
                    break;
                }
            }
        }
        Ok(moved)
    }

    fn take_work(&mut self) -> Option<Either<A::Work, B::Work>> {
        match self.lower.take_work() {
            Some(work) => Some(Either::Lower(work)),
            None => self.upper.take_work().map(Either::Upper),
        }
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_>,
        done: Either<A::Done, B::Done>,
    ) -> Result<(), ChainError<A, B>> {
        match done {
            Either::Lower(done) => self.lower.on_done(env, done).map_err(Either::Lower),
            Either::Upper(done) => self.upper.on_done(env, done).map_err(Either::Upper),
        }
    }

    fn retire(self, env: &mut Env<'_>) {
        if let Some(event) = self.up {
            event.release(env);
        }
        if let Some(command) = self.down {
            command.release(env);
        }
        self.lower.retire(env);
        self.upper.retire(env);
    }
}
