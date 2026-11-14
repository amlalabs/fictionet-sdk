//! [`Driver`]: how a proc runs the stack it owns.

use fictionet_world::time::Instant;
use fictionet_world::world::TURN;

use crate::{Admit, CommandOf, Env, EventOf, Layer, Release};

/// A stack, as the proc that owns it runs it. The proc keeps the driver
/// as a field beside its [`Blocks`](crate::Blocks), and in each step:
///
/// 1. offers what arrived from below with [`deliver`](Self::deliver),
///    while the driver is [`ready`](Self::ready) for more;
/// 2. calls [`run`](Self::run);
/// 3. sends on each [`take_command`](Self::take_command) and handles each
///    [`take_event`](Self::take_event), stopping where it cannot send;
/// 4. waits for [`deadline`](Self::deadline) and for what it reads from,
///    or goes again at once when [`run`](Self::run) said so.
///
/// An error ends the stack. The proc then calls [`retire`](Self::retire)
/// and ends the connection as its carrier does.
pub struct Driver<L: Layer> {
    layer: L,
    /// An event from below the stack had no room for. It is offered
    /// first in the next run, so the stack's input keeps its order.
    held: Option<EventOf<L::Lower>>,
}

impl<L: Layer> Driver<L> {
    /// A driver of `layer`.
    pub fn new(layer: L) -> Driver<L> {
        Driver { layer, held: None }
    }

    /// The stack.
    pub fn layer(&self) -> &L {
        &self.layer
    }

    /// Whether the driver takes another event from below now. While it
    /// holds one the stack had no room for, it does not, and the proc
    /// leaves the rest where it is: in its link, counted against whoever
    /// pays for that.
    pub fn ready(&self) -> bool {
        self.held.is_none()
    }

    /// Offers the stack `event` from below. One the stack has no room
    /// for is kept and offered again by [`run`](Self::run).
    ///
    /// # Panics
    ///
    /// When the driver is not [`ready`](Self::ready).
    pub fn deliver(&mut self, env: &mut Env<'_>, event: EventOf<L::Lower>) -> Result<(), L::Error> {
        assert!(self.held.is_none(), "an event is offered to a ready driver");
        if let Admit::Blocked(event) = self.layer.on_event(env, event)? {
            self.held = Some(event);
        }
        Ok(())
    }

    /// Gives the stack a command from above its top, for a stack whose
    /// upper port is not [`Top`](crate::Top).
    pub fn command(
        &mut self,
        env: &mut Env<'_>,
        command: CommandOf<L::Upper>,
    ) -> Result<Admit<CommandOf<L::Upper>>, L::Error> {
        self.layer.on_command(env, command)
    }

    /// Runs the stack: offers the held event again, tells the stack the
    /// time has come if its deadline has, and moves it on until nothing
    /// moves, for at most [`TURN`] passes. Returns whether the proc should
    /// go again at once: the stack still moved in its last pass, or a
    /// layer asked.
    pub fn run(&mut self, env: &mut Env<'_>) -> Result<bool, L::Error> {
        if let Some(event) = self.held.take()
            && let Admit::Blocked(event) = self.layer.on_event(env, event)?
        {
            self.held = Some(event);
        }
        if self.layer.deadline().is_some_and(|at| at <= env.now()) {
            self.layer.on_time(env)?;
        }
        let mut moving = true;
        for _ in 0..TURN {
            moving = self.layer.advance(env)?;
            if !moving {
                break;
            }
        }
        Ok(moving || env.wants_again())
    }

    /// The next command for the carrier below the stack.
    pub fn take_command(&mut self, env: &mut Env<'_>) -> Option<CommandOf<L::Lower>> {
        self.layer.take_command(env)
    }

    /// The next event from the top of the stack, for a stack whose upper
    /// port is not [`Top`](crate::Top).
    pub fn take_event(&mut self, env: &mut Env<'_>) -> Option<EventOf<L::Upper>> {
        self.layer.take_event(env)
    }

    /// When the stack next needs a run for its timers.
    pub fn deadline(&self) -> Option<Instant> {
        self.layer.deadline()
    }

    /// The next piece of work a layer hands the proc to run.
    pub fn take_work(&mut self) -> Option<L::Work> {
        self.layer.take_work()
    }

    /// A piece of work the proc ran is done.
    pub fn done(&mut self, env: &mut Env<'_>, done: L::Done) -> Result<(), L::Error> {
        self.layer.on_done(env, done)
    }

    /// Ends the stack, giving back every block it holds.
    pub fn retire(self, env: &mut Env<'_>) {
        if let Some(event) = self.held {
            event.release(env);
        }
        self.layer.retire(env);
    }
}
