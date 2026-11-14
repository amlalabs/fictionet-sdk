//! Protocol layers: one way to stack any protocol on any carrier that has
//! the semantics it needs.
//!
//! A [`Port`] is one side of a boundary between two protocols: the events
//! that travel up through it and the commands that travel down. A
//! [`Layer`] sits between a lower port and an upper port. It takes events
//! from below and commands from above, and it gives commands downward and
//! events upward. It is a plain state machine: a struct, and functions
//! that move it. It holds no pointer to anything outside itself, so it
//! forks by copying its fields.
//!
//! Layers compose by type. [`Chain`]`<A, B>` puts `B` on top of `A`, and it
//! exists only when `B`'s lower port is `A`'s upper port, so a stream
//! protocol cannot be stacked on datagrams. [`Children`] runs one layer
//! for each child of a multiplexed port.
//!
//! # Who runs a layer
//!
//! One proc of a world owns a whole stack as a field, inside a
//! [`Driver`], beside the proc's [`Blocks`]. In its step the proc makes
//! an [`Env`] from its blocks and its room, feeds the driver what arrived
//! from below, runs it, and sends on what it gives. The proc waits on what
//! the stack waits on: the driver's [`deadline`](Driver::deadline), and
//! whatever the proc itself reads from.
//!
//! # Memory
//!
//! A layer allocates nothing on its own. It takes each block it keeps
//! from the proc's `Blocks`, through [`Env::take`], and gives it back
//! with [`Env::give`]. A take the proc's budget has no room for is
//! refused, and the refusal has already told the world the proc waits for
//! that room. The layer then leaves what it was doing undone and keeps
//! its input: it answers [`Admit::Blocked`], and is offered the same input
//! again when the proc is next stepped. A limit of the protocol's own,
//! such as the bytes one stream may buffer, is a number in the layer's
//! state that it checks before it asks.
//!
//! # Time
//!
//! A layer keeps its timers as plain data, usually a [`Timetable`], and
//! says when the first is due with [`Layer::deadline`]. The driver calls
//! [`Layer::on_time`] once that time has come. A layer that has more to
//! do right away says so by returning `true` from [`Layer::advance`].
//! Time and progress are what a layer returns, never a call it makes.
//!
//! The example to copy is `tests/echo.rs`: a framer and an echo, chained,
//! run by a proc of a plain world.

mod chain;
mod children;
mod driver;
mod env;
mod ports;
mod timers;

pub use chain::{Chain, Either};
pub use children::Children;
pub use driver::Driver;
pub use env::Env;
pub use fictionet_world::blocks::{Blocks, Piece, Refused};
pub use ports::{
    ByteStream, ChildId, DatagramCommand, DatagramEvent, Datagrams, MessageCommand, MessageEvent,
    Messages, Mux, MuxCommand, MuxEvent, Release, StreamCommand, StreamEvent,
};
pub use timers::Timetable;

use fictionet_world::time::Instant;

/// One side of a boundary between two protocols.
pub trait Port {
    /// What travels up through the port.
    type Event: Release;
    /// What travels down through it.
    type Command: Release;
}

/// The events of port `P`.
pub type EventOf<P> = <P as Port>::Event;
/// The commands of port `P`.
pub type CommandOf<P> = <P as Port>::Command;

/// The port above the top of a stack, and below a layer that is its own
/// carrier: nothing travels through it.
pub struct Top;

impl Port for Top {
    type Event = Never;
    type Command = Never;
}

/// What cannot be: the events and commands of [`Top`], and the work of a
/// layer that hands none off.
pub type Never = std::convert::Infallible;

/// Whether a layer took what it was offered.
#[must_use = "an input a layer did not take is offered again"]
#[derive(Debug, PartialEq, Eq)]
pub enum Admit<T> {
    /// It took it.
    Taken,
    /// It has no room for it now, and hands it back unchanged. Whoever
    /// offered it keeps it and offers it again.
    Blocked(T),
}

/// A protocol between two ports, as a plain state machine.
///
/// Every function takes the [`Env`] of the step it runs in. A function
/// that returns an error ends the stack: the driver hands the error to
/// the proc, which retires the stack.
pub trait Layer: Sized {
    /// The port below.
    type Lower: Port;
    /// The port above.
    type Upper: Port;
    /// Work the layer hands to its proc to run, as a step of the proc's
    /// world: a lookup, a decision that needs the world's state. [`Never`]
    /// for a layer that hands none off.
    type Work;
    /// What that work gives back.
    type Done;
    /// Why the layer ends its stack.
    type Error;

    /// Takes an event from below.
    fn on_event(
        &mut self,
        env: &mut Env<'_>,
        event: EventOf<Self::Lower>,
    ) -> Result<Admit<EventOf<Self::Lower>>, Self::Error>;

    /// Takes a command from above.
    fn on_command(
        &mut self,
        env: &mut Env<'_>,
        command: CommandOf<Self::Upper>,
    ) -> Result<Admit<CommandOf<Self::Upper>>, Self::Error>;

    /// The next command for the layer below, if it has one.
    fn take_command(&mut self, env: &mut Env<'_>) -> Option<CommandOf<Self::Lower>>;

    /// The next event for the layer above, if it has one.
    fn take_event(&mut self, env: &mut Env<'_>) -> Option<EventOf<Self::Upper>>;

    /// When the layer next needs [`on_time`](Self::on_time), if ever.
    fn deadline(&self) -> Option<Instant> {
        None
    }

    /// The time [`deadline`](Self::deadline) named has come.
    fn on_time(&mut self, env: &mut Env<'_>) -> Result<(), Self::Error> {
        let _ = env;
        Ok(())
    }

    /// Moves on what the layer holds inside itself, one pass, and says
    /// whether anything moved. A [`Chain`] moves events and commands
    /// between its two parts here.
    fn advance(&mut self, env: &mut Env<'_>) -> Result<bool, Self::Error> {
        let _ = env;
        Ok(false)
    }

    /// The next piece of work for the proc to run, if the layer has one.
    fn take_work(&mut self) -> Option<Self::Work> {
        None
    }

    /// A piece of work the proc ran is done.
    fn on_done(&mut self, env: &mut Env<'_>, done: Self::Done) -> Result<(), Self::Error> {
        let _ = (env, done);
        Ok(())
    }

    /// Ends the layer, giving back every block it holds.
    fn retire(self, env: &mut Env<'_>);
}
