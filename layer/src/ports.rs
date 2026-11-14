//! The ports the stdlib's layers meet at.

use std::marker::PhantomData;

use fictionet_world::blocks::Piece;

use crate::{Env, Never, Port};

/// What travels through a port and may hold blocks: giving it back gives
/// back every [`Piece`] in it. Whoever ends up with an event or a command
/// it will not pass on, such as a stack that is retiring, gives it back
/// this way, since a piece is never just dropped.
pub trait Release {
    /// Gives back every piece this holds.
    fn release(self, env: &mut Env<'_>);
}

impl Release for Piece {
    fn release(self, env: &mut Env<'_>) {
        env.give(self);
    }
}

impl Release for Never {
    fn release(self, _: &mut Env<'_>) {
        match self {}
    }
}

/// An ordered stream of bytes, each way.
pub struct ByteStream;

/// What a byte stream brings up.
#[derive(Debug, PartialEq, Eq)]
pub enum StreamEvent {
    /// The next bytes.
    Bytes(Piece),
    /// The peer sends no more.
    End,
    /// The stream broke.
    Reset,
}

/// What goes down a byte stream.
#[derive(Debug, PartialEq, Eq)]
pub enum StreamCommand {
    /// The next bytes to send.
    Bytes(Piece),
    /// Send no more.
    Shutdown,
    /// Break the stream.
    Reset,
}

impl Release for StreamEvent {
    fn release(self, env: &mut Env<'_>) {
        if let StreamEvent::Bytes(piece) = self {
            env.give(piece);
        }
    }
}

impl Release for StreamCommand {
    fn release(self, env: &mut Env<'_>) {
        if let StreamCommand::Bytes(piece) = self {
            env.give(piece);
        }
    }
}

impl Port for ByteStream {
    type Event = StreamEvent;
    type Command = StreamCommand;
}

/// Whole datagrams, each with the address `A` of its other end.
pub struct Datagrams<A>(PhantomData<fn() -> A>);

/// A datagram that arrived.
#[derive(Debug, PartialEq, Eq)]
pub struct DatagramEvent<A> {
    /// Who sent it.
    pub from: A,
    /// Its bytes.
    pub bytes: Piece,
}

/// A datagram to send.
#[derive(Debug, PartialEq, Eq)]
pub struct DatagramCommand<A> {
    /// Who it is for.
    pub to: A,
    /// Its bytes.
    pub bytes: Piece,
}

impl<A> Release for DatagramEvent<A> {
    fn release(self, env: &mut Env<'_>) {
        env.give(self.bytes);
    }
}

impl<A> Release for DatagramCommand<A> {
    fn release(self, env: &mut Env<'_>) {
        env.give(self.bytes);
    }
}

impl<A> Port for Datagrams<A> {
    type Event = DatagramEvent<A>;
    type Command = DatagramCommand<A>;
}

/// Whole messages: `In` upward and `Out` downward.
pub struct Messages<In, Out>(PhantomData<fn() -> (In, Out)>);

/// What a message port brings up.
#[derive(Debug, PartialEq, Eq)]
pub enum MessageEvent<In> {
    /// A message.
    Message(In),
    /// No more will come.
    End,
}

/// What goes down a message port.
#[derive(Debug, PartialEq, Eq)]
pub enum MessageCommand<Out> {
    /// A message to send.
    Message(Out),
    /// No more will be sent.
    End,
}

impl<In: Release> Release for MessageEvent<In> {
    fn release(self, env: &mut Env<'_>) {
        if let MessageEvent::Message(message) = self {
            message.release(env);
        }
    }
}

impl<Out: Release> Release for MessageCommand<Out> {
    fn release(self, env: &mut Env<'_>) {
        if let MessageCommand::Message(message) = self {
            message.release(env);
        }
    }
}

impl<In: Release, Out: Release> Port for Messages<In, Out> {
    type Event = MessageEvent<In>;
    type Command = MessageCommand<Out>;
}

/// The name of one child of a multiplexed port: an HTTP/2 stream, an SSH
/// channel, a QUIC stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ChildId(pub u64);

/// Many children, each a port `P`, over one carrier.
pub struct Mux<P>(PhantomData<fn() -> P>);

/// What a multiplexed port brings up.
pub enum MuxEvent<P: Port> {
    /// The peer opened a child.
    Opened(ChildId),
    /// An event of one child.
    Child(ChildId, P::Event),
    /// A child is gone, whoever ended it.
    Closed(ChildId),
}

/// What goes down a multiplexed port.
pub enum MuxCommand<P: Port> {
    /// A command of one child.
    Child(ChildId, P::Command),
    /// Refuse a child the peer opened, or end one.
    Close(ChildId),
}

impl<P: Port> Release for MuxEvent<P> {
    fn release(self, env: &mut Env<'_>) {
        if let MuxEvent::Child(_, event) = self {
            event.release(env);
        }
    }
}

impl<P: Port> Release for MuxCommand<P> {
    fn release(self, env: &mut Env<'_>) {
        if let MuxCommand::Child(_, command) = self {
            command.release(env);
        }
    }
}

impl<P: Port> Port for Mux<P> {
    type Event = MuxEvent<P>;
    type Command = MuxCommand<P>;
}
