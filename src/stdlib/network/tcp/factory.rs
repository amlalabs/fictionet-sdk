//! Replaces one connection's TCP layer while retaining the host and application boundaries.

use super::{Handshake, TcpLayer};
use fictionet::Packet;
use fictionet::RunBoxed;
use fictionet::stdlib::layer::{
    Admit, ByteStream, Env, Layer, PacketCommand, PacketEvent, Packets, StreamCommand, StreamEvent,
};
use fictionet::stdlib::network::{Flow, packet::CheckedIpPacket};
use fictionet::stdlib::services::stack::{BoxError, Erased, Erases, Kept};
use fictionet::time::Duration;
use fictionet_buf::{Audit, Fork};
use smoltcp::socket::tcp::State;
use std::sync::Arc;

/// Builds a transport after its connection proc has admitted its native state.
pub trait Build<O: super::ConnectionOptions> {
    /// The packet-to-stream layer owned by the connection.
    type Transport: Transport;
    /// Wraps or replaces the admitted native transport.
    fn build(&self, flow: Flow, tcp: TcpLayer<O>) -> Self::Transport;
}

/// Keeps the native TCP transport without wrapping it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Audit, Fork)]
pub struct Native;

impl<O: super::ConnectionOptions> Build<O> for Native {
    type Transport = TcpLayer<O>;
    fn build(&self, _: Flow, tcp: TcpLayer<O>) -> Self::Transport {
        tcp
    }
}

/// A newly opened transport, before it receives application data.
pub struct Opening {
    /// The native transport, ready to wrap or replace.
    pub tcp: TcpLayer,
    /// The machine and endpoints of this connection.
    pub flow: Flow,
}

/// One connection's packet-to-byte-stream transport.
pub struct Stack(Box<dyn TransportErased>);

/// Lifecycle information supplied by a replaceable TCP transport layer.
pub trait Transport: Layer<Lower = Packets<CheckedIpPacket, Packet>, Upper = ByteStream> {
    /// Changes the transport's idle probe interval.
    fn keep_alive(&mut self, interval: Option<Duration>);
    /// The current TCP state, including closing states.
    fn state(&self) -> State;
    /// The terminal failure, or `None` for a clean close.
    fn failure(&self) -> Option<super::ConnError>;
    /// The accepted peer's completed handshake, when available.
    fn handshake(&self) -> Option<&Handshake>;
}

type Lo = Packets<CheckedIpPacket, Packet>;
type Work = fictionet::RunBoxedWork;
type Report = <RunBoxed<Lo, ByteStream> as Layer>::Report;

trait TransportErased: Erased<Lo, ByteStream, Work> {
    fn keep_alive(&mut self, interval: Option<Duration>);
    fn state(&self) -> State;
    fn failure(&self) -> Option<super::ConnError>;
    fn handshake(&self) -> Option<&Handshake>;
}

impl<L> TransportErased for Kept<L>
where
    L: Transport + Audit + Send + 'static,
    L::Report: std::fmt::Debug + Send + 'static,
    L::Done: Audit + Send + 'static,
    L::Error: Into<BoxError> + Send + Sync + 'static,
    Work: Erases<L>,
{
    fn keep_alive(&mut self, interval: Option<Duration>) {
        self.layer_mut().keep_alive(interval);
    }
    fn state(&self) -> State {
        self.layer().state()
    }
    fn failure(&self) -> Option<super::ConnError> {
        self.layer().failure()
    }
    fn handshake(&self) -> Option<&Handshake> {
        self.layer().handshake()
    }
}

impl Audit for Stack {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.0.audit(held);
    }
}

impl Transport for Stack {
    fn keep_alive(&mut self, interval: Option<Duration>) {
        self.0.keep_alive(interval);
    }
    fn state(&self) -> State {
        self.0.state()
    }
    fn failure(&self) -> Option<super::ConnError> {
        self.0.failure()
    }
    fn handshake(&self) -> Option<&Handshake> {
        self.0.handshake()
    }
}

impl Layer for Stack {
    type Lower = Lo;
    type Upper = ByteStream;
    type Report = Report;
    type Timer = ();
    type Work = Work;
    type Done = ();
    type Error = BoxError;
    fn depth(&self) -> usize {
        1 + self.0.depth()
    }
    fn is_terminal(&self) -> bool {
        self.0.is_terminal()
    }
    fn on_event(
        &mut self,
        env: &mut Env<'_, Report>,
        event: PacketEvent<CheckedIpPacket>,
    ) -> Result<Admit<PacketEvent<CheckedIpPacket>>, BoxError> {
        self.0.on_event(env, event)
    }
    fn on_command(
        &mut self,
        env: &mut Env<'_, Report>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, BoxError> {
        self.0.on_command(env, command)
    }
    fn on_timer(&mut self, env: &mut Env<'_, Report>, (): ()) -> Result<(), BoxError> {
        self.0.on_timer(env)
    }
    fn on_done(&mut self, env: &mut Env<'_, Report>, (): ()) -> Result<(), BoxError> {
        self.0.on_done(env)
    }
    fn advance(&mut self, env: &mut Env<'_, Report>) -> Result<bool, BoxError> {
        self.0.advance(env)
    }
    fn take_command(&mut self, env: &mut Env<'_, Report>) -> Option<PacketCommand<Packet>> {
        self.0.take_command(env)
    }
    fn take_event(&mut self, env: &mut Env<'_, Report>) -> Option<StreamEvent> {
        self.0.take_event(env)
    }
    fn take_urgent(&mut self, env: &mut Env<'_, Report>) -> Option<StreamEvent> {
        self.0.take_urgent(env)
    }
    fn take_work(&mut self, env: &mut Env<'_, Report>) -> Option<Work> {
        self.0.take_work(env)
    }
    fn cancel(&mut self, env: &mut Env<'_, Report>) {
        self.0.cancel(env);
    }
}

/// Constructs the TCP layer for each accepted or outgoing connection.
#[derive(Clone)]
pub struct Factory(Arc<dyn Fn(Opening) -> Stack + Send + Sync>);

impl Factory {
    /// Builds each connection's transport with `make`.
    pub fn new<L>(make: impl Fn(Opening) -> L + Send + Sync + 'static) -> Self
    where
        L: Transport + Audit + Send + 'static,
        L::Report: std::fmt::Debug + Send + 'static,
        L::Done: Audit + Send + 'static,
        L::Error: Into<BoxError> + Send + Sync + 'static,
        fictionet::RunBoxedWork: Erases<L>,
    {
        Self(Arc::new(move |opening| {
            let layer = make(opening);
            assert!(
                layer.depth() < fictionet::stdlib::layer::MAX_DEPTH,
                "composition is too deep"
            );
            Stack(Box::new(Kept::new(layer)))
        }))
    }
    /// Builds the transport for this opening.
    pub fn build(&self, opening: Opening) -> Stack {
        (self.0)(opening)
    }
}

impl Default for Factory {
    fn default() -> Self {
        Self::new(|opening| opening.tcp)
    }
}

impl Build<super::Answered> for Factory {
    type Transport = Stack;
    fn build(&self, flow: Flow, tcp: TcpLayer) -> Stack {
        self.build(Opening { tcp, flow })
    }
}
