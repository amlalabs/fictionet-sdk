//! Replaces one connection's TCP layer while retaining the host and application boundaries.

use super::{Handshake, TcpLayer};
use fictionet::Packet;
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

