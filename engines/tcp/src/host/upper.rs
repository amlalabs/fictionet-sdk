//! What crosses `Tcp`'s upper side: the many-streams interface
//! (`fictionet_interface_streams`, Lean `ByteStream.Many`) with TCP's own
//! facts, and the calls of IP's that stay a separate input.
//!
//! Down, a many-streams command: OPEN, active (`Open`) or passive
//! (`Listen`), with OPEN's parameters ([`Endpoint`]); a call on a slot,
//! RFC 9293 3.9.1's SEND (with [`SendParams`]), RECEIVE, CLOSE and ABORT;
//! and STATUS. Up, a many-streams event: the slot an OPEN made (`Named`,
//! the pool's handle) or its buffers back (`Refused`), `Opened` with the
//! socket pair, what a slot tells ([`Fact`], rfc/tcp's `CallError`,
//! octets ready to read), room to write, STATUS's answer ([`Status`]), and
//! `Closed` with the slot's buffers.
//!
//! The settings RFC 9293 lets the application choose for one connection
//! ([`Changes`]) come with OPEN and with the settings call (`Set`).

use fictionet_core::Address;
use fictionet_interface_datagrams as datagrams;
use fictionet_interface_streams as streams;

use super::Memory;
use super::rows::Listening;
use crate::{CallError, Changes, Endpoint, Mptcp, Report, SendParams, SocketPair, State, Status};

impl Endpoint {
    /// What a passive OPEN on this endpoint listens on.
    #[must_use]
    pub const fn listening(&self) -> Listening {
        Listening {
            address: self.address,
            port: self.port,
            remote: self.remote,
        }
    }
}

/// What a slot tells besides octets ready, room and refused calls: one of
/// `rfc/tcp`'s reports (RFC 9293 sections 3.6, 3.8.3, 3.8.5, 3.9.1.8 and
/// 3.10.7.4), or the MPTCP options a segment carried.
#[derive(Clone, Copy, Debug)]
pub enum Fact {
    /// A report.
    Report(Report),
    /// The MPTCP options of a segment the connection took (RFC 8684
    /// section 3), told before what the segment's octets make ready.
    Mptcp(Mptcp),
}

/// An OPEN from above, active or passive, the many-streams interface's
/// `Opening`, on the opener's buffers.
pub type Opening<M> = streams::Opening<Endpoint, <M as crate::Memory>::Buffer>;

/// A command from above, the many-streams interface's, slots named by the
/// pool's handle.
pub type Command<M> = streams::Command<<M as Memory>::Handle, SendParams, Changes>;

/// A call on one slot.
pub type Call = streams::Call<SendParams>;

/// An event for above, the many-streams interface's.
pub type Event<M> = streams::Event<
    <M as Memory>::Handle,
    SocketPair,
    <M as crate::Memory>::Buffer,
    Status,
    Fact,
    CallError,
>;

/// What a slot tells.
pub type Notice = streams::Notice<Fact, CallError>;

/// IP's calls that pass through TCP (RFC 1122 section 3.4):
/// `GET_SRCADDR`, `GET_MAXSIZES` and `ADVISE_DELIVPROB`, the datagrams
/// interface's `Query`, a separate input from the many-streams commands.
pub type Query = datagrams::Query<Address>;

/// The answer to a query, the datagrams interface's `Reply`.
pub type Reply = datagrams::Reply<Address>;

/// Whether a connection in `state` has finished its handshake: one of the
/// synchronized states of RFC 9293 section 3.5.2, "ESTABLISHED, FIN-WAIT-1,
/// FIN-WAIT-2, CLOSE-WAIT, CLOSING, LAST-ACK, TIME-WAIT".
#[must_use]
pub const fn opened(state: State) -> bool {
    match state {
        State::Established
        | State::FinWaitOne
        | State::FinWaitTwo
        | State::CloseWait
        | State::Closing
        | State::LastAck
        | State::TimeWait => true,
        State::Closed | State::Listen | State::SynSent | State::SynReceived => false,
    }
}
