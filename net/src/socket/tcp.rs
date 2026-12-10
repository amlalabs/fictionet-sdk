//! A TCP socket, as smoltcp's `socket::tcp::Socket` is used: made on two
//! buffers, then `listen` or `connect`, `send`/`recv` between polls, and
//! `close` or `abort`.
//!
//! A socket in a set is a connection of the set's TCP host
//! (`fictionet_layer_tcp::Tcp`): `SocketSet::get_mut` hands out a
//! [`Member`] pointed at it, and each of its calls is one host call
//! (`Tcp::host_call`: OPEN, SEND, RECEIVE, CLOSE, ABORT, STATUS and the
//! settings, RFC 9293 sections 3.10.1 to 3.10.6) or one view
//! (`Tcp::readable`, `Tcp::send_room`, `Tcp::status`), made at the host's
//! clock. SEND and RECEIVE are made in place: the data is written into the
//! send buffer's free room and read where it lies in the receive buffer.
//! A [`Socket`] not in a set is its two buffers, its settings and the OPEN
//! asked of it; `SocketSet::add` hands the buffers to the host as a row
//! (`Tcp::seat`) and makes the OPEN and the settings there. This module only
//! translates smoltcp's calls and answers into the host's.
//!
//! What differs from smoltcp, each by an RFC rule or a decision of the
//! design:
//! - `SocketSet::get_mut` returns a [`Member`] and `SocketSet::get` a
//!   [`View`], not `&mut Socket` and `&Socket`: every method call compiles
//!   as smoltcp's, but a type written `&mut tcp::Socket` names only a socket
//!   not in a set. `SocketSet::iter` gives a TCP socket as a [`View`]
//!   (`SocketRef::Tcp`); `iter_mut` gives the sockets of the other kinds
//!   only.
//! - `recv` hands its closure the ready octets to read only (`&[u8]`, as
//!   `Tcp::readable` gives them); smoltcp's closure may change them.
//! - `close` in ESTABLISHED enters FIN-WAIT-1 at once, as smoltcp does; in
//!   SYN-RECEIVED the CLOSE waits for ESTABLISHED, and in CLOSE-WAIT the
//!   state stays until the FIN goes (RFC 9293 section 3.10.4).
//! - `send` in SYN-SENT and SYN-RECEIVED queues the data for after the
//!   handshake (section 3.10.2: "Queue the data for transmission after
//!   entering ESTABLISHED state"); smoltcp refuses it. When a listener's
//!   connection returns to LISTEN, its queued octets go with it, and
//!   `take_abandoned` gives how many. A socket not in a set has no
//!   connection, and refuses `send` and `recv`.
//! - `recv` in LISTEN, SYN-SENT and SYN-RECEIVED reads nothing (section
//!   3.10.3: "Queue for processing after entering ESTABLISHED state");
//!   smoltcp refuses it.
//! - `connect` on a socket in LISTEN makes the connection active (section
//!   3.10.1, LISTEN STATE): the LISTEN is aborted and an active OPEN made;
//!   smoltcp refuses it. `connect` to a broadcast or multicast address is
//!   refused (MUST-46). A local port of zero takes an ephemeral port (RFC
//!   6056 section 3.3.1); when a connection of the set holds the same four
//!   ends, the next ephemeral port is taken, there and then.
//! - `connect` with the ends of a connection the set holds is refused,
//!   `InvalidState` (section 3.10.1: "error: connection already exists");
//!   smoltcp sends a second SYN. A `connect` or `listen` made before
//!   `SocketSet::add` is made at `add`, or at the set's first poll; when
//!   the host refuses it there, the socket is CLOSED.
//! - Several sockets may listen on one port: a SYN goes to the lowest one
//!   (RFC 9293 section 3.10.1, "several pending passive OPENs"), so N
//!   listeners take N handshakes between two polls.
//! - `listen` on a socket already in LISTEN is refused (section 3.10.1,
//!   LISTEN STATE: "error: remote socket unspecified"; MUST-41); smoltcp
//!   accepts it for the same endpoint.
//! - `listen` and `connect` on a socket in TIME-WAIT first ABORT it (in
//!   TIME-WAIT, section 3.10.5: "Respond with "ok" and delete the TCB"),
//!   as smoltcp's reset does.
//! - `SocketSet::remove` of an open socket is ABORT: the peer gets the
//!   reset (section 3.10.5); smoltcp leaves the connection as it is.
//! - The user timeout (`set_timeout`) is RFC 9293's (section 3.9.1.1):
//!   it runs while data is outstanding, not while the peer answers
//!   zero-window probes (MUST-37), and with keep-alives on, after two
//!   keep-alives or more went unanswered (MUST-29). The connection it
//!   ends is deleted without a reset. smoltcp's runs from the last segment
//!   heard and sends a reset.
//! - Keep-alives go only with nothing outstanding and nothing heard for the
//!   interval (MUST-26), with no data (SHLD-12); the interval runs from the
//!   host's clock when it is set.
//! - A listening socket becomes the connection of the first SYN it takes,
//!   as smoltcp's does, and returns to LISTEN when that connection is
//!   reset in SYN-RECEIVED.
//! - `take_icmp_error` gives the soft ICMP errors TCP reports (RFC 1122
//!   section 4.2.3.9), with their type and code; the four octets after the
//!   checksum are not reported, and read as zero.
//! - The MSS offered comes from the device IP MTU; window scaling is
//!   offered when the receive buffer is larger than 65535 octets, and
//!   timestamps when enabled via `set_tsval_generator` (off by default,
//!   matching smoltcp).
//! - The delayed ACK (10 ms unless set) waits for its time or a second
//!   segment of text, whichever comes first.
//! - Per-connection hop limit, Diffserv/TOS and congestion control
//!   (Reno or RFC 9438 CUBIC) are wired directly into the TCP layer.

#![deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]

mod member;
mod rows;
mod view;
#[cfg(feature = "async")]
use core::task::Waker;

use fictionet_core::Address;
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::tcp::{TcpBound, TcpHopLimit, TcpSetting, TcpState};
#[cfg(feature = "alloc")]
use fictionet_layer_tcp::EARLY_RUNS;
#[cfg(feature = "alloc")]
use fictionet_layer_tcp::runs_for;
use fictionet_layer_tcp::{Conn, Run};

use crate::iface::Context;
#[cfg(feature = "async")]
use crate::socket::WakerRegistration;
use crate::storage::ManagedSlice;
use crate::time::Duration;
use crate::wire::{
    IpAddress, IpEndpoint, IpListenEndpoint, Ipv4Address, Ipv6Address, TcpTimestampGenerator,
};

pub use member::Member;
#[cfg(feature = "socket-dns")]
pub(crate) use member::Slots;
pub(crate) use rows::{Host, Row, SocketRows, host_on};
pub use view::View;

/// The connection states of RFC 9293 3.3.2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum State {
    /// No connection.
    Closed,
    /// Waiting for a connection request.
    Listen,
    /// A connection request sent.
    SynSent,
    /// A connection request received and answered.
    SynReceived,
    /// Open.
    Established,
    /// Closed by this end, the FIN not yet acknowledged.
    FinWait1,
    /// Closed by this end and acknowledged.
    FinWait2,
    /// Closed by the peer.
    CloseWait,
    /// Closed by both ends at once.
    Closing,
    /// Closed by the peer, then by this end.
    LastAck,
    /// Waiting out old segments.
    TimeWait,
}

impl core::fmt::Display for State {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let name = match self {
            Self::Closed => "CLOSED",
            Self::Listen => "LISTEN",
            Self::SynSent => "SYN-SENT",
            Self::SynReceived => "SYN-RECEIVED",
            Self::Established => "ESTABLISHED",
            Self::FinWait1 => "FIN-WAIT-1",
            Self::FinWait2 => "FIN-WAIT-2",
            Self::CloseWait => "CLOSE-WAIT",
            Self::Closing => "CLOSING",
            Self::LastAck => "LAST-ACK",
            Self::TimeWait => "TIME-WAIT",
        };
        f.write_str(name)
    }
}

/// The state a STATUS answer gives; CLOSED is no answer.
#[inline]
pub(crate) const fn state_of(state: Option<TcpState>) -> State {
    match state {
        None => State::Closed,
        Some(TcpState::Listen) => State::Listen,
        Some(TcpState::SynSent) => State::SynSent,
        Some(TcpState::SynReceived) => State::SynReceived,
        Some(TcpState::Established) => State::Established,
        Some(TcpState::FinWait1) => State::FinWait1,
        Some(TcpState::FinWait2) => State::FinWait2,
        Some(TcpState::CloseWait) => State::CloseWait,
        Some(TcpState::Closing) => State::Closing,
        Some(TcpState::LastAck) => State::LastAck,
        Some(TcpState::TimeWait) => State::TimeWait,
    }
}

/// Why `listen` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ListenError {
    /// The socket is open.
    InvalidState,
    /// The port is zero.
    Unaddressable,
}

/// Why `connect` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConnectError {
    /// The socket is open.
    InvalidState,
    /// An address or port is unspecified, the remote is a broadcast or
    /// multicast address, or no source address reaches the remote.
    Unaddressable,
}

/// Why `send` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    /// The connection does not take data now.
    InvalidState,
}

/// Why `recv` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecvError {
    /// The connection gives no data in its state.
    InvalidState,
    /// The peer closed its side and every octet was read.
    Finished,
}

macro_rules! display_as_debug {
    ($($t:ty),*) => {$(
        impl core::fmt::Display for $t {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{self:?}")
            }
        }
        impl core::error::Error for $t {}
    )*};
}

display_as_debug!(ListenError, ConnectError, SendError, RecvError);

/// A socket buffer: the caller's storage.
#[derive(Debug)]
pub struct SocketBuffer<'a> {
    storage: ManagedSlice<'a, u8>,
}

impl<'a> SocketBuffer<'a> {
    /// A buffer over `storage`.
    #[inline]
    pub fn new<S: Into<ManagedSlice<'a, u8>>>(storage: S) -> Self {
        Self {
            storage: storage.into(),
        }
    }

    /// Its size.
    #[inline]
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.storage.len()
    }
}

/// One of a socket's two run tables: the early text it holds, or the
/// ranges its peer selectively acknowledged. smoltcp's constructor takes
/// the two byte buffers only, so the socket makes the tables itself: a
/// vector with the `alloc` feature.
#[cfg(feature = "alloc")]
pub(crate) type RunTable = alloc::vec::Vec<Run>;

/// One of a socket's two run tables: the early text it holds, or the
/// ranges its peer selectively acknowledged. smoltcp's constructor takes
/// the two byte buffers only, so the socket makes the tables itself:
/// without the `alloc` feature, `RUNS_INLINE` places in the socket.
#[cfg(not(feature = "alloc"))]
pub(crate) type RunTable = [Run; RUNS_INLINE];

/// The places of a run table kept in the socket, without the `alloc`
/// feature.
#[cfg(not(feature = "alloc"))]
const RUNS_INLINE: usize = 4;

/// A scoreboard for a send buffer of `bytes` octets, as large as the
/// buffer can need.
#[cfg(feature = "alloc")]
fn run_table(bytes: usize) -> RunTable {
    alloc::vec![Run::EMPTY; runs_for(bytes)]
}

/// A scoreboard for a send buffer of `bytes` octets: the places in the
/// socket.
#[cfg(not(feature = "alloc"))]
const fn run_table(_bytes: usize) -> RunTable {
    [Run::EMPTY; RUNS_INLINE]
}

/// The table of held out-of-order runs.
#[cfg(feature = "alloc")]
fn early_table() -> RunTable {
    alloc::vec![Run::EMPTY; EARLY_RUNS]
}

#[cfg(not(feature = "alloc"))]
const fn early_table() -> RunTable {
    run_table(0)
}

/// The settings a socket keeps: given to its row as `Set` calls after each
/// OPEN, which resets a row's settings, and read back by the getters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Settings {
    pub(crate) ack_delay_ms: u64,
    pub(crate) timestamps: bool,
    pub(crate) nagle: bool,
    pub(crate) custom_other: bool,
    pub(crate) hop_limit: Option<u8>,
    pub(crate) tos: u8,
    pub(crate) algorithm: Algorithm,
    pub(crate) user_timeout_ms: u64,
    pub(crate) keep_alive_ms: u64,
}

impl Settings {
    /// A row's settings after an OPEN (the TCP layer's
    /// `Settings::DEFAULT`).
    pub(crate) const OPENED: Self = Self {
        ack_delay_ms: 0,
        timestamps: false,
        nagle: true,
        custom_other: false,
        hop_limit: None,
        tos: 0,
        algorithm: Algorithm::Reno,
        user_timeout_ms: FAR,
        keep_alive_ms: FAR,
    };

    /// A new socket's: a delayed ACK of 10 ms, as smoltcp's.
    const NEW: Self = Self {
        ack_delay_ms: 10,
        ..Self::OPENED
    };

    /// The `Set` calls (other than delayed ACK) that give a row just opened
    /// these settings, each handed to `f`.
    #[inline]
    pub(crate) fn give_other(&self, mut f: impl FnMut(TcpSetting)) {
        let o = Self::OPENED;
        if self.timestamps != o.timestamps {
            f(TcpSetting::Timestamps(self.timestamps));
        }
        if self.nagle != o.nagle {
            f(TcpSetting::Nagle(self.nagle));
        }
        if self.hop_limit != o.hop_limit {
            f(hop_limit_setting(self.hop_limit));
        }
        if self.tos != o.tos {
            f(TcpSetting::Tos(self.tos));
        }
        if self.algorithm != o.algorithm {
            f(TcpSetting::Cubic(is_cubic(self.algorithm)));
        }
        if self.user_timeout_ms != o.user_timeout_ms {
            f(TcpSetting::UserTimeoutMs(self.user_timeout_ms));
        }
        if self.keep_alive_ms != o.keep_alive_ms {
            // The interval paces every keep-alive, as smoltcp's.
            f(TcpSetting::KeepAliveIntvlMs(self.keep_alive_ms));
            f(TcpSetting::KeepAliveMs(self.keep_alive_ms));
        }
    }
}

/// Which congestion control a connection runs: RFC 5681 Reno with RFC 6582
/// `NewReno` fast recovery (the default), or RFC 9438 CUBIC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Algorithm {
    /// Reno with `NewReno` fast recovery.
    Reno,
    /// CUBIC.
    #[cfg(feature = "socket-tcp-cubic")]
    Cubic,
}

/// A time that never comes: no user timeout, no keep-alive.
const FAR: u64 = u64::MAX;

/// Whether `algorithm` is CUBIC (RFC 9438).
pub(crate) const fn is_cubic(algorithm: Algorithm) -> bool {
    #[cfg(feature = "socket-tcp-cubic")]
    {
        matches!(algorithm, Algorithm::Cubic)
    }
    #[cfg(not(feature = "socket-tcp-cubic"))]
    {
        let _ = algorithm;
        false
    }
}

/// The `Set` call for a hop limit.
pub(crate) const fn hop_limit_setting(hop_limit: Option<u8>) -> TcpSetting {
    match hop_limit {
        Some(v) => TcpSetting::HopLimit(TcpHopLimit::Set(v)),
        None => TcpSetting::HopLimit(TcpHopLimit::Default),
    }
}

/// The OPEN asked of a socket and not yet made: before `add`, or before
/// its set's host has its key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Open {
    /// None.
    None,
    /// A passive OPEN (`listen`).
    Passive { port: u16, bound: TcpBound },
    /// An active OPEN (`connect`), asked at `now`; `drawn` when the local
    /// port was drawn, so another may be drawn when it is taken.
    Active {
        local: Address,
        local_port: u16,
        remote: Address,
        remote_port: u16,
        now: u64,
        mtu: u32,
        drawn: bool,
    },
}

/// Where a socket's row is, with what the socket keeps beside it. The
/// tag is a byte of its own (`repr(u8)`) and the only niche a socket
/// has, so `socket::Socket` and the set's slot keep their kinds in it:
/// the host's look at a slot ("a seated TCP row") is one compare.
#[repr(u8)]
pub(crate) enum Seat<'a> {
    /// In the socket, not the host's: out of a set, or before its set's
    /// host has the key.
    Kept(Row<'a>, Shell),
    /// Seated in its set's host (`Tcp::seat`): the host's.
    Seated(Row<'a>, Shell),
    /// No row: the socket has no buffers, or its row is on its way into
    /// the host.
    Vacant(Shell),
}

/// What a TCP socket keeps besides its row.
pub(crate) struct Shell {
    /// The generation of the connection on the host, from its last OPEN.
    /// In a set the connection's name is its slot and this.
    pub(crate) generation: Option<u64>,
    /// The OPEN asked and not yet made.
    pub(crate) open: Open,
    /// What the last passive OPEN listened on; none after an active one.
    pub(crate) listen: Option<IpListenEndpoint>,
    pub(crate) settings: Settings,
    pub(crate) rx_capacity: usize,
    pub(crate) tx_capacity: usize,
    /// The last soft ICMP error TCP reported on the connection.
    pub(crate) icmp_error: Option<IcmpMessage>,
    /// Octets `send` queued in SYN-RECEIVED that went with a connection
    /// returned to LISTEN, summed since the last `take_abandoned`.
    pub(crate) abandoned: u64,
    /// Removed from its set while its row still owed a reset the host's
    /// ring had no room for: the slot stays until the host gives the row
    /// back (`SocketSet::remove`).
    pub(crate) leaving: bool,
    #[cfg(feature = "async")]
    pub(crate) rx_waker: WakerRegistration,
    #[cfg(feature = "async")]
    pub(crate) tx_waker: WakerRegistration,
    #[cfg(feature = "async")]
    pub(crate) last_waker_state: State,
}

impl Shell {
    /// A socket's shell with `settings` and buffers of the two sizes, and
    /// nothing asked.
    const fn new(settings: Settings, rx_capacity: usize, tx_capacity: usize) -> Self {
        Self {
            generation: None,
            open: Open::None,
            listen: None,
            settings,
            rx_capacity,
            tx_capacity,
            icmp_error: None,
            abandoned: 0,
            leaving: false,
            #[cfg(feature = "async")]
            rx_waker: WakerRegistration::new(),
            #[cfg(feature = "async")]
            tx_waker: WakerRegistration::new(),
            #[cfg(feature = "async")]
            last_waker_state: State::Closed,
        }
    }
}

/// A TCP socket not in a set: its two buffers (a CLOSED row), its settings
/// and the OPEN asked of it. In a set its slot keeps the same, and the
/// row is the host's while it is seated.
pub struct Socket<'a> {
    pub(crate) seat: Seat<'a>,
}

impl<'a> Socket<'a> {
    /// What it keeps besides its row.
    #[inline]
    pub(crate) const fn shell(&self) -> &Shell {
        match &self.seat {
            Seat::Kept(_, shell) | Seat::Seated(_, shell) | Seat::Vacant(shell) => shell,
        }
    }

    /// The same, to change.
    #[inline]
    pub(crate) const fn shell_mut(&mut self) -> &mut Shell {
        match &mut self.seat {
            Seat::Kept(_, shell) | Seat::Seated(_, shell) | Seat::Vacant(shell) => shell,
        }
    }

    /// Whether its row is seated in its set's host.
    #[inline]
    pub(crate) const fn seated(&self) -> bool {
        matches!(self.seat, Seat::Seated(..))
    }

    /// Its row, out of the socket, kept or seated (`seated`); none when it
    /// has none. The socket is left with no row.
    #[allow(
        clippy::missing_const_for_fn,
        reason = "const only when the run tables have no destructor (no `alloc`)"
    )]
    pub(crate) fn take_row(&mut self, seated: bool) -> Option<Row<'a>> {
        let there = match self.seat {
            Seat::Kept(..) => !seated,
            Seat::Seated(..) => seated,
            Seat::Vacant(_) => false,
        };
        if !there {
            return None;
        }
        let empty = Seat::Vacant(Shell::new(Settings::NEW, 0, 0));
        match core::mem::replace(&mut self.seat, empty) {
            Seat::Kept(row, shell) | Seat::Seated(row, shell) => {
                self.seat = Seat::Vacant(shell);
                Some(row)
            }
            Seat::Vacant(shell) => {
                self.seat = Seat::Vacant(shell);
                None
            }
        }
    }

    /// Puts `row` into the socket, kept or seated (`seated`). It must have
    /// none.
    #[allow(
        clippy::result_large_err,
        reason = "a row it cannot take goes back to the caller, as `Places::place` gives it back"
    )]
    #[allow(
        clippy::missing_const_for_fn,
        reason = "const only when the run tables have no destructor (no `alloc`)"
    )]
    pub(crate) fn put_row(&mut self, row: Row<'a>, seated: bool) -> Result<(), Row<'a>> {
        if !matches!(self.seat, Seat::Vacant(_)) {
            return Err(row);
        }
        let empty = Seat::Vacant(Shell::new(Settings::NEW, 0, 0));
        if let Seat::Vacant(shell) = core::mem::replace(&mut self.seat, empty) {
            self.seat = if seated {
                Seat::Seated(row, shell)
            } else {
                Seat::Kept(row, shell)
            };
        }
        Ok(())
    }
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("generation", &self.shell().generation)
            .field("open", &self.shell().open)
            .field("seated", &self.seated())
            .finish_non_exhaustive()
    }
}

/// The core address of `a`.
pub(crate) const fn address_of(a: IpAddress) -> Address {
    match a {
        IpAddress::Ipv4(v4) => Address::V4(v4.octets()),
        IpAddress::Ipv6(v6) => Address::V6(v6.octets()),
    }
}

/// The wire address of `a`.
pub(crate) const fn ip_of(a: Address) -> IpAddress {
    match a {
        Address::V4(o) => IpAddress::Ipv4(Ipv4Address::from_octets(o)),
        Address::V6(o) => IpAddress::Ipv6(Ipv6Address::from_octets(o)),
    }
}

/// Whether an interface prefix makes `remote` a directed broadcast.
#[inline]
fn is_directed_broadcast(cx: &Context, remote: Ipv4Address) -> bool {
    for cidr in cx.ip_addrs() {
        if let IpAddress::Ipv4(addr) = cidr.address()
            && cidr.prefix_len() < 31
            && remote.to_bits() == (addr.to_bits() | !crate::wire::mask4(cidr.prefix_len()))
        {
            return true;
        }
    }
    false
}

/// The passive OPEN `listen(endpoint)` asks for.
#[inline]
pub(crate) const fn passive_open(endpoint: IpListenEndpoint) -> Result<Open, ListenError> {
    if endpoint.port == 0 {
        return Err(ListenError::Unaddressable);
    }
    let bound = match endpoint.addr {
        None => TcpBound::Any,
        Some(IpAddress::Ipv4(a)) => TcpBound::V4(a.to_bits()),
        Some(IpAddress::Ipv6(a)) => TcpBound::V6(a.to_bits()),
    };
    Ok(Open::Passive {
        port: endpoint.port,
        bound,
    })
}

/// The active OPEN `connect(cx, remote, local)` asks for: a local address
/// of none takes the interface's source for the remote, a local port of
/// zero an ephemeral port.
#[inline]
pub(crate) fn active_open(
    cx: &mut Context,
    remote: IpEndpoint,
    local: IpListenEndpoint,
) -> Result<Open, ConnectError> {
    if let IpAddress::Ipv4(remote_addr) = remote.addr
        && is_directed_broadcast(cx, remote_addr)
    {
        return Err(ConnectError::Unaddressable);
    }
    let source = match local.addr {
        Some(a) if a.is_unspecified() => return Err(ConnectError::Unaddressable),
        Some(a) => a,
        None => match cx.get_source_address(&remote.addr) {
            Some(a) => a,
            None => return Err(ConnectError::Unaddressable),
        },
    };
    let network = match (source, remote.addr) {
        (IpAddress::Ipv4(s), IpAddress::Ipv4(d)) => fictionet_proto_tcp::segment::Network::V4 {
            source: s.to_bits(),
            destination: d.to_bits(),
        },
        (IpAddress::Ipv6(s), IpAddress::Ipv6(d)) => fictionet_proto_tcp::segment::Network::V6 {
            source: s.to_bits(),
            destination: d.to_bits(),
        },
        _ => return Err(ConnectError::Unaddressable),
    };
    if (remote.port == 0)
        | fictionet_layer_tcp::unspecified_remote(&network)
        | fictionet_layer_tcp::invalid_remote(&network)
    {
        return Err(ConnectError::Unaddressable);
    }
    let drawn = local.port == 0;
    let local_port = if drawn {
        cx.ephemeral_port()
    } else {
        local.port
    };
    Ok(Open::Active {
        local: address_of(source),
        local_port,
        remote: address_of(remote.addr),
        remote_port: remote.port,
        now: cx.now_ms(),
        mtu: cx.device_ip_mtu,
        drawn,
    })
}

/// The ephemeral port after `port`, round the range (RFC 6056 section
/// 3.3.1, Algorithm 1).
pub(crate) const fn next_ephemeral(port: u16) -> u16 {
    let first = fictionet_layer_tcp::EPHEMERAL_FIRST;
    if port == u16::MAX || port < first {
        first
    } else {
        port.saturating_add(1)
    }
}

/// A duration in whole milliseconds, `FAR` for none.
const fn millis_or_far(duration: Option<Duration>) -> u64 {
    match duration {
        Some(d) => d.total_millis(),
        None => FAR,
    }
}

const fn duration_from_millis(ms: u64) -> Option<Duration> {
    if ms == FAR {
        None
    } else {
        Some(Duration::from_micros(ms.saturating_mul(1000)))
    }
}

/// The longest delayed-ACK time in milliseconds, matching the TCP layer's
/// setting. RFC 9293 section 3.8.6.3 requires a delay under half a second.
const MAX_ACK_DELAY_MS: u64 = 200;

/// The delayed-ACK time in milliseconds for `duration`, at most
/// [`MAX_ACK_DELAY_MS`]; zero for none.
const fn ack_delay_ms(duration: Option<Duration>) -> u64 {
    let ms = match duration {
        Some(d) => d.total_millis(),
        None => 0,
    };
    if ms > MAX_ACK_DELAY_MS {
        MAX_ACK_DELAY_MS
    } else {
        ms
    }
}

/// The ICMP message TCP reported, with the four octets after the checksum
/// read as zero (TCP's report does not carry them).
pub(crate) const fn icmp_message(kind: u8, code: u8) -> IcmpMessage {
    IcmpMessage {
        kind,
        code,
        rest: [0; 4],
    }
}

impl<'a> Socket<'a> {
    /// A closed socket that receives into `rx_buffer` and sends from
    /// `tx_buffer`. Its run tables hold early text, selective
    /// acknowledgments and, with allocation, sent packet boundaries for
    /// path MTU retries.
    #[must_use]
    pub fn new<T: Into<SocketBuffer<'a>>>(rx_buffer: T, tx_buffer: T) -> Self {
        Self::with_early(rx_buffer, tx_buffer, early_table())
    }

    /// A closed socket as [`Socket::new`] makes it, holding its early text
    /// in `early`: at most as many runs as `early` has places. `new` gives
    /// it the default table.
    #[inline]
    pub(crate) fn with_early<T: Into<SocketBuffer<'a>>>(
        rx_buffer: T,
        tx_buffer: T,
        early: RunTable,
    ) -> Self {
        let rx = rx_buffer.into();
        let tx = tx_buffer.into();
        let rx_capacity = rx.capacity();
        let tx_capacity = tx.capacity();
        let sacked = run_table(tx_capacity);
        #[cfg(feature = "alloc")]
        let row = Conn::closed_with_flight(
            rx.storage,
            tx.storage,
            early,
            sacked,
            alloc::vec![Run::EMPTY; fictionet_layer_tcp::flight_runs_for(tx_capacity)],
        );
        #[cfg(not(feature = "alloc"))]
        let row = Conn::closed(rx.storage, tx.storage, early, sacked);
        Self {
            seat: Seat::Kept(row, Shell::new(Settings::NEW, rx_capacity, tx_capacity)),
        }
    }

    /// The same socket with no buffers: what `SocketSet::remove` gives back
    /// when the host keeps the row until its reset goes.
    pub(crate) const fn without_buffers(&self) -> Self {
        let settings = match &self.seat {
            Seat::Kept(_, shell) | Seat::Seated(_, shell) | Seat::Vacant(shell) => shell.settings,
        };
        Self {
            seat: Seat::Vacant(Shell::new(settings, 0, 0)),
        }
    }

    /// The state the socket's OPEN asks for: LISTEN or SYN-SENT until it is
    /// made, CLOSED with none.
    pub(crate) const fn asked_state(&self) -> State {
        match self.shell().open {
            Open::None => State::Closed,
            Open::Passive { .. } => State::Listen,
            Open::Active { .. } => State::SynSent,
        }
    }

    /// Sets the TCP timestamp generator (RFC 7323).
    ///
    /// Matching smoltcp, RFC 7323 timestamps are disabled by default. Passing
    /// `Some(_)` enables offering and negotiating timestamps (with PAWS and
    /// timestamp RTT estimation); passing `None` disables them.
    pub fn set_tsval_generator(&mut self, generator: Option<TcpTimestampGenerator>) {
        let s = &mut self.shell_mut().settings;
        s.timestamps = generator.is_some();
        s.custom_other = true;
    }

    /// Whether TCP timestamps are enabled on this socket (off by default).
    #[must_use]
    pub const fn timestamp_enabled(&self) -> bool {
        self.shell().settings.timestamps
    }

    /// Registers a waker for receive operations.
    #[cfg(feature = "async")]
    pub fn register_recv_waker(&mut self, waker: &Waker) {
        self.shell_mut().last_waker_state = self.state();
        self.shell_mut().rx_waker.register(waker);
    }

    /// Registers a waker for send operations.
    #[cfg(feature = "async")]
    pub fn register_send_waker(&mut self, waker: &Waker) {
        self.shell_mut().last_waker_state = self.state();
        self.shell_mut().tx_waker.register(waker);
    }

    /// The state: LISTEN or SYN-SENT once `listen` or `connect` was asked,
    /// else CLOSED. The connection is made when the socket is added to a
    /// set.
    #[must_use]
    pub const fn state(&self) -> State {
        self.asked_state()
    }

    /// Takes the last soft ICMP error about the connection (RFC 1122
    /// section 4.2.3.9). smoltcp has no such call.
    pub const fn take_icmp_error(&mut self) -> Option<IcmpMessage> {
        self.shell_mut().icmp_error.take()
    }

    /// Takes the count of octets `send` queued in SYN-RECEIVED that went
    /// with a connection returned to LISTEN (RFC 9293 section 3.10.7.4),
    /// summed since the last call; zero when none. The layer reports them
    /// (`Report::Abandoned`); smoltcp has no such call, since it takes no
    /// data before ESTABLISHED.
    #[inline]
    pub const fn take_abandoned(&mut self) -> u64 {
        let shell = self.shell_mut();
        let octets = shell.abandoned;
        shell.abandoned = 0;
        octets
    }

    /// Whether the socket is open: `listen` or `connect` was asked.
    #[must_use]
    pub const fn is_open(&self) -> bool {
        !matches!(self.shell().open, Open::None)
    }

    /// Whether the socket listens.
    #[must_use]
    pub const fn is_listening(&self) -> bool {
        matches!(self.shell().open, Open::Passive { .. })
    }

    /// Whether the socket has a connection: `connect` was asked.
    #[must_use]
    pub const fn is_active(&self) -> bool {
        matches!(self.shell().open, Open::Active { .. })
    }

    /// Whether data may be sent: never, before the socket is in a set.
    #[must_use]
    pub const fn may_send(&self) -> bool {
        false
    }

    /// Whether data may arrive: never, before the socket is in a set.
    #[must_use]
    pub const fn may_recv(&self) -> bool {
        false
    }

    /// Whether data can be sent now: never, before the socket is in a set.
    #[must_use]
    pub const fn can_send(&self) -> bool {
        false
    }

    /// Whether data waits to be read: never, before the socket is in a set.
    #[must_use]
    pub const fn can_recv(&self) -> bool {
        false
    }

    /// The receive buffer's size.
    #[must_use]
    pub const fn recv_capacity(&self) -> usize {
        self.shell().rx_capacity
    }

    /// The send buffer's size.
    #[must_use]
    pub const fn send_capacity(&self) -> usize {
        self.shell().tx_capacity
    }

    /// The octets waiting to be read: none before the socket is in a set.
    #[must_use]
    pub const fn recv_queue(&self) -> usize {
        0
    }

    /// The octets in the send buffer: none before the socket is in a set.
    #[must_use]
    pub const fn send_queue(&self) -> usize {
        0
    }

    /// The local endpoint `connect` asked for.
    #[must_use]
    pub const fn local_endpoint(&self) -> Option<IpEndpoint> {
        match self.shell().open {
            Open::Active {
                local, local_port, ..
            } => Some(IpEndpoint {
                addr: ip_of(local),
                port: local_port,
            }),
            _ => None,
        }
    }

    /// The remote endpoint `connect` asked for.
    #[must_use]
    pub const fn remote_endpoint(&self) -> Option<IpEndpoint> {
        match self.shell().open {
            Open::Active {
                remote,
                remote_port,
                ..
            } => Some(IpEndpoint {
                addr: ip_of(remote),
                port: remote_port,
            }),
            _ => None,
        }
    }

    /// What the socket listens on; the unspecified endpoint when it does
    /// not.
    #[must_use]
    pub const fn listen_endpoint(&self) -> IpListenEndpoint {
        match (self.shell().open, self.shell().listen) {
            (Open::Passive { .. }, Some(endpoint)) => endpoint,
            _ => IpListenEndpoint {
                addr: None,
                port: 0,
            },
        }
    }

    /// What the socket listened on, if its last OPEN was passive.
    pub(crate) const fn listened(&self) -> IpListenEndpoint {
        match self.shell().listen {
            Some(endpoint) => endpoint,
            None => IpListenEndpoint {
                addr: None,
                port: 0,
            },
        }
    }

    /// Sets the user timeout (RFC 9293 section 3.9.1.1).
    pub const fn set_timeout(&mut self, duration: Option<Duration>) {
        let s = &mut self.shell_mut().settings;
        s.user_timeout_ms = millis_or_far(duration);
        s.custom_other = true;
    }

    /// The user timeout, in whole milliseconds.
    #[must_use]
    pub const fn timeout(&self) -> Option<Duration> {
        duration_from_millis(self.shell().settings.user_timeout_ms)
    }

    /// Sets the keep-alive interval, `None` for off (RFC 9293 section
    /// 3.8.4): the idle time before the first keep-alive and the time
    /// between unanswered ones, as smoltcp's.
    pub const fn set_keep_alive(&mut self, interval: Option<Duration>) {
        let s = &mut self.shell_mut().settings;
        s.keep_alive_ms = millis_or_far(interval);
        s.custom_other = true;
    }

    /// The keep-alive interval, in whole milliseconds.
    #[must_use]
    pub const fn keep_alive(&self) -> Option<Duration> {
        duration_from_millis(self.shell().settings.keep_alive_ms)
    }

    /// Sets the delayed-ACK time.
    pub const fn set_ack_delay(&mut self, duration: Option<Duration>) {
        self.shell_mut().settings.ack_delay_ms = ack_delay_ms(duration);
    }

    /// The delayed-ACK time, or `None` for immediate ACKs.
    #[must_use]
    pub const fn ack_delay(&self) -> Option<Duration> {
        match self.shell().settings.ack_delay_ms {
            0 => None,
            ms => duration_from_millis(ms),
        }
    }

    /// Turns Nagle's algorithm on or off.
    pub const fn set_nagle_enabled(&mut self, enabled: bool) {
        let s = &mut self.shell_mut().settings;
        s.nagle = enabled;
        s.custom_other = true;
    }

    /// Whether Nagle's algorithm is on.
    #[must_use]
    pub const fn nagle_enabled(&self) -> bool {
        self.shell().settings.nagle
    }

    /// The hop limit set, `None` for the interface's.
    #[must_use]
    pub const fn hop_limit(&self) -> Option<u8> {
        self.shell().settings.hop_limit
    }

    /// Sets the per-connection hop limit / TTL (RFC 9293 MUST-49).
    ///
    /// # Panics
    ///
    /// For a hop limit of zero (RFC 1122 section 3.2.1.7: a host MUST NOT
    /// send a datagram with a Time-to-Live of zero).
    #[allow(clippy::panic)]
    pub fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        if let Some(0) = hop_limit {
            panic!("the time-to-live value of a packet must not be zero");
        }
        let s = &mut self.shell_mut().settings;
        s.hop_limit = hop_limit;
        s.custom_other = true;
    }

    /// Sets the per-connection Diffserv / TOS field (RFC 9293 MUST-48).
    pub const fn set_tos(&mut self, tos: u8) {
        let s = &mut self.shell_mut().settings;
        s.tos = tos;
        s.custom_other = true;
    }

    /// The per-connection Diffserv / TOS field.
    #[must_use]
    pub const fn tos(&self) -> u8 {
        self.shell().settings.tos
    }

    /// Selects the congestion control algorithm (Reno or RFC 9438 CUBIC).
    pub const fn set_congestion_control(&mut self, algorithm: Algorithm) {
        let s = &mut self.shell_mut().settings;
        s.algorithm = algorithm;
        s.custom_other = true;
    }

    /// The selected congestion control algorithm.
    #[must_use]
    pub const fn congestion_control(&self) -> Algorithm {
        self.shell().settings.algorithm
    }

    /// Asks to listen on `local_endpoint` (a passive OPEN), made when the
    /// socket is added to a set.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when open.
    pub fn listen<T: Into<IpListenEndpoint>>(
        &mut self,
        local_endpoint: T,
    ) -> Result<(), ListenError> {
        let endpoint = local_endpoint.into();
        let open = passive_open(endpoint)?;
        if self.is_open() {
            return Err(ListenError::InvalidState);
        }
        self.shell_mut().open = open;
        self.shell_mut().listen = Some(endpoint);
        Ok(())
    }

    /// Asks to connect to `remote_endpoint` from `local_endpoint` (an
    /// active OPEN), made when the socket is added to a set. A local port
    /// of zero takes an ephemeral port; a local address of none, the
    /// interface's source for the remote.
    ///
    /// # Errors
    ///
    /// `InvalidState` when `connect` was asked already; `Unaddressable` for
    /// an unspecified remote address or port, a broadcast or multicast
    /// remote, an unspecified local address, or a remote no local address
    /// reaches.
    pub fn connect<T, U>(
        &mut self,
        cx: &mut Context,
        remote_endpoint: T,
        local_endpoint: U,
    ) -> Result<(), ConnectError>
    where
        T: Into<IpEndpoint>,
        U: Into<IpListenEndpoint>,
    {
        if self.is_active() {
            return Err(ConnectError::InvalidState);
        }
        self.shell_mut().open = active_open(cx, remote_endpoint.into(), local_endpoint.into())?;
        self.shell_mut().listen = None;
        Ok(())
    }

    /// Forgets the OPEN asked (CLOSE).
    pub const fn close(&mut self) {
        self.shell_mut().open = Open::None;
    }

    /// Forgets the OPEN asked (ABORT).
    pub const fn abort(&mut self) {
        self.shell_mut().open = Open::None;
    }

    /// SEND: refused, before the socket is in a set.
    ///
    /// # Errors
    ///
    /// Always `InvalidState`.
    pub const fn send_slice(&mut self, _data: &[u8]) -> Result<usize, SendError> {
        Err(SendError::InvalidState)
    }

    /// SEND in place: refused, before the socket is in a set; `f` is not
    /// called.
    ///
    /// # Errors
    ///
    /// Always `InvalidState`.
    pub fn send<F, R>(&mut self, _f: F) -> Result<R, SendError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        Err(SendError::InvalidState)
    }

    /// RECEIVE in place: refused, before the socket is in a set; `f` is not
    /// called.
    ///
    /// # Errors
    ///
    /// Always `InvalidState`.
    pub fn recv<F, R>(&mut self, _f: F) -> Result<R, RecvError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        Err(RecvError::InvalidState)
    }

    /// RECEIVE: refused, before the socket is in a set.
    ///
    /// # Errors
    ///
    /// Always `InvalidState`.
    pub const fn recv_slice(&mut self, _data: &mut [u8]) -> Result<usize, RecvError> {
        Err(RecvError::InvalidState)
    }

    /// Refused, before the socket is in a set.
    ///
    /// # Errors
    ///
    /// Always `InvalidState`.
    pub const fn peek(&mut self, _size: usize) -> Result<&[u8], RecvError> {
        Err(RecvError::InvalidState)
    }

    /// Refused, before the socket is in a set.
    ///
    /// # Errors
    ///
    /// Always `InvalidState`.
    pub const fn peek_slice(&mut self, _data: &mut [u8]) -> Result<usize, RecvError> {
        Err(RecvError::InvalidState)
    }
}
