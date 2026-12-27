#![no_std]
#![allow(
    clippy::expl_impl_clone_on_copy,
    reason = "A derived clone of a type with an Option field calls Option's clone, which Aeneas leaves as an axiom."
)]

//! Datagrams with ports: what crosses between UDP and its users.
//!
//! Each type is one of `rfc/udp`'s own records (`rfc/udp/UdpHostSpec.lean`
//! and `rfc/udp/UdpProtoSpec.lean`), field for field, constructor for
//! constructor: the requests a user makes (`BindRequest`, `SendRequest`, a
//! query, close, receive), what UDP answers (`BindOutcome`, `SendOutcome`, a
//! reply, what it holds for a port), and the step's whole event and result
//! (`Event`, `StepResult`). RFC 768 "User Interface": "A user interface should
//! allow the creation of new receive ports, receive operations on the receive
//! ports that return the data octets and an indication of source port and
//! source address, and an operation that allows a datagram to be sent,
//! specifying the data, source and destination ports and addresses to be
//! sent." RFC 1122 4.1.4: "The application interface to UDP MUST provide the
//! full services of the IP/transport interface described in Section 3.4", so
//! the IP/transport records of `fictionet-interface-datagrams` are used here
//! too. What crosses is [`ToUdp`] and [`FromUdp`]: these records, with each
//! receive port named by the handle UDP gives when it makes it.
//!
//! An address is core's [`Address`]; octets are a buffer `B`; a port is a
//! `u16`. `M` is the ICMP message type, `T` the zero-checksum tunnel ports
//! (`Udp.TunnelPorts`), `L` a list of addresses, `R` a list of IPv6
//! Routing header addresses, and `V` the IP calls of a host view
//! (`Udp.IpCalls`). Types only; the rules are `rfc/udp`'s.

pub use fictionet_core::Address;
use fictionet_interface_datagrams::{
    Datagram, HostView, IpSend, Query, Reply, SendResult, TransportError,
};

/// A receive port, `Udp.ReceivePort`: a port within one local address or
/// every local address (`address` none), taking datagrams only from `remote`
/// when it names one (RFC 768 Fields; RFC 8085 5.1).
#[derive(Copy, Debug)]
pub struct ReceivePort {
    /// `address`: the local address, or none for every local address.
    pub address: Option<Address>,
    /// `port`: the port.
    pub port: u16,
    /// `remote`: the only remote address and port it takes from, if any.
    pub remote: Option<(Address, u16)>,
}

/// The receive settings an application can choose, `Udp.ReceiveSettings`.
#[derive(Clone, Copy, Debug)]
pub struct ReceiveSettings<T> {
    /// `refuseNoChecksum`: "An application MAY optionally be able to control
    /// whether UDP datagrams without checksums should be discarded or passed
    /// to the application" (RFC 1122 4.1.3.4).
    pub refuse_no_checksum: bool,
    /// `tunnelPorts`: the ports enabled to receive a zero IPv6 checksum (RFC
    /// 6936 4, item 6).
    pub tunnel_ports: T,
}

/// The source and destination of one IP header, `Udp.IpAddrs`: both IPv4 or
/// both IPv6 (RFC 768; RFC 8200 8.1).
#[derive(Clone, Copy, Debug)]
pub struct IpAddrs {
    /// `src`: the source.
    pub src: Address,
    /// `dst`: the destination.
    pub dst: Address,
}

/// What UDP delivers for an accepted datagram, `Udp.Delivered`.
#[derive(Copy, Debug)]
pub struct Delivered<B> {
    /// `srcPort`: the port to reply to, or none when the Source Port field is
    /// zero (RFC 768).
    pub src_port: Option<u16>,
    /// `dstPort`: the Destination Port.
    pub dst_port: u16,
    /// `data`: the data octets.
    pub data: B,
    /// `addrs`: the source and destination of the IP header.
    pub addrs: IpAddrs,
    /// `checksummed`: false when the datagram carried a zero Checksum field
    /// and so was not checked (RFC 768).
    pub checksummed: bool,
    /// `specificDestination`: IP's specific destination, none when the
    /// arrival interface has no address (RFC 1122 3.2.1.3, 4.1.3.5).
    pub specific_destination: Option<Address>,
}

/// A datagram UDP holds for a receive port until it is received,
/// `Udp.Held`.
#[derive(Copy, Debug)]
pub struct Held<B> {
    /// `port`: the receive port.
    pub port: ReceivePort,
    /// `datagram`: what UDP delivers.
    pub datagram: Delivered<B>,
    /// `options`: the IP options received with it (RFC 1122 4.1.3.2).
    pub options: B,
    /// `tos`: the received TOS, when UDP passes it up (RFC 1122 4.1.4).
    pub tos: Option<u8>,
}

/// Why UDP rejects a datagram, `Udp.RecvError`. Local reasons, not wire
/// codes (RFC 768).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecvError {
    /// `truncatedHeader`: fewer than eight octets.
    TruncatedHeader,
    /// `lengthBelowMinimum`: Length below eight.
    LengthBelowMinimum,
    /// `lengthExceedsPayload`: Length larger than the octets IP delivered.
    LengthExceedsPayload,
    /// `checksumMismatch`: a nonzero, wrong checksum (RFC 1122 4.1.3.4).
    ChecksumMismatch,
    /// `zeroChecksumIPv6`: a zero checksum on an IPv6 port not enabled for it
    /// (RFC 8200 8.1; RFC 6936).
    ZeroChecksumIpv6,
    /// `zeroChecksumAddresses`: a zero checksum on an enabled IPv6 tunnel
    /// port, from or to addresses the tunnel refuses (RFC 8085 3.4.1).
    ZeroChecksumAddresses,
    /// `noChecksumRefused`: no checksum, where the application asked to
    /// refuse such datagrams (RFC 1122 4.1.3.4).
    NoChecksumRefused,
    /// `invalidSource`: an invalid IP source address (RFC 1122 4.1.3.6).
    InvalidSource,
}

/// The outcome UDP gives an arriving datagram, `Udp.ArrivalResult`.
#[derive(Copy, Debug)]
pub enum ArrivalResult<B> {
    /// `deliver`: held for `port`, with the options and the TOS.
    Deliver {
        /// `port`: the receive port that takes it.
        port: ReceivePort,
        /// `d`: what UDP delivers.
        d: Delivered<B>,
        /// `options`: the received IP options.
        options: B,
        /// `tos`: the received TOS, when passed up.
        tos: Option<u8>,
    },
    /// `lost`: a receive port takes it and has no room for it.
    Lost {
        /// `port`: the receive port.
        port: ReceivePort,
        /// `d`: what UDP would have delivered.
        d: Delivered<B>,
    },
    /// `reject`: discarded for `e`.
    Reject {
        /// `e`: why.
        e: RecvError,
        /// `logged`: the discard is logged.
        logged: bool,
        /// `zeroLogged`: logged apart, as a zero-checksum discard (RFC 6936
        /// 4, item 9).
        zero_logged: bool,
    },
    /// `unclaimed`: no receive port takes it; `portUnreachable` says UDP
    /// asks IP for an ICMP Port Unreachable (RFC 1122 4.1.3.1).
    Unclaimed {
        /// `portUnreachable`: Port Unreachable is asked for.
        port_unreachable: bool,
    },
}

/// The outcome UDP gives an ICMP error, `Udp.IcmpResult`.
#[derive(Copy, Debug)]
pub enum IcmpResult<B, M> {
    /// `passedUp`: passed to the application of `port` (RFC 1122 4.1.3.3).
    PassedUp {
        /// `port`: the receive port it is for.
        port: ReceivePort,
        /// `e`: the error.
        e: TransportError<B, M>,
    },
    /// `discarded`: discarded, logged or not.
    Discarded {
        /// `logged`: the discard is logged.
        logged: bool,
    },
}

/// An application's request to send a datagram, `Udp.SendRequest`.
///
/// RFC 768 "an operation that allows a datagram to be sent, specifying the
/// data, source and destination ports and addresses to be sent", with what RFC
/// 1122 4.1.4 adds (TTL, TOS, IP options).
#[derive(Copy, Debug)]
pub struct SendRequest<B> {
    /// `srcPort`: the source port, or zero.
    pub src_port: u16,
    /// `source`: the source address, or none for IP's choice.
    pub source: Option<Address>,
    /// `destination`: the destination address.
    pub destination: Address,
    /// `dstPort`: the destination port.
    pub dst_port: u16,
    /// `data`: the data octets.
    pub data: B,
    /// `options`: IP options to send.
    pub options: B,
    /// `ttl`: the TTL or hop limit, or none for IP's default.
    pub ttl: Option<u8>,
    /// `tos`: the TOS, or none for the default.
    pub tos: Option<u8>,
    /// `dontFragment`: set the IP Don't Fragment flag (RFC 1122 3.4, 4.1.4).
    pub dont_fragment: bool,
    /// `checksumOff`: send no checksum, where that is allowed (RFC 768; RFC
    /// 6936).
    pub checksum_off: bool,
}

/// The facts a send depends on that are not in the request,
/// `Udp.SendFacts`.
#[derive(Copy, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "Field for field with Udp.SendFacts: independent facts."
)]
pub struct SendFacts<L, R, T> {
    /// `hostAddresses`: the host's own IP addresses (RFC 1122 4.1.3.6).
    pub host_addresses: L,
    /// `initialization`: the send is part of an initialization procedure by
    /// which the host learns its own address (RFC 1122 3.2.1.3 (a), (b)).
    pub initialization: bool,
    /// `thisNetworkSource`: the named source has the form { 0, Host-number }.
    pub this_network_source: bool,
    /// `ownsSourcePort`: the source port is the sending process's, or zero.
    pub owns_source_port: bool,
    /// `chosenSource`: IP's `GET_SRCADDR` for the destination and TOS.
    pub chosen_source: Option<Address>,
    /// `route`: the IPv6 Routing header addresses IP puts on the send.
    pub route: R,
    /// `tunnelPorts`: the ports enabled to send a zero checksum (RFC 6936).
    pub tunnel_ports: T,
    /// `receiverTunnelPorts`: the receiver's enabled ports (RFC 6936 5).
    pub receiver_tunnel_ports: T,
    /// `requireChecksum`: this datagram must carry a checksum (RFC 6936 4,
    /// item 4).
    pub require_checksum: bool,
    /// `mmsS`: `MMS_S` for the path (RFC 1122 3.3.3).
    pub mms_s: usize,
    /// `localFragmentation`: IP fragments locally.
    pub local_fragmentation: bool,
}

/// Why UDP refuses a send, `Udp.SendRefusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendRefusal {
    /// `doesNotFit`: larger than the path allows.
    DoesNotFit,
    /// `sourceNotLocal`: the named source is not the host's.
    SourceNotLocal,
    /// `noSourceAddress`: IP has no source address for the destination.
    NoSourceAddress,
    /// `familyMismatch`: source and destination of different families.
    FamilyMismatch,
    /// `portNotSenders`: the source port is not the sender's.
    PortNotSenders,
    /// `bufferFull`: the host's outbound send queue has no room for the
    /// datagram (RFC 8085 section 5).
    BufferFull,
    /// `optionsUnsupported`: the request names outbound IP options that
    /// exceed what this IP interface carries.
    OptionsUnsupported,
}

/// The outcome of a send, `Udp.SendOutcome`.
#[derive(Copy, Debug)]
pub enum SendOutcome<B> {
    /// `sent`: the SEND UDP gives IP, and the source reported to the
    /// application when IP chose it.
    Sent {
        /// `o`: the SEND.
        o: IpSend<B>,
        /// `reportedSource`: the source IP chose, when the request named none.
        reported_source: Option<Address>,
    },
    /// `refused`: refused, for this reason.
    Refused(SendRefusal),
}

/// An application's request to create a receive port, `Udp.BindRequest`
/// (RFC 768 User Interface: "the creation of new receive ports").
#[derive(Copy, Debug)]
pub struct BindRequest {
    /// `address`: the local address, or none for every local address.
    pub address: Option<Address>,
    /// `port`: the port, or 0 for none: RFC 6056 3.5's `port = *`, for
    /// which UDP selects an ephemeral port.
    pub port: u16,
    /// `remote`: a remote address and port to take datagrams only from.
    pub remote: Option<(Address, u16)>,
}

/// Why UDP refuses to create a receive port, `Udp.BindRefusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindRefusal {
    /// `portRange`: the port does not fit the 16-bit field (RFC 768).
    PortRange,
    /// `portZero`: "A UDP receiver SHOULD NOT bind to port zero" (RFC 8085
    /// 5.1).
    PortZero,
    /// `notLocal`: the named address is not one of the host's.
    NotLocal,
    /// `familyMismatch`: the named local and remote addresses have different
    /// IP versions.
    FamilyMismatch,
    /// `inUse`: a receive port already takes what this one would.
    InUse,
    /// `noEphemeralPort`: the request names no port, and the selection of
    /// an ephemeral port ends in ERROR (RFC 6056 2.2, 3.3).
    NoEphemeralPort,
    /// `tableFull`: every configured receive-port slot is already bound.
    TableFull,
}

/// The outcome of a bind, `Udp.BindOutcome`.
#[derive(Clone, Copy, Debug)]
pub enum BindOutcome {
    /// `bound`: the receive port made.
    Bound(ReceivePort),
    /// `refused`: refused, for this reason.
    Refused(BindRefusal),
}

/// One event of UDP's step, `Udp.Event`: what IP and the applications hand
/// it.
#[derive(Copy, Debug)]
pub enum Event<B, M, L, R, T, V> {
    /// `arrival`: a datagram IP hands up, with the receive settings.
    Arrival {
        /// `s`: the receive settings.
        s: ReceiveSettings<T>,
        /// `a`: the datagram (`StackBoundary.Received`), in the packet it
        /// came in.
        a: Datagram<B>,
    },
    /// `icmp`: an ICMP error IP hands up.
    Icmp {
        /// `hostAddresses`: the host's own addresses.
        host_addresses: L,
        /// `e`: the error.
        e: TransportError<B, M>,
    },
    /// `send`: an application's send.
    Send {
        /// `f`: the facts it depends on.
        f: SendFacts<L, R, T>,
        /// `req`: the request.
        req: SendRequest<B>,
    },
    /// `query`: an application's `GET_SRCADDR`, `GET_MAXSIZES` or
    /// `ADVISE_DELIVPROB`.
    Query {
        /// `host`: the host's addresses and IP calls.
        host: HostView<L, V>,
        /// `q`: the query.
        q: Query<Address>,
    },
    /// `bind`: an application's request for a receive port.
    Bind {
        /// `hostAddresses`: the host's own addresses.
        host_addresses: L,
        /// `req`: the request.
        req: BindRequest,
    },
    /// `close`: an application closes a receive port.
    Close(ReceivePort),
    /// `receive`: an application receives on a receive port.
    Receive(ReceivePort),
}

/// What UDP gives back for an event, `Udp.Result` (named `StepResult` here:
/// Aeneas refuses a type named `Result`).
#[derive(Copy, Debug)]
pub enum StepResult<B, M> {
    /// `arrival`: the outcome of an arrival.
    Arrival(ArrivalResult<B>),
    /// `icmp`: the outcome of an ICMP error.
    Icmp(IcmpResult<B, M>),
    /// `send`: the outcome of a send.
    Send(SendOutcome<B>),
    /// `reply`: the answer to a query.
    Reply(Reply<Address>),
    /// `bind`: the outcome of a bind.
    Bind(BindOutcome),
    /// `closed`: the receive port is closed.
    Closed,
    /// `received`: the datagram held for the port, if any (RFC 768 "receive
    /// operations on the receive ports that return the data octets and an
    /// indication of source port and source address").
    Received(Option<Held<B>>),
}

/// A request to UDP from the layer above (`Udp.Host.Call`).
///
/// A receive port is named by the handle UDP gave when it made it (`H`: an
/// index into UDP's pool of receive ports and that slot's generation).
/// `rfc/udp` names a receive port
/// by its record (`Udp.ReceivePort`); a handle names the same port in one
/// step, so finding it never walks the ports.
#[derive(Copy, Debug)]
pub enum ToUdp<H, B> {
    /// `Udp.Event.bind`: create a receive port. Port 0 asks for an
    /// ephemeral port (RFC 6056).
    Bind(BindRequest),
    /// `Udp.Event.close`: close the receive port with this handle,
    /// discarding what it holds.
    Close(H),
    /// `Udp.Event.send`: send a datagram.
    Send(SendRequest<B>),
    /// `Udp.Event.query`: `GET_SRCADDR`, `GET_MAXSIZES` or
    /// `ADVISE_DELIVPROB` (RFC 1122 4.1.4).
    Query(Query<Address>),
    /// `Udp.Event.receive`: a receive operation on the receive port with
    /// this handle. RFC 768 User Interface: "receive operations on the
    /// receive ports that return the data octets and an indication of source
    /// port and source address"; RFC 1122 4.1.4 gives the application the
    /// IP/transport interface's RECV (RFC 1122 3.4: "`RECV(BufPTR, prot =>
    /// result, src, dst, SpecDest, TOS, len, opt)`"). A datagram goes up
    /// only in answer to one.
    Receive(H),
    /// `Udp.Event.permitBootstrap`: give the receive port with this handle
    /// the permission to send from the unspecified IPv4 address while the
    /// host acquires its address, a socket option (RFC 1122 3.2.1.3 (a):
    /// "MUST NOT be sent, except as a source address as part of an
    /// initialization procedure by which the host learns its own IP
    /// address"; RFC 2131 4.1).
    PermitBootstrap(H),
    /// `Udp.Event.endBootstrap`: take that permission back from the receive
    /// port with this handle: its address acquisition has ended.
    EndBootstrap(H),
}

/// What became of a call about the bootstrap permission, `Udp.BootstrapResult`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootstrapOutcome {
    /// `permitted`: the receive port holds the permission.
    Permitted,
    /// `refused`: the receive port was not given it.
    Refused,
    /// `ended`: the receive port no longer holds it.
    Ended,
}

/// What UDP gives the layer above.
///
/// `rfc/udp`'s outcomes (`Udp.Result`), each that concerns a receive port with
/// the handle of that port, and IP's result of each SEND
/// (`StackBoundary.SendResult`).
#[derive(Copy, Debug)]
pub enum FromUdp<H, B, M> {
    /// `Udp.Result.bind`, and the handle of the port made.
    Bound {
        /// The outcome.
        outcome: BindOutcome,
        /// The new port's handle, when one was made.
        handle: Option<H>,
    },
    /// `Udp.Result.closed`: the receive port with this handle is closed.
    Closed(H),
    /// `Udp.Result.send`: the SEND given to IP, its octets left out (they
    /// went to IP), or why the send was refused.
    Sent(SendOutcome<()>),
    /// `Udp.Result.reply`: the answer to a query.
    Reply(Reply<Address>),
    /// `Udp.Result.received`: the answer to a receive request on the
    /// receive port with this handle, the oldest datagram held for it
    /// (`Udp.Held`), or none when none is held.
    Received {
        /// The receive port's handle.
        handle: H,
        /// The datagram, if one was held.
        held: Option<Held<B>>,
    },
    /// An ICMP error for the receive port with this handle
    /// (`Udp.IcmpResult.passedUp`).
    Icmp {
        /// The receive port's handle.
        handle: H,
        /// The receive port.
        port: ReceivePort,
        /// The error.
        e: TransportError<B, M>,
    },
    /// IP's result of the oldest SEND whose result has not gone up, with the
    /// handle of the receive port that queued it, when one did. (Not
    /// named `Result`, which the Lean of every `FromUdp` method would read
    /// as this constructor.)
    IpResult {
        /// The handle of the receive port that queued it.
        handle: Option<H>,
        /// The result.
        result: SendResult,
    },
    /// The oldest datagram the receive port `handle` queued, to
    /// `destination`, which UDP dropped unsent for `why`: its source is not
    /// the host's, or it does not fit (RFC 1122 sections 3.3.4.2, 4.1.3.6
    /// and 4.1.4: UDP passes to the application the errors of a send).
    Unsent {
        /// The receive port's handle.
        handle: H,
        /// Why it was not sent.
        why: SendRefusal,
        /// The datagram's destination.
        destination: Address,
    },
    /// A receive operation whose caller-supplied buffer was shorter than the
    /// oldest datagram held on `handle` (`needed` octets: data plus received IP
    /// options); the datagram remains held unchanged (`Udp.Result.receiveTooSmall`).
    ReceiveTooSmall {
        /// The receive port's handle.
        handle: H,
        /// Minimum buffer length in octets required to receive the oldest entry.
        needed: usize,
    },
    /// `Udp.Result.bootstrap`: what became of a call about the bootstrap
    /// permission of the receive port with this handle.
    Bootstrap {
        /// The receive port's handle.
        handle: H,
        /// What became of it.
        outcome: BootstrapOutcome,
    },
}

// Clones written out as copies: a derived clone would call `Option`'s clone,
// which Aeneas's library leaves as an axiom.

impl Clone for ReceivePort {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy> Clone for Delivered<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy> Clone for Held<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy> Clone for ArrivalResult<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy> Clone for SendRequest<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<L: Copy, R: Copy, T: Copy> Clone for SendFacts<L, R, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy> Clone for SendOutcome<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for BindRequest {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy, M: Copy> Clone for IcmpResult<B, M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy, M: Copy, L: Copy, R: Copy, T: Copy, V: Copy> Clone for Event<B, M, L, R, T, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy, M: Copy> Clone for StepResult<B, M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Copy, B: Copy> Clone for ToUdp<H, B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Copy, B: Copy, M: Copy> Clone for FromUdp<H, B, M> {
    fn clone(&self) -> Self {
        *self
    }
}
