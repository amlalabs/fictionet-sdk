#![no_std]
#![allow(
    clippy::expl_impl_clone_on_copy,
    reason = "A derived clone of a type with an Option field calls Option's clone, which Aeneas leaves as an axiom."
)]

//! Datagrams with network facts: what crosses between IP and the transports
//! above it (TCP, UDP, ICMP).
//!
//! RFC 1122 3.4 fixes this interface: SEND and its result, RECV, `GET_SRCADDR`,
//! `GET_MAXSIZES`, `ADVISE_DELIVPROB`, and the ICMP messages passed up. RFC 9293
//! 3.9.2 says what TCP takes, and RFC 768 and RFC 1122 4.1 what UDP takes.
//!
//! Each type is one of the shared records in
//! `core/verification/address-spec/StackBoundary.lean`, field for field, the
//! records `rfc/ip`, `rfc/udp` and `rfc/tcp` state their rules over. Octets
//! are a buffer `B`. An address is core's [`Address`], which carries its
//! family, so a record's `ipv6` flag is the family of its addresses.
//!
//! A fact a record carries is true because the machine that fills it in is
//! proved against its RFC spec; the type alone holds no rule.

pub use fictionet_core::Address;
use fictionet_core::Routed;
pub use fictionet_interface_packets::LinkCast;

/// The RECV parameters, `StackBoundary.Datagram`. RFC 1122 3.4: `RECV(BufPTR,
/// prot => result, src, dst, SpecDest, TOS, len, opt)`.
///
/// The octets of `bytes` are a `B`, those of `options` an `O`: the same
/// list of octets in the Lean record, two types here so that the options
/// IP passes (a filtered copy for IPv4, a range of the packet for IPv6) can
/// differ from the payload's range.
#[derive(Clone, Copy, Debug)]
pub struct Datagram<A, B, S, O = B> {
    /// `source`: src, the source in the IP header.
    pub source: A,
    /// `destination`: dst. "The result parameter dst contains the
    /// datagram's destination address" (RFC 1122 3.4).
    pub destination: A,
    /// `specificDestination`: `SpecDest`.
    ///
    /// "Since this may be a broadcast or multicast address, the `SpecDest`
    /// parameter (not shown in RFC-791) MUST be passed" (RFC 1122 3.4).
    /// `rfc/ip` hands up `Option<Address>`: none when the arrival interface has
    /// no address yet.
    pub specific_destination: S,
    /// `bytes`: the transport's datagram, the IP payload after any IPv6
    /// extension headers.
    pub bytes: B,
    /// `options`: opt.
    ///
    /// "The parameter opt contains all the IP options received in the datagram;
    /// these MUST also be passed to the transport layer" (RFC 1122 3.4).
    pub options: O,
    /// `tos`: the received TOS, or the IPv6 Traffic Class (RFC 1122
    /// 3.2.1.6, RFC 8200 7).
    pub tos: u8,
    /// `replyAllowed`: IP's verdict that an ICMP error may answer this
    /// datagram (RFC 1122 3.2.2, RFC 4443 2.4 (e)).
    pub reply_allowed: bool,
    /// `directedBroadcast`: IP's verdict that the destination is a directed
    /// broadcast, which needs the host's masks (RFC 1122 3.2.1.3).
    pub directed_broadcast: bool,
}

/// What IP knows of a datagram it hands up beyond its header, from the
/// host's address masks and the interface it arrived on,
/// `StackBoundary.AddressFacts`.
#[derive(Clone, Copy, Debug)]
pub struct AddressFacts<L> {
    /// `interfaceAddresses`: each "IP address assigned to the physical
    /// interface on which the datagram arrived" (RFC 1122 3.2.1.3).
    pub interface_addresses: L,
    /// `link`: how the link frame carrying it was addressed (RFC 1122 2.4,
    /// 3.2.2; RFC 4443 2.4 (e.4), (e.5)).
    pub link: LinkCast,
    /// `sourceDirectedBroadcast`: the IPv4 source is a directed broadcast
    /// address, forms (d), (e) and (f) of RFC 1122 3.2.1.3: "It MUST NOT be
    /// used as a source address."
    pub source_directed_broadcast: bool,
    /// `fromOutside`: it arrived on a network interface, not from inside the
    /// host (RFC 1122 3.2.1.3 (g); RFC 4291 2.5.3).
    pub from_outside: bool,
    /// `sourceAnycast`: the IPv6 source is "an address known by the ICMP
    /// message originator to be an IPv6 anycast address" (RFC 4443 2.4
    /// (e.6)).
    pub source_anycast: bool,
}

/// A datagram IP hands a transport, `StackBoundary.Received`: the RECV
/// parameters and what IP knows of their addresses.
///
/// IP's receive rules give it and a transport's rules take it, so both are
/// stated over this one record.
#[derive(Clone, Copy, Debug)]
pub struct Received<A, B, S, L, O = B> {
    /// `toDatagram`: the RECV parameters.
    pub datagram: Datagram<A, B, S, O>,
    /// `toAddressFacts`: what IP knows of the addresses.
    pub facts: AddressFacts<L>,
}

/// IP's delivery of a datagram, with the context an error report or a release
/// needs, `StackBoundary.IpDelivery`.
///
/// Header options and the specific destination cross with it.
#[derive(Copy, Debug)]
pub struct IpDelivery<B> {
    /// `source`: the source in the IP header.
    pub source: Address,
    /// `destination`: the destination in the IP header.
    pub destination: Address,
    /// `protocol`: the protocol, or IPv6 upper-layer header, it is for (RFC
    /// 791 3.1, RFC 8200 4).
    pub protocol: u8,
    /// `header`: the IP header with its options or extension headers.
    pub header: B,
    /// `specDest`: the specific destination (RFC 1122 3.2.1.3), none when
    /// the arrival interface has no address.
    pub spec_dest: Option<Address>,
    /// `payload`: the upper-layer data.
    pub payload: B,
    /// `invoking`: the invoking packet an ICMP error about it would quote
    /// (RFC 792; RFC 1122 3.2.2; RFC 4443 2.4 (c)).
    pub invoking: B,
    /// `reportable`: an ICMP error may be sent about it (RFC 1122 3.2.2,
    /// RFC 4443 2.4 (e)).
    pub reportable: bool,
}

/// ICMP's received envelope, `StackBoundary.Control`.
///
/// Checksum and ND validation stay with their protocols; headers, fragmentation
/// history and the specific destination are kept for those decisions.
#[derive(Copy, Debug)]
pub struct Control<B> {
    /// `source`: the ICMP message's source.
    pub source: Address,
    /// `destination`: the ICMP message's destination.
    pub destination: Address,
    /// `hopLimit`: its TTL or Hop Limit (RFC 4861 6.1 reads it).
    pub hop_limit: u8,
    /// `fragmentHeader`: it arrived in fragments.
    pub fragment_header: bool,
    /// `header`: its IP header with options or extension headers.
    pub header: B,
    /// `specDest`: its specific destination.
    pub spec_dest: Option<Address>,
    /// `bytes`: the ICMP message.
    pub bytes: B,
}

/// An ICMP error handed to the transport of the packet it quotes, with the
/// whole quote, `StackBoundary.TransportError`.
///
/// "A Destination Unreachable message that is received MUST be reported to the
/// transport layer" (RFC 1122 3.2.2.1); "An incoming Time Exceeded message MUST
/// be passed to the transport layer" (RFC 1122 3.2.2.4). The transport's own
/// ICMP message type is `M`.
#[derive(Copy, Debug)]
pub struct TransportError<B, M> {
    /// `control`: the ICMP message as received.
    pub control: Control<B>,
    /// `protocol`: the quoted packet's protocol.
    pub protocol: u8,
    /// `originalHeader`: the quoted packet's IP header.
    pub original_header: B,
    /// `quoted`: the quoted octets after that header.
    pub quoted: B,
    /// `message`: the ICMP message, in the transport's terms.
    pub message: M,
}

/// A transport's SEND, `StackBoundary.IpSend`.
///
/// RFC 1122 3.4: `SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt =>
/// result )`. "Passing an Id parameter is optional" (RFC 1122 3.4), and this
/// record passes none: IP chooses it. IP owns source validation, fragmentation,
/// path limits and refusal.
///
/// The payload is a `B`, the options an `O`: the same list of octets in the
/// Lean record.
#[derive(Copy, Debug)]
pub struct IpSend<B, O = B> {
    /// `source`: src.
    pub source: Address,
    /// `destination`: dst.
    pub destination: Address,
    /// `protocol`: prot.
    pub protocol: u8,
    /// `tos`: TOS.
    ///
    /// "The IP layer MUST provide a means for the transport layer to set the
    /// TOS field of every datagram that is sent" (RFC 1122 3.2.1.6).
    pub tos: u8,
    /// `hopLimit`: TTL, or IP's default when none (RFC 1122 3.2.1.7).
    pub hop_limit: Option<u8>,
    /// `dontFragment`: DF.
    pub dont_fragment: bool,
    /// `options`: opt.
    pub options: O,
    /// `payload`: the transport's datagram.
    pub payload: B,
    /// `receiverLimit`: the receiver's assurance of a larger datagram (RFC
    /// 1191 section 3, RFC 8200 section 5); none leaves IP's conservative
    /// limit in force.
    pub receiver_limit: Option<u32>,
    /// `initializing`: the send is part of address initialization, which
    /// alone may use an unspecified source (RFC 1122 3.2.1.3 (a); RFC 4862
    /// 5.4).
    pub initializing: bool,
}

/// A decoded segment with what IP knows of it, `StackBoundary.Arrival`. The
/// segment's codec owns its validity; the transport owns its connections.
#[derive(Copy, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "Field for field with StackBoundary.Arrival: four independent verdicts of IP."
)]
pub struct Arrival<S, R> {
    /// `segment`: the decoded segment.
    pub segment: S,
    /// `broadcastDestination`: IP's verdict that it was addressed to a
    /// broadcast or multicast address (RFC 9293 3.9.2.3; RFC 1122 3.2.1.3).
    pub broadcast_destination: bool,
    /// `sourceValid`: IP's verdict that its source address is valid (RFC
    /// 9293 3.9.2.3: "An incoming SYN with an invalid source address MUST
    /// be ignored").
    pub source_valid: bool,
    /// `more`: IP holds further arrivals for the same connection now.
    pub more: bool,
    /// `ce`: its IP header carried the CE codepoint (RFC 3168 5).
    pub ce: bool,
    /// `returnRoute`: the return route of a completed IP Source Route
    /// option (RFC 9293 3.9.2.1).
    pub return_route: Option<R>,
}

/// An addressed, decoded transport input, `StackBoundary.Incoming`. Which
/// socket takes it is the transport's choice; IP supplies the addresses and
/// the options it received.
#[derive(Clone, Copy, Debug)]
pub struct Incoming<A, R, O> {
    /// `source`: the source in the IP header.
    pub source: A,
    /// `destination`: the destination in the IP header.
    pub destination: A,
    /// `arrival`: the decoded segment and what IP knows of it.
    pub arrival: R,
    /// `options`: opt. "The parameter opt contains all the IP options
    /// received in the datagram; these MUST also be passed to the transport
    /// layer" (RFC 1122 3.4).
    pub options: O,
}

/// The host's current unicast addresses and the IP services that answer for
/// them, `StackBoundary.HostView`.
///
/// An address configuration protocol changes it (RFC 2131 4.4.5); each
/// transport receives every change before any later send, and stops using an
/// address the new view no longer lists.
#[derive(Clone, Copy, Debug)]
pub struct HostView<L, V> {
    /// `addresses`: the host's own addresses.
    pub addresses: L,
    /// `services`: `GET_SRCADDR` and `GET_MAXSIZES` for them.
    pub services: V,
}

/// A call of the IP/transport interface that asks or advises IP,
/// `StackBoundary.Query`: `GET_SRCADDR`, `GET_MAXSIZES` and `ADVISE_DELIVPROB` (RFC
/// 1122 3.4).
///
/// A UDP application has the same calls: "The application interface to UDP MUST
/// provide the full services of the IP/transport interface described in Section
/// 3.4 of this document" (RFC 1122 4.1.4).
#[derive(Clone, Copy, Debug)]
pub enum Query<A> {
    /// `srcAddr`: `GET_SRCADDR(remote, TOS) -> local` (RFC 1122 3.4).
    SrcAddr {
        /// `remote`: the remote address.
        remote: A,
        /// `tos`: the type of service.
        tos: u8,
    },
    /// `maxSizes`: `GET_MAXSIZES(local, remote, TOS) -> MMS_R, MMS_S` (RFC
    /// 1122 3.4).
    MaxSizes {
        /// `localAddress`: the local address.
        local_address: A,
        /// `remote`: the remote address.
        remote: A,
        /// `tos`: the type of service.
        tos: u8,
    },
    /// `advise`: `ADVISE_DELIVPROB(sense, local, remote, TOS)` (RFC 1122 3.4).
    ///
    /// Positive advice from a transport is the upper-layer hint RFC 4861 7.3.1
    /// asks for: "In TCP, for example, receipt of a (new) acknowledgment
    /// indicates that previously sent data reached the peer."
    Advise {
        /// `positive`: "the parameter sense is a 1-bit flag indicating
        /// whether positive or negative advice is being given" (RFC 1122
        /// 3.4).
        positive: bool,
        /// `localAddress`: local.
        local_address: A,
        /// `remote`: remote.
        remote: A,
        /// `tos`: TOS.
        tos: u8,
    },
}

/// The answer to a [`Query`], `StackBoundary.Reply`.
#[derive(Copy, Debug)]
pub enum Reply<A> {
    /// `srcAddr`: `GET_SRCADDR`'s local address, none when IP has none.
    SrcAddr {
        /// `localAddress`: the chosen source.
        local_address: Option<A>,
    },
    /// `maxSizes`: `GET_MAXSIZES`'s `MMS_R` and `MMS_S` (RFC 1122 3.3.2, 3.3.3).
    MaxSizes {
        /// `receive`: `MMS_R`, the largest transport message that can be
        /// received.
        receive: usize,
        /// `send`: `MMS_S`, the largest transport message that can be sent.
        send: usize,
    },
    /// `advise`: the advice, as passed to IP.
    Advise {
        /// `positive`: its sense.
        positive: bool,
        /// `localAddress`: local.
        local_address: A,
        /// `remote`: remote.
        remote: A,
        /// `tos`: TOS.
        tos: u8,
    },
}

/// Why IP refused a SEND, `StackBoundary.SendRefusal`.
///
/// RFC 791 3.3: "result = response OK = datagram sent ok Error = error in
/// arguments or local network error".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendRefusal {
    /// `arguments`: the request breaks one of IP's send rules.
    Arguments,
    /// `noRoute`: its destination has no first hop.
    NoRoute,
    /// `tooLarge`: the datagram is larger than IP may send whole and IP may
    /// not fragment it.
    TooLarge,
    /// `localNetwork`: the host could not hand the datagram to the link, a
    /// "local network error" (RFC 791 3.3: "Error = error in arguments or
    /// local network error").
    LocalNetwork,
}

/// The result of a SEND, `StackBoundary.SendResult`, handed back to the
/// transport that made it: one for each SEND, in the order of the SENDs.
///
/// RFC 1122 3.4: `SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt =>
/// result )`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendResult {
    /// `sent`: the datagram is on the wire.
    Sent,
    /// `refused`: IP refused it, for this reason.
    Refused(SendRefusal),
}

/// A datagram a transport hands back to IP for IP to answer with an ICMP Port
/// Unreachable, `StackBoundary.PortUnreachable`. IP builds the message.
///
/// "If a datagram arrives addressed to a UDP port for which there is no
/// pending LISTEN call, UDP SHOULD send an ICMP Port Unreachable message" (RFC
/// 1122 4.1.3.1).
#[derive(Clone, Copy, Debug)]
pub struct PortUnreachable<D> {
    /// `datagram`: the datagram IP passed up.
    pub datagram: D,
}

/// What IP passes up toward its transports, by protocol number,
/// `StackBoundary.Upward`: the demux routes on `protocol`.
///
/// RFC 1122 3.2.2: "the IP protocol number MUST be extracted from the original
/// header and used to select the appropriate transport protocol entity to
/// handle the error."
#[derive(Clone, Copy, Debug)]
pub enum Upward<D, E> {
    /// `transport`: a received datagram for the transport `protocol` names.
    Transport {
        /// `protocol`: the protocol field of its IP header.
        protocol: u8,
        /// `d`: the datagram.
        d: D,
    },
    /// `error`: an ICMP error for the transport of the protocol named in the
    /// quoted original header.
    Error {
        /// `protocol`: the protocol of the quoted original header.
        protocol: u8,
        /// `e`: the error.
        e: E,
    },
    /// `none`: nothing goes up.
    None,
}

// Clones written out as copies: a derived clone would call `Option`'s clone,
// which Aeneas's library leaves as an axiom.

impl<B: Copy> Clone for IpDelivery<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy> Clone for Control<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy, O: Copy> Clone for IpSend<B, O> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S: Clone, R: Copy> Clone for Arrival<S, R> {
    /// A clone of the segment with the same verdicts; the return route is
    /// copied by a match, as `Option`'s clone is an axiom in Aeneas's
    /// library.
    fn clone(&self) -> Self {
        Self {
            segment: self.segment.clone(),
            broadcast_destination: self.broadcast_destination,
            source_valid: self.source_valid,
            more: self.more,
            ce: self.ce,
            return_route: match &self.return_route {
                Some(route) => Some(*route),
                None => None,
            },
        }
    }
}

impl<A: Copy> Clone for Reply<A> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Copy, M: Copy> Clone for TransportError<B, M> {
    fn clone(&self) -> Self {
        *self
    }
}

/// IPv4 options, as they go on the wire or as IP passes them up.
///
/// At most 40 octets. "The option field is variable in length. There may be zero or
/// more options" (RFC 791 3.1), within a header of at most 60 octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options4 {
    /// The octets; those from `len` on are zero.
    pub octets: [u8; 40],
    /// How many octets there are.
    pub len: u8,
}

impl Options4 {
    /// No options.
    pub const NONE: Self = Self {
        octets: [0; 40],
        len: 0,
    };

    /// The octets there are.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        let len = self.len as usize;
        if len <= 40 {
            &self.octets[..len]
        } else {
            &self.octets
        }
    }
}

/// The IPv4 options of a SEND, carried in its own packet (RFC 1122 3.4,
/// opt).
///
/// They are the first `len` octets of the payload, ahead of the transport's
/// datagram: at most 40 (RFC 791 3.1). A SEND with none carries a zero, and
/// nothing is copied for them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leading {
    /// How many of the payload's first octets are options.
    pub len: u8,
}

impl Leading {
    /// No options.
    pub const NONE: Self = Self { len: 0 };
}

/// The options IP passes up with a datagram (RFC 1122 3.4, opt).
///
/// For IPv4 every received option except No Operation and End of Option List, in
/// order, each as received (RFC 1122 3.2.1.8); for IPv6 the extension
/// headers before the upper-layer header, as received (RFC 8200 4), a range
/// `B` of the packet.
#[derive(Clone, Copy, Debug)]
pub enum Passed<B> {
    /// IPv4 options.
    Ipv4(Options4),
    /// IPv6 extension headers.
    Ipv6(B),
}

/// What is known of the arrival interface's addresses
/// (`AddressFacts.interfaceAddresses`).
///
/// Every address of the datagram's
/// family the host holds when IP hands the datagram up. IP holds the list
/// (`StackBoundary.HostView`); a transport asks for an address through
/// `GET_SRCADDR`, so the list is not copied into each datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostAddresses;

/// A datagram IP hands a transport, with the packet `P` its record's ranges
/// `B` lie in, and the range of that packet an ICMP error about the
/// datagram would quote (`StackBoundary.IpDelivery.invoking`).
///
/// The transport keeps the packet, or hands the whole delivery back with a
/// Port Unreachable verdict ([`Request::PortUnreachable`]).
#[derive(Debug)]
pub struct Delivery<P, B, O> {
    /// The packet.
    pub packet: P,
    /// The RECV parameters and what IP knows of the addresses.
    pub received: Received<Address, B, Option<Address>, HostAddresses, O>,
    /// `invoking`: the datagram an ICMP error about it quotes (RFC 792; RFC
    /// 1122 3.2.2; RFC 4443 2.4 (c)).
    pub invoking: B,
}

/// An ICMP error IP hands a transport, with the packet `P` its record's
/// ranges `B` lie in: the `e` of [`Upward::Error`].
#[derive(Debug)]
pub struct Errored<P, B> {
    /// The packet.
    pub packet: P,
    /// The error.
    pub error: TransportError<B, IcmpMessage>,
}

/// The fields of a received ICMP message after its checksum, as a transport
/// reads them: its type, code and the four type-specific octets (RFC 792;
/// RFC 4443 2.1). The `M` of [`TransportError`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IcmpMessage {
    /// The ICMP type.
    pub kind: u8,
    /// The ICMP code.
    pub code: u8,
    /// The four octets after the checksum: unused, a pointer (RFC 792
    /// Parameter Problem; RFC 4443 3.4), or a next-hop MTU (RFC 1191 4; RFC
    /// 4443 3.2).
    pub rest: [u8; 4],
}

/// A path's Path MTU estimate (RFC 1191 6.2-6.3; RFC 8201 5.2).
///
/// For the packetization layer: "packetization layers require an extension
/// of the interface in order to learn of changes in the value of the PMTU"
/// (RFC 1191 6.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathNotice {
    /// The path's source.
    pub source: Address,
    /// The path's destination.
    pub destination: Address,
    /// The path's TOS (zero for IPv6, whose paths are not told apart by it).
    pub tos: u8,
    /// The estimate.
    pub mtu: u32,
}

/// What IP hands up. Each item names the protocol it is for, so a demux
/// takes it to that protocol's machine (`Routed`).
#[derive(Debug)]
pub enum Up<D, E> {
    /// A datagram or an ICMP error for a transport (`StackBoundary.Upward`).
    Upward(Upward<D, E>),
    /// The result of a SEND of the protocol named, one for each SEND, in the
    /// order of the SENDs (`StackBoundary.SendResult`; RFC 1122 3.4).
    Done {
        /// The sending protocol.
        protocol: u8,
        /// The result.
        result: SendResult,
    },
    /// The answer to a query (RFC 1122 3.4) of the protocol named.
    Answer {
        /// The protocol that asked.
        protocol: u8,
        /// The answer.
        reply: Reply<Address>,
    },
    /// The Path MTU estimate of a path the protocol named uses changed (RFC
    /// 1191 6.1, 6.3; RFC 8201 5.2).
    PathMtu {
        /// The protocol.
        protocol: u8,
        /// The path and its estimate.
        notice: PathNotice,
    },
    /// A path's estimate may be probed for a larger one (RFC 1191 6.5; RFC
    /// 8201 5.4).
    ProbeDue {
        /// The protocol whose datagram set the estimate.
        protocol: u8,
        /// The path and its estimate.
        notice: PathNotice,
    },
    /// A setting or probe confirmation of the protocol named was refused.
    RefusedSetting {
        /// The protocol that asked.
        protocol: u8,
        /// The value refused.
        value: u32,
    },
}

/// What the user asks of the host's ICMP part.
#[derive(Debug)]
pub enum IcmpAsk<B> {
    /// Send an Echo Request (RFC 792; RFC 4443 4.1) from `source` to
    /// `destination` with this identifier and sequence number. The packet's
    /// first eight octets are left for the ICMP header; the rest is the data.
    Echo {
        /// The request's source.
        source: Address,
        /// The request's destination.
        destination: Address,
        /// Identifier.
        identifier: u16,
        /// Sequence Number.
        sequence: u16,
        /// Eight octets for the header, then the data.
        packet: B,
    },
}

/// What the host's ICMP part hands the user, in the packet it came in: a
/// reply `D` to the user's own request, or an ICMP error `E` about an ICMP
/// message the host sent.
#[derive(Debug)]
pub enum IcmpHeard<D, E> {
    /// An Echo Reply (type 0 or 129) or a Timestamp Reply (type 14).
    Reply(D),
    /// An ICMP error about an ICMP message the host sent.
    Error(E),
}

/// What a transport, or the host's ICMP part, asks of IP.
#[derive(Debug)]
pub enum Request<D, B> {
    /// SEND (RFC 1122 3.4), the payload a `B` that starts with the
    /// options (`Leading`).
    Send(IpSend<B, Leading>),
    /// A Path MTU probe of `mtu` octets: a SEND that goes whole, at most the
    /// first hop's MTU, unfragmented (RFC 1191 6.5; RFC 8201 5.4).
    Probe {
        /// The SEND.
        send: IpSend<B, Leading>,
        /// The probe's size.
        mtu: u32,
    },
    /// A probe of `mtu` octets reached its destination (RFC 1191 6.5; RFC
    /// 4821 7.6).
    ProbeSucceeded {
        /// The path's source.
        source: Address,
        /// The path's destination.
        destination: Address,
        /// The path's TOS.
        tos: u8,
        /// The probe's size.
        mtu: u32,
    },
    /// A datagram IP passed up, handed back for IP to answer with an ICMP
    /// Port Unreachable (`StackBoundary.PortUnreachable`; RFC 1122 4.1.3.1).
    PortUnreachable(PortUnreachable<D>),
    /// `GET_SRCADDR`, `GET_MAXSIZES` or `ADVISE_DELIVPROB` (RFC 1122 3.4).
    Query(Query<Address>),
    /// RFC 1122 3.2.1.7: the TTL of datagrams sent with none.
    SetTtl(u32),
    /// RFC 8200 3: the Hop Limit of packets sent with none.
    SetHopLimit(u32),
    /// A Redirect from a trusted source: datagrams for `destination` go
    /// through `gateway` (RFC 1122 3.2.2.2, 3.3.1.2).
    Redirect {
        /// The Redirect's sender.
        sender: Address,
        /// The redirected destination.
        destination: Address,
        /// The TOS it is for, if it names one.
        tos: Option<u8>,
        /// The new first hop.
        gateway: Address,
    },
    /// Give the host an IPv6 address: IP installs it on the link
    /// (`StackBoundary.AddressRequest.install`), which tests it first unless
    /// it is anycast (RFC 4862 5.4).
    Install {
        /// The address, as the number its octets spell big-endian.
        address: u128,
        /// It is an anycast address.
        anycast: bool,
        /// Seconds until it is deprecated, `None` for infinity (RFC 4862
        /// 5.5.4).
        preferred_lifetime: Option<u32>,
        /// Seconds until it is invalid, `None` for infinity (RFC 4862 2).
        valid_lifetime: Option<u32>,
    },
    /// Take an IPv6 address away from the host (RFC 4862 5.5.4).
    Withdraw(u128),
}

/// The protocol an [`Upward`] item is for.
#[allow(
    clippy::match_same_arms,
    reason = "One arm per variant: an or-pattern binds in several variants at once."
)]
const fn upward_protocol<D, E>(u: &Upward<D, E>) -> u8 {
    match u {
        Upward::Transport { protocol, .. } => *protocol,
        Upward::Error { protocol, .. } => *protocol,
        Upward::None => 0,
    }
}

#[allow(
    clippy::match_same_arms,
    reason = "One arm per variant: an or-pattern binds in several variants at once."
)]
impl<D, E> Routed for Up<D, E> {
    fn protocol(&self) -> u8 {
        match self {
            Self::Upward(u) => upward_protocol(u),
            Self::Done { protocol, .. } => *protocol,
            Self::Answer { protocol, .. } => *protocol,
            Self::PathMtu { protocol, .. } => *protocol,
            Self::ProbeDue { protocol, .. } => *protocol,
            Self::RefusedSetting { protocol, .. } => *protocol,
        }
    }
}
