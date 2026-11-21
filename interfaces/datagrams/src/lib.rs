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

pub use fictionet_core::net::Address;
pub use fictionet_interface_packets::LinkCast;

/// The RECV parameters, `StackBoundary.Datagram`. RFC 1122 3.4: `RECV(BufPTR,
/// prot => result, src, dst, SpecDest, TOS, len, opt)`.
#[derive(Clone, Copy, Debug)]
pub struct Datagram<A, B, S> {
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
    pub options: B,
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
pub struct Received<A, B, S, L> {
    /// `toDatagram`: the RECV parameters.
    pub datagram: Datagram<A, B, S>,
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
#[derive(Copy, Debug)]
pub struct IpSend<B> {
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
    pub options: B,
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
/// socket takes it is the transport's choice; IP supplies the addresses.
#[derive(Clone, Copy, Debug)]
pub struct Incoming<A, R> {
    /// `source`: the source in the IP header.
    pub source: A,
    /// `destination`: the destination in the IP header.
    pub destination: A,
    /// `arrival`: the decoded segment and what IP knows of it.
    pub arrival: R,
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

impl<B: Copy> Clone for IpSend<B> {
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
