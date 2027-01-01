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
//! Octets are a buffer `B`. A carrier supplies the logical address family,
//! delivery and source classes, and the bounds of the transport bytes.
//!
//! A fact a record carries is true because the machine that fills it in is
//! proved against its RFC spec; the type alone holds no rule.

// `Datagram` is `StackBoundary.Received`, `Errored` the `TransportError` in the
// packet it came in. Each other type is one of the shared records in
// `rfc/addresses/StackBoundary.lean`, field for field, the records `rfc/ip`,
// `rfc/udp` and `rfc/tcp` state their rules over.

use fictionet_core::Address;
use fictionet_core::layer::Routed;
use fictionet_interface_packets::LinkCast;

/// A datagram that IP, or another carrier, hands to a transport.
///
/// It is the one item that crosses between IP and TCP, UDP and ICMP, up as
/// RECV and back down with a Port Unreachable verdict
/// ([`Request::PortUnreachable`]). The carrier supplies logical addresses
/// and traffic class. IP lends the original packet, including its header
/// and options for an error reply. Other carriers can lend the transport's
/// octets directly. The transport data always lies at `start..end`.
/// The carrier classifies delivery and source together with the logical
/// endpoints. Transports use these classifications when admitting traffic.
#[derive(Copy, Debug)]
#[repr(C)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "Field for field with StackBoundary.Received: independent verdicts of IP."
)]
pub struct Datagram<P> {
    /// Caller-owned octets. A carrier can include framing it needs for a reply.
    pub packet: P,
    /// The carrier's logical source and destination for the transport checksum.
    pub endpoints: DatagramEndpoints,
    /// The traffic class, including the low two ECN bits.
    pub traffic_class: u8,
    /// How the carrier delivered the datagram.
    pub delivery: DatagramDelivery,
    /// How the carrier classified its logical source.
    pub source_class: DatagramSource,
    /// The first octet of the transport datagram.
    pub start: u32,
    /// Where the transport's datagram ends.
    pub end: u32,
    /// `specificDestination`: `SpecDest`. "Since this may be a broadcast or
    /// multicast address, the `SpecDest` parameter (not shown in RFC-791)
    /// MUST be passed" (RFC 1122 3.4).
    pub specific: Specific,
    /// `link`: how the link frame carrying it was addressed (RFC 1122 2.4,
    /// 3.2.2; RFC 4443 2.4 (e.4), (e.5)).
    pub link: LinkCast,
    /// `replyAllowed`: IP's verdict that an ICMP error may answer this
    /// datagram (RFC 1122 3.2.2, RFC 4443 2.4 (e)).
    pub reply_allowed: bool,
    /// `directedBroadcast`: IP's verdict that the destination is a directed
    /// broadcast, which needs the host's masks (RFC 1122 3.2.1.3).
    pub directed_broadcast: bool,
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
    /// The first octet of the IP options that came with it.
    pub options_start: u8,
    /// How many octets lie between the IP options and `start`.
    pub options_apart: u16,
}

/// Addressing class of a carrier delivery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DatagramDelivery {
    /// Delivery to one endpoint.
    Unicast,
    /// Delivery to a broadcast group.
    Broadcast,
    /// Delivery to a multicast group.
    Multicast,
}

/// Addressing class of a carrier source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DatagramSource {
    /// An individual endpoint.
    Unicast,
    /// No assigned source, including the IPv4 current-network range.
    Unspecified,
    /// A broadcast address.
    Broadcast,
    /// A multicast address.
    Multicast,
    /// A known anycast address.
    Anycast,
}

/// Logical endpoints of one transport datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DatagramEndpoints {
    /// IPv4 transport identities.
    V4 {
        /// Source address.
        source: u32,
        /// Destination address.
        destination: u32,
    },
    /// IPv6 transport identities.
    V6 {
        /// Source address.
        source: u128,
        /// Destination address.
        destination: u128,
    },
}

impl DatagramEndpoints {
    /// The IP delivery class given its destination and incoming link cast.
    #[must_use]
    pub const fn delivery(self, link: LinkCast, directed_broadcast: bool) -> DatagramDelivery {
        match link {
            LinkCast::Broadcast => DatagramDelivery::Broadcast,
            LinkCast::Multicast => DatagramDelivery::Multicast,
            LinkCast::Unicast => match self {
                Self::V4 { destination, .. } if directed_broadcast || destination == u32::MAX => {
                    DatagramDelivery::Broadcast
                }
                Self::V4 { destination, .. } if destination >> 28 == 14 => {
                    DatagramDelivery::Multicast
                }
                Self::V6 { destination, .. } if destination >> 120 == 255 => {
                    DatagramDelivery::Multicast
                }
                _ => DatagramDelivery::Unicast,
            },
        }
    }

    /// The IP source class with its locally known address facts.
    #[must_use]
    pub const fn source_class(self, directed_broadcast: bool, anycast: bool) -> DatagramSource {
        if directed_broadcast {
            return DatagramSource::Broadcast;
        }
        if anycast {
            return DatagramSource::Anycast;
        }
        match self {
            Self::V4 { source, .. } if source == u32::MAX => DatagramSource::Broadcast,
            Self::V4 { source, .. } if source >> 28 == 14 => DatagramSource::Multicast,
            Self::V4 { source, .. } if source >> 24 == 0 => DatagramSource::Unspecified,
            Self::V6 { source, .. } if source >> 120 == 255 => DatagramSource::Multicast,
            Self::V6 { source: 0, .. } => DatagramSource::Unspecified,
            _ => DatagramSource::Unicast,
        }
    }

    /// The logical source and destination addresses.
    #[must_use]
    pub const fn addresses(self) -> (Address, Address) {
        match self {
            Self::V4 {
                source,
                destination,
            } => (Address::v4(source), Address::v4(destination)),
            Self::V6 {
                source,
                destination,
            } => (Address::v6(source), Address::v6(destination)),
        }
    }
}

/// The specific destination IP hands up with a datagram
/// (`specificDestination`).
///
/// It is the destination in its header, or, for an IPv4 datagram to a
/// broadcast or multicast address, the host's own address on the arrival
/// interface (RFC 1122 3.2.1.3), or none when that interface has no address
/// yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Specific {
    /// The destination in the IP header.
    Destination,
    /// This IPv4 address of the host's.
    Own4([u8; 4]),
    /// None: the arrival interface has no address.
    Unknown,
    /// None of the host's: a unicast the host took only because it is
    /// acquiring its address, for the binding that acquires it alone (RFC
    /// 2131 section 4.1: a server may unicast its DHCPOFFER and DHCPACK
    /// "to the client's hardware address and 'yiaddr' address" before the
    /// client holds that address). It never makes the address the host's.
    Acquiring,
}

/// Octet `at` of `p`, zero past its end.
const fn octet(p: &[u8], at: usize) -> u8 {
    if at < p.len() { p[at] } else { 0 }
}

/// Octets `at .. at + 4` of `p`, an IPv4 address; zeros when they are not
/// all inside it.
const fn four(p: &[u8], at: usize) -> [u8; 4] {
    if at + 4 > p.len() {
        return [0; 4];
    }
    [p[at], p[at + 1], p[at + 2], p[at + 3]]
}

/// Octets `at .. at + 16` of `p`, an IPv6 address; zeros when they are not
/// all inside it.
const fn sixteen(p: &[u8], at: usize) -> [u8; 16] {
    let mut out = [0; 16];
    if at + 16 > p.len() {
        return out;
    }
    let mut i = 0;
    while i < 16 {
        out[i] = p[at + i];
        i += 1;
    }
    out
}

/// The octets `start..end` of `p`; none when they are not all inside it.
fn within(p: &[u8], start: usize, end: usize) -> &[u8] {
    if (start > end) | (end > p.len()) {
        return &p[..0];
    }
    &p[start..end]
}

impl<P: AsRef<[u8]>> Datagram<P> {
    /// Whether the datagram's logical addresses use IPv6.
    pub const fn ipv6(&self) -> bool {
        matches!(self.endpoints, DatagramEndpoints::V6 { .. })
    }

    /// `source`: src, the source in the IP header (RFC 791 3.1, RFC 8200
    /// 3).
    pub const fn source(&self) -> Address {
        self.endpoints.addresses().0
    }

    /// `destination`: dst. "The result parameter dst contains the
    /// datagram's destination address" (RFC 1122 3.4).
    pub const fn destination(&self) -> Address {
        self.endpoints.addresses().1
    }

    /// The logical source and destination addresses.
    pub const fn ends(&self) -> (Address, Address) {
        self.endpoints.addresses()
    }

    /// `specificDestination`: `SpecDest` (RFC 1122 3.4).
    pub const fn specific_destination(&self) -> Option<Address> {
        match self.specific {
            Specific::Destination => Some(self.destination()),
            Specific::Own4(a) => Some(Address::V4(a)),
            Specific::Unknown | Specific::Acquiring => None,
        }
    }

    /// `tos`: the received TOS, or the IPv6 Traffic Class (RFC 1122
    /// 3.2.1.6, RFC 8200 7).
    pub const fn tos(&self) -> u8 {
        self.traffic_class
    }

    /// `bytes`: the transport's datagram, the IP payload after any IPv6
    /// extension headers, read in place.
    pub fn bytes(&self) -> &[u8] {
        within(self.packet.as_ref(), self.start as usize, self.end as usize)
    }

    /// `options`: opt, read in place: the IPv4 options area of the header,
    /// or the IPv6 extension headers before the upper-layer header (RFC
    /// 8200 4). "The parameter opt contains all the IP options received in
    /// the datagram; these MUST also be passed to the transport layer" (RFC
    /// 1122 3.4). [`Options4::passed`] reads the IPv4 options as IP passes
    /// them: every one but No Operation and End of Option List.
    pub fn options(&self) -> &[u8] {
        let fixed = if self.ipv6() { 40 } else { 20 };
        within(self.packet.as_ref(), fixed, self.start as usize)
    }

    /// `invoking`: the packet an ICMP error about the datagram quotes, its
    /// IP header and the datagram (RFC 792; RFC 1122 3.2.2; RFC 4443 2.4
    /// (c)).
    pub fn invoking(&self) -> &[u8] {
        within(self.packet.as_ref(), 0, self.end as usize)
    }

    /// Whether the destination is one of the host's own unicast addresses.
    /// IP hands up only a datagram for the host (RFC 1122 3.2.1.3: one of
    /// its addresses, a broadcast address, or a multicast group it joined;
    /// RFC 4291 2.7), so it is one whose destination is neither a group nor
    /// a directed broadcast.
    pub const fn to_host(&self) -> bool {
        self.to_host_at(&self.destination())
    }

    /// `to_host`, with the destination already read (`ends`).
    pub const fn to_host_at(&self, destination: &Address) -> bool {
        !destination.is_group() & !self.directed_broadcast
    }
}

impl<'a> Datagram<&'a [u8]> {
    /// Its logical IPv4 endpoints when the transport selected IPv4.
    #[must_use]
    pub const fn ipv4_endpoints(self) -> (u32, u32) {
        match self.endpoints {
            DatagramEndpoints::V4 {
                source,
                destination,
            } => (source, destination),
            DatagramEndpoints::V6 { .. } => (0, 0),
        }
    }

    /// Its logical IPv6 endpoints when the transport selected IPv6.
    #[must_use]
    pub const fn ipv6_endpoints(self) -> (u128, u128) {
        match self.endpoints {
            DatagramEndpoints::V6 {
                source,
                destination,
            } => (source, destination),
            DatagramEndpoints::V4 { .. } => (0, 0),
        }
    }

    /// The logical source and destination addresses.
    #[must_use]
    pub const fn addresses(self) -> (Address, Address) {
        self.endpoints.addresses()
    }

    /// `bytes`: the transport's datagram, read in place in the packet, for
    /// as long as the frame it came in.
    #[must_use]
    pub fn datagram(self) -> &'a [u8] {
        within(self.packet, self.start as usize, self.end as usize)
    }

    /// The IP options that came with it, read in place in the packet.
    #[must_use]
    pub fn datagram_options(self) -> &'a [u8] {
        let end = (self.start as usize).saturating_sub(self.options_apart as usize);
        within(self.packet, self.options_start as usize, end)
    }
}

/// IP's delivery of a datagram, with the context an error report or a release
/// needs.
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

/// An ICMP message that arrived, with what IP knows of the packet it came in.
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
/// whole quote.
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

/// Whether IPv4 routers may cut a datagram that is too long for the way.
///
/// The names are those of Linux's `IP_MTU_DISCOVER`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum DfMode {
    /// They may.
    Dont,
    /// They may not, and the sender learns the size that fits, unless even the smallest one
    /// does not.
    Want,
    /// They never may. What is too long is refused.
    Do,
}

/// A transport's SEND: a datagram it asks IP to send.
///
/// RFC 1122 3.4: `SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt =>
/// result )`. "Passing an Id parameter is optional" (RFC 1122 3.4), and this
/// record passes none: IP chooses it. IP owns source validation, fragmentation,
/// path limits and refusal.
///
/// The payload is a `B`, the options an `O`.
// The Lean record has the same list of octets for both.
#[derive(Copy, Debug)]
#[repr(C)]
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
    /// `dfMode`: the policy for setting DF.
    pub df_mode: DfMode,
    /// `options`: opt.
    pub options: O,
    /// `payload`: the transport's datagram; when the datagram is written in
    /// place behind IP's header, its length in octets ([`length`]), which
    /// SEND carries beside the buffer (RFC 1122 3.4: `SEND(src, dst, prot,
    /// TOS, TTL, BufPTR, len, Id, DF, opt)`).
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

/// A unit's length as the SEND records carry it, in 32 bits.
///
/// The records are `IpSend::payload` and the link's `Frame` of
/// `crates/interfaces/packets`, when the unit is written in place. 32 bits hold
/// every length IP can send (at most 65,535 octets, RFC 791 3.1, RFC 8200
/// 3); a longer length stays longer than that, so IP still refuses it.
#[must_use]
pub const fn length(octets: usize) -> u32 {
    if octets > u32::MAX as usize {
        u32::MAX
    } else {
        octets as u32
    }
}

/// The host's current unicast addresses and the IP services that answer for
/// them.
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

/// A call that asks IP for the source address or the largest sizes it would
/// use, or advises it that delivery fails: `GET_SRCADDR`, `GET_MAXSIZES` and
/// `ADVISE_DELIVPROB` (RFC 1122 3.4).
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

/// The answer to a [`Query`].
#[derive(Copy, Debug)]
pub enum Reply<A> {
    /// `srcAddr`: `GET_SRCADDR`'s local address, none when IP has none.
    SrcAddr {
        /// `localAddress`: the chosen source.
        local_address: Option<A>,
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

/// Why the network did not send a packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendRefusal {
    /// It can't be sent from or to such an address, or with such an option.
    Arguments,
    /// No route leads there.
    NoRoute,
    /// It is too long. The number is the most bytes that go, with the header of the layer
    /// that asked, such as the 8 bytes of UDP.
    TooLarge(u32),
    /// The device did not take it, or the machine did not answer on the cable (IPv4 on
    /// Ethernet).
    LocalNetwork,
    /// The machine, or the router to it, did not answer on the cable (IPv6, RFC 4861 section
    /// 7.2.2).
    AddressUnreachable6,
}

impl core::fmt::Display for SendRefusal {
    #[cold]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Arguments => f.write_str("an address or option IP does not send with"),
            Self::NoRoute => f.write_str("no route to the destination"),
            Self::TooLarge(most) => write!(f, "too large: at most {most} octets go"),
            Self::LocalNetwork => f.write_str("the link did not take the packet"),
            Self::AddressUnreachable6 => f.write_str("the next hop did not answer"),
        }
    }
}

impl core::error::Error for SendRefusal {}

/// The result of a SEND, handed back to the transport that made it: one for
/// each SEND, in the order of the SENDs.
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
/// Unreachable. IP builds the message.
///
/// "If a datagram arrives addressed to a UDP port for which there is no
/// pending LISTEN call, UDP SHOULD send an ICMP Port Unreachable message" (RFC
/// 1122 4.1.3.1).
#[derive(Clone, Copy, Debug)]
pub struct PortUnreachable<D> {
    /// `datagram`: the datagram IP passed up.
    pub datagram: D,
}

/// What IP passes up, a datagram or an ICMP error, with the protocol number
/// that says which transport it is for.
///
/// RFC 1122 3.2.2: "the IP protocol number MUST be extracted from the original
/// header and used to select the appropriate transport protocol entity to
/// handle the error."
#[derive(Clone, Copy, Debug)]
#[repr(C)]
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
}

// Clones written out as copies: a derived clone would call `Option`'s clone,
// which Aeneas's library leaves as an axiom.

impl<B: Copy> Clone for IpDelivery<B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<P: Copy> Clone for Datagram<P> {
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

impl<P: Copy> Clone for Errored<P> {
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

    /// These options with the padding "used to ensure that the internet header ends on a 32
    /// bit boundary", which is zero (RFC 791 3.1), and how many octets they are then: `None`
    /// for more than forty.
    #[must_use]
    pub const fn padded(options: &[u8]) -> Option<(Self, Leading)> {
        let len = options.len();
        if len > 40 {
            return None;
        }
        let Some(leading) = Leading::new(len.div_ceil(4) * 4) else {
            return None;
        };
        let mut out = Self::NONE;
        let mut at = 0;
        while at < len {
            out.octets[at] = options[at];
            at += 1;
        }
        out.len = leading.len;
        Some((out, leading))
    }

    /// The IPv4 options of the options area `area` of a header as IP passes
    /// them up: every option but No Operation and End of Option List, in
    /// order, each as received (RFC 1122 3.2.1.8: "All IP options (except
    /// NOP or END-OF-LIST) received in datagrams MUST be passed to the
    /// transport layer"), the first forty octets of them.
    #[must_use]
    pub const fn passed(area: &[u8]) -> Self {
        let mut out = Self::NONE;
        let mut len = 0usize;
        let end = area.len();
        let mut at = 0;
        while at < end {
            let kind = octet(area, at);
            let next = option_end(area, at);
            if (kind != 0) & (kind != 1) {
                let mut k = at;
                while k < next {
                    if len < 40 {
                        out.octets[len] = octet(area, k);
                        len += 1;
                    }
                    k += 1;
                }
            }
            at = next;
        }
        out.len = len as u8;
        out
    }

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

/// Where the option after the one at `at` starts in the options area
/// `area`: End of Option List ends the area, No Operation is one octet, any
/// other option its length, at least two (RFC 791 3.1).
const fn option_end(area: &[u8], at: usize) -> usize {
    let kind = octet(area, at);
    if kind == 0 {
        return area.len();
    }
    if kind == 1 {
        return at + 1;
    }
    let len = octet(area, at + 1) as usize;
    if len < 2 {
        return area.len();
    }
    at + len
}

/// The last address of a source route among `options` that is not used up.
///
/// The header names the next one, and this one when the datagram is there: "the next address in the source route
/// replaces the address in the destination address field" (RFC 791 3.1).
#[must_use]
pub const fn route_end(options: &[u8]) -> Option<[u8; 4]> {
    let mut at = 0;
    while at < options.len() {
        let next = option_end(options, at);
        if matches!(options[at], 131 | 137)
            && (octet(options, at + 1) >= 7)
            && (next <= options.len())
        {
            // The route is whole addresses; what is left behind them is none.
            let end = next - (next - at + 1) % 4;
            if options[at + 2] as usize <= end - at {
                return Some([
                    options[end - 4],
                    options[end - 3],
                    options[end - 2],
                    options[end - 1],
                ]);
            }
        }
        at = next;
    }
    None
}

/// The IPv4 options of a SEND, carried in its own packet (RFC 1122 3.4,
/// opt).
///
/// They are the first octets of the payload, ahead of the transport's
/// datagram: at most 40, on a 32-bit boundary (RFC 791 3.1). A SEND with none
/// carries a zero, and nothing is copied for them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leading {
    /// How many of the payload's first octets are options.
    len: u8,
}

impl Leading {
    /// No options.
    pub const NONE: Self = Self { len: 0 };

    /// `octets` octets of options: `None` when no header has as many.
    #[must_use]
    pub const fn new(octets: usize) -> Option<Self> {
        if (octets > 40) | (octets % 4 != 0) {
            return None;
        }
        Some(Self { len: octets as u8 })
    }

    /// How many octets.
    #[must_use]
    pub const fn octets(self) -> usize {
        self.len as usize
    }
}

/// An ICMP error IP hands a transport, in the packet it came in: the `e` of
/// [`Upward::Error`].
///
/// The packet holds the IP header with its options or extension headers
/// (`..start`), then the ICMP message (`start..end`): its eight octets of
/// type, code, checksum and the four type-specific octets, then the quote,
/// the invoking packet's IP header (`start + 8..upper`) and the octets of
/// its datagram after that header (`upper..end`). The carrier supplies the
/// parsed control facts and logical endpoints. The transport can match the
/// borrowed quote using those fields and the bytes of the quoted segment.
#[derive(Copy, Debug)]
#[repr(C)]
pub struct Errored<P> {
    /// The packet: the IP header, then the ICMP message.
    pub packet: P,
    /// Logical endpoints carrying the error.
    pub control_endpoints: DatagramEndpoints,
    /// Logical endpoints of the quoted send.
    pub quoted_endpoints: DatagramEndpoints,
    /// The IPv4 total length in the quote, zero for IPv6.
    pub quoted_ip_len: u16,
    /// The quoted network header length, including options or extensions.
    pub quoted_header_len: u16,
    /// The validated ICMP message fields.
    pub icmp: IcmpMessage,
    /// Where the IP headers end: the first octet of the ICMP message.
    pub start: u32,
    /// Where the quoted packet's IP header ends.
    pub upper: u32,
    /// Where the ICMP message ends.
    pub end: u32,
    /// `protocol`: the quoted packet's protocol, which names the transport
    /// the error is for (RFC 1122 3.2.2).
    pub protocol: u8,
    /// `control.hopLimit`: the TTL or Hop Limit of the ICMP message, or
    /// IP's own for a message it made (RFC 4861 6.1 reads it).
    pub hop_limit: u8,
    /// `control.fragmentHeader`: it arrived in fragments.
    pub fragment_header: bool,
    /// `control.specDest`: the ICMP message's specific destination (RFC
    /// 1122 3.2.1.3).
    pub specific: Specific,
}

impl<'a> Errored<&'a [u8]> {
    /// Whether the carrier reported an `ICMPv6` message.
    #[must_use]
    pub const fn ipv6(self) -> bool {
        matches!(self.control_endpoints, DatagramEndpoints::V6 { .. })
    }

    /// The logical source of the error.
    #[must_use]
    pub const fn source(self) -> Address {
        self.control_endpoints.addresses().0
    }

    /// The logical destination of the error.
    #[must_use]
    pub const fn destination(self) -> Address {
        self.control_endpoints.addresses().1
    }

    /// `control.specDest`: the specific destination, none when the arrival
    /// interface has no address.
    #[must_use]
    pub const fn specific_destination(self) -> Option<Address> {
        match self.specific {
            Specific::Destination => Some(self.destination()),
            Specific::Own4(a) => Some(Address::V4(a)),
            Specific::Unknown | Specific::Acquiring => None,
        }
    }

    /// `control.header`: the ICMP message's IP header with its options or
    /// extension headers, read in place.
    #[must_use]
    pub fn header(self) -> &'a [u8] {
        within(self.packet, 0, self.start as usize)
    }

    /// `control.bytes`: the ICMP message, read in place.
    #[must_use]
    pub fn bytes(self) -> &'a [u8] {
        within(self.packet, self.start as usize, self.end as usize)
    }

    /// `originalHeader`: the quoted packet's IP header, read in place.
    #[must_use]
    pub fn original_header(self) -> &'a [u8] {
        within(
            self.packet,
            (self.start as usize).saturating_add(8),
            self.upper as usize,
        )
    }

    /// `quoted`: the quoted octets after that header, read in place.
    #[must_use]
    pub fn quoted(self) -> &'a [u8] {
        within(self.packet, self.upper as usize, self.end as usize)
    }

    /// What it reports of the quoted packet's path, when it is a
    /// Fragmentation Needed or Packet Too Big ([`too_big_of`]).
    #[must_use]
    pub const fn too_big(self) -> Option<TooBig> {
        let ipv6 = self.ipv6();
        if !self.icmp.too_big(ipv6) {
            return None;
        }
        let rest = self.icmp.rest;
        let (mtu, quoted) = if ipv6 {
            (u32::from_be_bytes(rest), (0, 0))
        } else {
            (
                u16::from_be_bytes([rest[2], rest[3]]) as u32,
                (self.quoted_ip_len, self.quoted_header_len),
            )
        };
        Some(TooBig {
            destination: self.quoted_endpoints.addresses().1,
            mtu,
            quoted,
        })
    }

    /// The reported transport-octet limit, when the error contains an MTU.
    ///
    /// An IPv4 MTU counts as at least 68 octets (RFC 1191 section 3), and an
    /// IPv6 one below 1280 is discarded (RFC 8201 section 4).
    #[must_use]
    pub const fn transport_limit(self) -> Option<u32> {
        let Some(TooBig { mtu, .. }) = self.too_big() else {
            return None;
        };
        if mtu == 0 || (self.ipv6() && mtu < 1280) {
            return None;
        }
        let mtu = if mtu < 68 { 68 } else { mtu };
        Some(mtu.saturating_sub(self.quoted_header_len as u32))
    }

    /// The ICMP type, code and type-specific octets.
    #[must_use]
    pub const fn message(self) -> IcmpMessage {
        self.icmp
    }
}

/// What a machine on the way reported about a packet, in the numbers of ICMP.
///
/// The most common: for IPv4 kind 3 with code 0 or 1 is "no way there", and code 3 "the port
/// is not open"; for IPv6 it is kind 1 with codes 0 and 3, and code 4 (RFC 792, RFC 4443).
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

impl core::fmt::Display for IcmpMessage {
    #[cold]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "ICMP type {} code {}", self.kind, self.code)
    }
}

/// What a Fragmentation Needed or Packet Too Big reports of a path.
///
/// The path is the quoted packet's (RFC 1191 sections 4 and 5; RFC 4443
/// section 3.2). A transport that takes the error as about a packet it
/// sent hands it to IP, which lowers the path MTU then and only then
/// (Linux `tcp_v4_err` before `tcp_v4_mtu_reduced`).
#[derive(Clone, Copy, Debug)]
pub struct TooBig {
    /// The quoted packet's destination: the path's.
    pub destination: Address,
    /// The MTU reported: IPv4's Next-Hop MTU (zero from a router before
    /// RFC 1191), IPv6's MTU.
    pub mtu: u32,
    /// The quoted IPv4 datagram's Total Length and header length (RFC 1191
    /// section 5); zeros for IPv6.
    pub quoted: (u16, u16),
}

/// What the ICMP `message` (an `ICMPv6` one when `ipv6`), quoting a packet
/// whose IP header is `original`, reports of that packet's path: `None`
/// unless it is a Fragmentation Needed or Packet Too Big.
#[must_use]
pub const fn too_big_of(message: IcmpMessage, ipv6: bool, original: &[u8]) -> Option<TooBig> {
    if !message.too_big(ipv6) {
        return None;
    }
    let r = message.rest;
    if ipv6 {
        let mtu = ((r[0] as u32) << 24) | ((r[1] as u32) << 16) | ((r[2] as u32) << 8);
        return Some(TooBig {
            destination: Address::V6(sixteen(original, 24)),
            mtu: mtu | r[3] as u32,
            quoted: (0, 0),
        });
    }
    let total = ((octet(original, 2) as u16) << 8) | octet(original, 3) as u16;
    let header = 4 * (octet(original, 0) & 0x0f) as u16;
    Some(TooBig {
        destination: Address::V4(four(original, 16)),
        mtu: ((r[2] as u32) << 8) | r[3] as u32,
        quoted: (total, header),
    })
}

impl IcmpMessage {
    /// `ICMPv6` Destination Unreachable, Address Unreachable
    /// (RFC 4443 section 3.1).
    pub const ADDRESS_UNREACHABLE6: Self = Self {
        kind: 1,
        code: 3,
        rest: [0; 4],
    };

    /// Reads the type, code and type-specific fields at a carrier's ICMP offset.
    #[must_use]
    pub const fn read_fields(packet: &[u8], at: usize) -> Self {
        Self {
            kind: octet(packet, at),
            code: octet(packet, at.saturating_add(1)),
            rest: [
                octet(packet, at.saturating_add(4)),
                octet(packet, at.saturating_add(5)),
                octet(packet, at.saturating_add(6)),
                octet(packet, at.saturating_add(7)),
            ],
        }
    }

    /// Whether it says a packet was too big for its path: Fragmentation
    /// Needed (ICMP type 3, code 4; RFC 1191 section 4) or, an `ICMPv6`
    /// message when `ipv6`, Packet Too Big (type 2; RFC 4443 section 3.2).
    #[must_use]
    pub const fn too_big(&self, ipv6: bool) -> bool {
        let kind = self.kind;
        let code = self.code;
        if ipv6 {
            return kind == 2;
        }
        (kind == 3) & (code == 4)
    }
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
#[repr(C)]
pub enum Up<D, E> {
    /// A datagram or an ICMP error for a transport.
    Upward(Upward<D, E>),
    /// A path's estimate may be probed for a larger one (RFC 1191 6.5; RFC
    /// 8201 5.4).
    ProbeDue {
        /// The protocol whose datagram set the estimate.
        protocol: u8,
        /// The path and its estimate.
        notice: PathNotice,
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
    /// A datagram IP passed up, handed back for IP to answer with an ICMP Port
    /// Unreachable (RFC 1122 4.1.3.1).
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
    /// Give the host an IPv6 address: IP installs it on the link, which tests
    /// it first unless it is anycast (RFC 4862 5.4).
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
            Self::ProbeDue { protocol, .. } => *protocol,
        }
    }
}
