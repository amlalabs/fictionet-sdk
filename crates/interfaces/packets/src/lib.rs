#![no_std]
#![allow(
    clippy::expl_impl_clone_on_copy,
    reason = "A derived clone of a type with an Option field calls Option's clone, which Aeneas leaves as an axiom."
)]

//! Packets with link facts: what crosses between the link and IP.
//!
//! Each type is one of the shared records in
//! `rfc/addresses/StackBoundary.lean`, field for field, the
//! records `rfc/link` and `rfc/ip` state their rules over. Octets are a
//! buffer `B`. An address is core's [`Address`], which carries its family,
//! so the records' `ipv6` flag is the family of their addresses.
//!
//! Up, from the link: a received IP packet with how its frame was addressed,
//! or a report that a transmission failed ([`IpInput`]), what became of an
//! address IP installed ([`AddressReport`]), a packet whose next hop could not
//! be resolved ([`AddressUnreachable`]), and the link's MTU and hop limit
//! ([`LinkParameters`]). IP sends a datagram with the next hop it chose
//! and its TOS ([`Frame`]). It can also give reachability advice
//! ([`Confirm`]), install or withdraw an address ([`AddressRequest`]),
//! and ask the link to answer for an IPv4 address ([`Address4Request`]).
//! Calls outside datagram transmission use [`LinkCall`] and [`LinkAnswer`].
//!
//! What does not cross: cache collection (RFC 4861 5.3), link-specific failure
//! information (RFC 4861 7.3.3), reinitialization and a new link-layer address
//! (RFC 4861 6.3.7, 7.2.6), the IPv6 Prefix List, Default Router List and
//! next-hop choice, and reports of a missing translation (RFC 1122 2.4), a
//! datagram over the link MTU, no route or an invalid source.

use fictionet_core::Address;

/// How a received frame was addressed, `StackBoundary.LinkCast`: "The
/// classification of the packet's destination physical address as a Link Layer
/// unicast, broadcast, or multicast" (RFC 1812 section 3.2).
///
/// The link's own codec classifies it.
#[derive(Clone, Copy, Debug)]
pub enum LinkCast {
    /// `unicast`: to an individual address.
    Unicast,
    /// `multicast`: to a group address other than broadcast.
    Multicast,
    /// `broadcast`: to the broadcast address.
    Broadcast,
}

/// IP's answer to the link when it takes a packet: IP refuses none.
///
/// Every
/// packet the link hands up is IP's to keep, deliver or discard by its own
/// rules (RFC 1122 3.2.1: "MUST silently discard"), so nothing goes back
/// down to the link for it.
#[derive(Clone, Copy, Debug)]
pub struct Taken;

/// A transmission failed through this resolved hop,
/// `StackBoundary.LinkFailure`: the report that a next hop could not be
/// resolved (RFC 1122 2.3.2.1, RFC 4861 7.3.3).
///
/// The route cache may have changed since the packet was queued.
#[derive(Clone, Copy, Debug)]
pub struct LinkFailure {
    /// `source`: the failed packet's source.
    pub source: Address,
    /// `destination`: the failed packet's destination.
    pub destination: Address,
    /// `tos`: the failed packet's type of service.
    pub tos: u8,
    /// `nextHop`: the hop it was sent through.
    pub next_hop: Address,
}

/// A packet or failure the link hands up, `StackBoundary.IpInput`.
///
/// "The packet receive interface between the IP layer and the link layer MUST
/// include a flag to indicate whether the incoming packet was addressed to a
/// link-layer broadcast address" (RFC 1122 2.4). IPv4 keeps the full
/// classification, since a router must tell link multicast from link broadcast
/// and unicast (RFC 1812 section 4.3.2.7). IPv6 treats link multicast and link
/// broadcast alike (RFC 4443 section 2.4 (e.4) and (e.5)), so one group flag is
/// enough.
#[derive(Clone, Copy, Debug)]
pub enum IpInput<B> {
    /// `ipv4`: the frame's data, of `EtherType` 0x0800 (RFC 894).
    Ipv4 {
        /// `bytes`: the IPv4 datagram, with any link pad.
        bytes: B,
        /// `link`: how its frame was addressed.
        link: LinkCast,
    },
    /// `ipv6`: the frame's data, of `EtherType` 0x86DD (RFC 2464 section 3).
    Ipv6 {
        /// `bytes`: the IPv6 packet, with any link pad.
        bytes: B,
        /// `multicast`: its frame was addressed to a group address,
        /// broadcast included.
        multicast: bool,
    },
    /// `failure`: a transmission failed.
    Failure(LinkFailure),
}

/// A complete encoded IP datagram, the next hop IP chose for it, and its type
/// of service, `StackBoundary.Frame`: what IP sends through the link.
///
/// "The packet send interface between the IP and link layers MUST include
/// the 5-bit TOS field (see Section 3.2.1.6)" (RFC 1122 2.4).
#[derive(Clone, Copy, Debug)]
pub struct Frame<B> {
    /// `nextHop`: the hop IP chose.
    pub next_hop: Address,
    /// `bytes`: the datagram; when it is written in place behind the link's
    /// header, its length in octets (32 bits, as `crates/interfaces/datagrams`'
    /// `length` gives it), so the link can tell whether it can
    /// carry it (RFC 894: "the maximum length of an IP datagram sent over
    /// an Ethernet is 1500 octets").
    pub bytes: B,
    /// `tos`: the Type of Service octet of the IPv4 header, which holds RFC
    /// 1122's 5-bit TOS field in its low-order bits (RFC 1122 3.2.1.6); for
    /// IPv6 the header's Traffic Class (RFC 8200 7).
    pub tos: u8,
}

/// Reachability advice for a neighbor from above the link,
/// `StackBoundary.Confirm`.
///
/// "A neighbor is considered reachable if the node has recently received a
/// confirmation that packets sent recently to the neighbor were received by
/// its IP layer. Positive confirmation can be gathered in two ways: hints from
/// upper-layer protocols that indicate a connection is making "forward
/// progress", or receipt of a Neighbor Advertisement message that is a
/// response to a Neighbor Solicitation message" (RFC 4861 7.3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Confirm {
    /// `neighbor`: the next hop the advice is about, an IPv6 address as the
    /// number its octets spell big-endian.
    pub neighbor: u128,
}

/// An IPv6 address IP gives the link or takes back,
/// `StackBoundary.AddressRequest`.
///
/// IP holds the host's address list and passes each change down. "Duplicate
/// Address Detection MUST be performed on all unicast addresses prior to
/// assigning them to an interface" (RFC 4862 5.4). Addresses are the number
/// their octets spell big-endian. No prefix length crosses: "an IPv6 address
/// isn't automatically associated with an IPv6 on-link prefix" (RFC 5942).
#[derive(Copy, Debug)]
pub enum AddressRequest {
    /// `install`: put the address on the interface, after its test.
    Install {
        /// `address`: the address.
        address: u128,
        /// `anycast`: it is an anycast address.
        ///
        /// "Duplicate Address Detection MUST NOT be performed on anycast
        /// addresses (note that anycast addresses cannot syntactically be
        /// distinguished from unicast addresses)" (RFC 4862 5.4).
        anycast: bool,
        /// `preferredLifetime`: seconds, `None` for infinity.
        ///
        /// "A preferred address becomes deprecated when its preferred lifetime
        /// expires" (RFC 4862 5.5.4).
        preferred_lifetime: Option<u32>,
        /// `validLifetime`: seconds, `None` for infinity. "A valid address
        /// becomes invalid when its valid lifetime expires" (RFC 4862 2).
        valid_lifetime: Option<u32>,
    },
    /// `withdraw`: take the address off the interface.
    Withdraw(u128),
}

/// An IPv4 address IP gives the link to answer for, or takes back,
/// `StackBoundary.Address4Request`.
///
/// "A multihomed host has multiple IP addresses, which we may think of as
/// "logical interfaces"" (RFC 1122 3.3.4.1). ARP answers for each: "?Am I the
/// target protocol address?", and a request the link makes carries "ar$spa
/// with the protocol address of itself" (RFC 826); the first address
/// installed and not withdrawn is that address. Addresses are the number
/// their octets spell big-endian (RFC 791 3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address4Request {
    /// `install`: answer for the address.
    Install(u32),
    /// `withdraw`: stop answering for it.
    Withdraw(u32),
}

/// What the link reports about an address IP installed,
/// `StackBoundary.AddressReport`.
///
/// "A tentative address is not considered "assigned to an interface" in the
/// traditional sense" (RFC 4862 5.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressReport {
    /// `assigned`: "Once an address is determined to be unique, it may be
    /// assigned to an interface" (RFC 4862 5.4).
    Assigned(u128),
    /// `duplicate`: "A tentative address that is determined to be a duplicate
    /// as described above MUST NOT be assigned to an interface" (RFC 4862
    /// 5.4.5).
    Duplicate {
        /// `address`: the address.
        address: u128,
        /// `ipv6Disabled`: the link disabled IP operation on the interface:
        /// "IP operation on the interface SHOULD be disabled" for a duplicate
        /// link-local address formed from the hardware address (RFC 4862
        /// 5.4.5).
        ipv6_disabled: bool,
    },
    /// `deprecated`: "A preferred address becomes deprecated when its
    /// preferred lifetime expires" (RFC 4862 5.5.4).
    Deprecated(u128),
    /// `preferred`: a deprecated address is preferred again, its preferred
    /// lifetime reset (RFC 4862 5.5.3 e)).
    Preferred(u128),
    /// `invalid`: "A valid address becomes invalid when its valid lifetime
    /// expires" (RFC 4862 2); it is no longer assigned.
    Invalid(u128),
}

/// The link's current IPv6 link MTU, `CurHopLimit` and default router,
/// `StackBoundary.LinkParameters`, handed up whenever any changes.
///
/// "`LinkMTU` The MTU of the link." "`CurHopLimit` The default hop limit to be
/// used when sending IP packets." (RFC 4861 6.3.2.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkParameters {
    /// `linkMtu`: the link MTU in octets.
    pub link_mtu: u32,
    /// `curHopLimit`: the hop limit of a send that names none.
    pub cur_hop_limit: u8,
    /// `router`: the default router a datagram to a destination off the
    /// link goes through, of those Router Advertisements named (RFC 4861
    /// section 6.3.6); zero for none.
    pub router: u128,
}

/// Why address resolution for a next hop ended without a link address.
#[derive(Clone, Copy, Debug)]
pub enum UnreachableReason {
    /// The next hop did not answer the link's solicitations (RFC 4861 7.2.2).
    NoAnswer,
    /// No address on the interface could be the source of a solicitation.
    NoSource,
    /// The link needed the lookup's place for another neighbor.
    PlaceNeeded,
}

/// A packet the link could not send because address resolution for its next
/// hop ended without an address, `StackBoundary.AddressUnreachable`.
///
/// "The sender MUST return ICMP destination unreachable indications with code
/// 3 (Address Unreachable) for each packet queued awaiting address
/// resolution" (RFC 4861 7.2.2).
#[derive(Clone, Copy, Debug)]
pub struct AddressUnreachable<B> {
    /// `nextHop`: the hop whose resolution ended.
    pub next_hop: Address,
    /// Why resolution ended without a link address.
    pub reason: UnreachableReason,
    /// `packet`: the packet.
    pub packet: B,
}

impl Clone for AddressRequest {
    fn clone(&self) -> Self {
        *self
    }
}

/// What the link gives IP.
#[derive(Debug)]
pub enum ToIp<P> {
    /// A received IP packet, with how its frame was addressed (RFC 1122
    /// 2.4).
    Packet(IpInput<P>),
    /// What became of one of the interface's addresses (RFC 4862 5.4,
    /// 5.5.4).
    Address(AddressReport),
    /// A packet whose next hop's address could not be resolved (RFC 4861
    /// 7.2.2).
    Unreachable(AddressUnreachable<P>),
    /// The link MTU and `CurHopLimit`, whenever either changes (RFC 4861
    /// 6.3.2, 6.3.4).
    Parameters(LinkParameters),
}

/// A call IP makes on the link outside the datagrams it sends: the link's
/// own API.
#[derive(Copy, Debug)]
pub enum LinkCall {
    /// An IPv4 address to answer ARP for, or to stop answering for (RFC 826,
    /// RFC 1122 3.3.4.1).
    Address4(Address4Request),
    /// An IPv6 address to put on the interface or take off it (RFC 4862
    /// 5.4).
    Address(AddressRequest),
    /// Upper-layer advice that a neighbor is reachable (RFC 4861 7.3.1).
    Confirm(Confirm),
    /// What became of the IPv6 address IP installed, the number its octets
    /// spell big-endian (RFC 4862 5.4).
    Report(u128),
    /// The link MTU and `CurHopLimit` (RFC 4861 6.3.2).
    Parameters,
}

impl Clone for LinkCall {
    fn clone(&self) -> Self {
        *self
    }
}

/// The link's answer to a [`LinkCall`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkAnswer {
    /// The call is done; nothing to report.
    Done,
    /// What became of the address ([`LinkCall::Report`]).
    Reported(AddressReport),
    /// Nothing to report of the address yet: it is tested, or not held
    /// ([`LinkCall::Report`]; RFC 4862 5.4: "A tentative address is not
    /// considered "assigned to an interface" in the traditional sense").
    Unreported,
    /// The link MTU and `CurHopLimit` ([`LinkCall::Parameters`]).
    Parameters(LinkParameters),
}
