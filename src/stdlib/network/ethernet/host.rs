//! A host on an Ethernet segment: the host's side of the link-layer
//! protocols that [`Link`](super::Link) runs from the router's side.
//!
//! A world that owns a network card sees whole Ethernet frames. Before it
//! can exchange IP packets with the rest of the internet it has to do what
//! every host on a segment does: answer ARP and neighbor solicitations for
//! its own addresses, check that no other node uses its IPv6 addresses,
//! tell switches which multicast groups it listens to, and find the MAC
//! address of its gateway. A [`Host`] does all of that, and nothing else.
//! It does no I/O and has no clock: the caller passes in each frame and
//! the current time, and takes out IP packets for the world and frames to
//! send.
//!
//! # Driving it
//!
//! - [`Host::receive`] reads one frame from the segment. It returns the IP
//!   packet inside when the packet is for the world, and keeps ARP and
//!   neighbor discovery for itself.
//! - [`Host::transmit`] returns the next frame to send: answers to what
//!   [`receive`](Host::receive) read, and the messages the host's timers
//!   call for. Call it until it returns `None` after every call to
//!   `receive`, and again at [`Host::poll_at`].
//! - [`Host::send`] puts an Ethernet header on an IP packet from the world.
//! - [`Host::accepts`] is the host's receive filter, for a card that can
//!   filter frames itself.
//!
//! Any call can move [`poll_at`](Host::poll_at) earlier, so read it again
//! after each one.
//!
//! # What it does
//!
//! It answers ARP requests for its IPv4 addresses
//! ([RFC 826](https://www.rfc-editor.org/rfc/rfc826)), including probes
//! from hosts that check the address is free
//! ([RFC 5227](https://www.rfc-editor.org/rfc/rfc5227)), and neighbor
//! solicitations for its IPv6 addresses
//! ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 7.2.4),
//! including duplicate address detection from other nodes, which it
//! answers to all nodes.
//!
//! It has two IPv6 addresses: the global one it was given, and the
//! link-local one it makes from its MAC
//! ([RFC 4291](https://www.rfc-editor.org/rfc/rfc4291) appendix A). It
//! runs duplicate address detection on both
//! ([RFC 4862](https://www.rfc-editor.org/rfc/rfc4862) section 5.4): one
//! neighbor solicitation from the unspecified address each, then one
//! [`RETRANS_TIMER`] of waiting. Until it passes, an address is
//! tentative: packets to it are dropped and packets from it are not sent.
//! An address that fails stays unused for the life of the `Host`; the
//! host does not pick another. When the link-local address fails, the
//! host stops all IPv6 on the segment, as RFC 4862 section 5.4.5 says,
//! because the MAC it comes from is in use by another node.
//!
//! Before it checks an address, the host joins the address's
//! solicited-node multicast group
//! ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 7.2.1),
//! where neighbor solicitations for the address go. It says so in an MLDv2
//! report ([RFC 3810](https://www.rfc-editor.org/rfc/rfc3810) section
//! 6.1), from the unspecified address while its link-local address is
//! tentative, and sends the report [`MLD_ROBUSTNESS`] times. It also
//! listens to the all-nodes group, which is never reported. It does not
//! answer MLD queries.
//!
//! It finds its gateways' MACs: by ARP for IPv4, and by a neighbor
//! solicitation to the gateway's solicited-node group for IPv6, both again
//! every [`RETRANS_TIMER`] until answered. RFC 4861 section 7.2.2 gives up
//! after three solicitations and starts over with the next packet; a host
//! always has packets for its gateway, so this one keeps asking. Once
//! known, each gateway's entry follows the reachability states of RFC 4861
//! section 7.3 (reachable, stale, delay and probe), the same way for both
//! families, as Linux does for ARP. Solicited advertisements and ARP
//! replies to the host confirm the gateway. Other messages that carry the
//! gateway's MAC (its ARP requests, its neighbor solicitations for the
//! host's addresses, its router advertisements, and unsolicited
//! advertisements) teach or change the MAC as RFC 4861 sections 6.3.4,
//! 7.2.3 and 7.2.5 say. It keeps no other neighbors.
//!
//! The IPv6 gateway is either configured, or learned from router
//! advertisements ([`Ipv6Gateway`]). To learn it, the host sends up to
//! [`MAX_RTR_SOLICITATIONS`] router solicitations
//! ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 6.3.7),
//! then takes the first router that advertises a lifetime other than zero
//! as its default router, for as long as that lifetime lasts. It keeps the
//! router until the lifetime ends, the router advertises a lifetime of
//! zero, or it says it is no longer a router; then it waits for the next
//! advertisement. It takes no prefixes, MTU, hop limit or timers from
//! advertisements, and ignores redirects: its address and MTU are
//! configured, and it keeps the RFC's default timers.
//!
//! Every packet the world sends goes to the gateway of its family, whatever
//! its destination, as on a host whose only route is the default route.
//! Packets to a multicast or broadcast destination go to the group's MAC
//! instead. Packets are dropped, as Linux drops them while a neighbor is
//! unresolved, until the gateway's MAC is known, and when they are longer
//! than the MTU or come from an address the host may not use.
//!
//! Where the RFCs ask for a random delay so that hosts that start together
//! do not send at the same moment, the host, which has no randomness, sends
//! its first message at once and waits the whole interval before a repeat.
//! Where they ask for a random reachable time around [`REACHABLE_TIME`], it
//! uses `REACHABLE_TIME`.
//!
//! Every frame is read as hostile input: every length is checked before it
//! is read, and the neighbor discovery checksum is checked.

use std::collections::VecDeque;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use fictionet::stdlib::network::ip::Header;
use fictionet::stdlib::protocols::arp;
use fictionet::stdlib::protocols::mld::{self, Record, RecordType, Report};
use fictionet::stdlib::protocols::ndp::{
    self, Envelope, Message, NdOption, NeighborAdvertisement, NeighborSolicitation,
    RouterSolicitation,
};
use fictionet::time::{Duration, Instant};

use super::frame::{self, Frame, Mac, Upper};

/// How long the host waits for an answer before it asks again:
/// RETRANS_TIMER, 1 second
/// ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 10). It is
/// the wait between neighbor solicitations and between ARP requests (the
/// shortest [RFC 1122](https://www.rfc-editor.org/rfc/rfc1122) section
/// 2.3.2.1 allows for one address), and the wait after duplicate address
/// detection's last solicitation
/// ([RFC 4862](https://www.rfc-editor.org/rfc/rfc4862) section 5.4).
pub const RETRANS_TIMER: Duration = Duration::from_secs(1);

/// How long a gateway counts as reachable after it confirmed it:
/// REACHABLE_TIME, 30 seconds
/// ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 10).
pub const REACHABLE_TIME: Duration = Duration::from_secs(30);

/// How long the host keeps sending to a stale gateway before it checks
/// that the gateway is still there: DELAY_FIRST_PROBE_TIME, 5 seconds
/// ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 10).
pub const DELAY_FIRST_PROBE_TIME: Duration = Duration::from_secs(5);

/// How many unicast solicitations the host sends to check a stale gateway
/// before it forgets its MAC: MAX_UNICAST_SOLICIT, 3
/// ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 10).
pub const MAX_UNICAST_SOLICIT: u8 = 3;

/// How long the host waits between router solicitations:
/// RTR_SOLICITATION_INTERVAL, 4 seconds
/// ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 10).
pub const RTR_SOLICITATION_INTERVAL: Duration = Duration::from_secs(4);

/// How many router solicitations the host sends before it waits for
/// routers to advertise on their own: MAX_RTR_SOLICITATIONS, 3
/// ([RFC 4861](https://www.rfc-editor.org/rfc/rfc4861) section 10).
pub const MAX_RTR_SOLICITATIONS: u8 = 3;

/// How many neighbor solicitations duplicate address detection sends for
/// each address: DupAddrDetectTransmits, whose default is 1
/// ([RFC 4862](https://www.rfc-editor.org/rfc/rfc4862) section 5.1).
pub const DUP_ADDR_DETECT_TRANSMITS: u8 = 1;

/// How many times the host sends the report that joins its groups: the
/// Robustness Variable, whose default is 2
/// ([RFC 3810](https://www.rfc-editor.org/rfc/rfc3810) sections 6.1 and
/// 9.1).
pub const MLD_ROBUSTNESS: u8 = 2;

/// The longest wait between the reports that join the host's groups: the
/// Unsolicited Report Interval, 1 second
/// ([RFC 3810](https://www.rfc-editor.org/rfc/rfc3810) section 9.11).
pub const UNSOLICITED_REPORT_INTERVAL: Duration = Duration::from_secs(1);

/// What a [`Host`] is: its MAC, its IP configuration, and the largest IP
/// packet it sends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    /// The host's MAC.
    pub mac: Mac,
    /// The largest IP packet the host sends, in bytes: 1500 on most
    /// Ethernet segments.
    pub mtu: u16,
    /// The host's IPv4 configuration, or `None` for no IPv4.
    pub ipv4: Option<Ipv4Config>,
    /// The host's IPv6 configuration, or `None` for no IPv6.
    pub ipv6: Option<Ipv6Config>,
}

/// A host's IPv4 addresses and gateway.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ipv4Config {
    /// The host's addresses, with at least one entry and no duplicates.
    /// The first is the source of the host's own ARP requests.
    pub addresses: Vec<Ipv4Addr>,
    /// The gateway every packet goes to. It must be on the segment.
    pub gateway: Ipv4Addr,
}

/// A host's global IPv6 address and gateway. Its link-local address
/// comes from its MAC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ipv6Config {
    /// The host's global address.
    pub address: Ipv6Addr,
    /// Where the host's gateway comes from.
    pub gateway: Ipv6Gateway,
}

/// Where a host's IPv6 gateway comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ipv6Gateway {
    /// A gateway at this address, which must be on the segment, such as
    /// `fe80::1` on Hetzner.
    Configured(Ipv6Addr),
    /// The first router that advertises itself as a default router, as on
    /// AWS and Google Cloud.
    FromRouterAdvertisements,
}

/// Why a [`Config`] cannot make a [`Host`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigError {
    /// The MAC is all zeros or a group address.
    Mac(Mac),
    /// An IPv4 address or gateway is unspecified, broadcast, multicast or
    /// loopback, or the gateway is one of the host's own addresses.
    Ipv4(Ipv4Addr),
    /// IPv4 is configured without an address to resolve the gateway from.
    NoIpv4Addresses,
    /// The same IPv4 address appears more than once.
    DuplicateIpv4(Ipv4Addr),
    /// An IPv6 address or gateway is unspecified, multicast or loopback,
    /// the address is link-local, or the gateway is one of the host's own
    /// addresses.
    Ipv6(Ipv6Addr),
}

impl std::fmt::Display for ConfigError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConfigError::Mac(mac) => write!(f, "{mac:02x?} cannot be a host's MAC"),
            ConfigError::NoIpv4Addresses => write!(f, "IPv4 needs at least one host address"),
            ConfigError::DuplicateIpv4(a) => write!(f, "{a} appears more than once"),
            ConfigError::Ipv4(a) => write!(f, "{a} cannot be the host's IPv4 address or gateway"),
            ConfigError::Ipv6(a) => write!(f, "{a} cannot be the host's IPv6 address or gateway"),
        }
    }
}

impl std::error::Error for ConfigError {}

/// Where duplicate address detection stands for one of the host's IPv6
/// addresses ([RFC 4862](https://www.rfc-editor.org/rfc/rfc4862) section
/// 5.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressState {
    /// Being checked: not used yet.
    Tentative,
    /// Checked, and in use.
    Preferred,
    /// Another node uses it: never used.
    Duplicate,
}

/// What a frame from the segment is for.
#[derive(Debug, PartialEq, Eq)]
pub enum Received<'a> {
    /// An IP packet for the world, without the Ethernet header and padding.
    World(&'a [u8]),
    /// ARP or neighbor discovery, which the host took in. Any answer is
    /// waiting at [`Host::transmit`].
    Handled,
    /// Dropped.
    Drop(Dropped),
}

/// Why the host dropped a frame from the segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dropped {
    /// Shorter than an Ethernet header, an ARP packet that is not
    /// Ethernet/IPv4, a broken IP header, or a neighbor discovery message
    /// that is invalid, fragmented, has a wrong checksum, or names a group
    /// MAC as a node's.
    Malformed,
    /// From a group MAC or all zeros, which no node sends from.
    BadSource,
    /// From the host's own MAC: a copy of a frame it sent, looped back.
    Looped,
    /// To a MAC the host does not [accept](Host::accepts).
    NotForUs,
    /// Neither ARP, IPv4 nor IPv6 (VLAN tags and LLDP, for example).
    OtherType,
    /// For a family the host does not have, or IPv6 after the link-local
    /// address failed duplicate address detection.
    Off,
    /// To an IP address the host does not have, or has but may not use:
    /// tentative or duplicate.
    NotOurs,
}

/// Why [`Host::send`] did not frame a packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unsent {
    /// Not a whole IPv4 or IPv6 packet.
    Malformed,
    /// Longer than the MTU.
    TooBig,
    /// For a family the host does not have, or IPv6 after the link-local
    /// address failed duplicate address detection.
    Off,
    /// From an address that is not the host's, or is tentative or
    /// duplicate.
    Source,
    /// The gateway's MAC is not known yet, or no router has advertised
    /// itself.
    Unresolved,
}

/// One host on one Ethernet segment. See the [module](self) for what it
/// does.
#[derive(Debug)]
pub struct Host {
    mac: Mac,
    mtu: u16,
    v4: Option<V4>,
    v6: Option<V6>,
    /// Frames waiting for [`Host::transmit`].
    outbox: VecDeque<Vec<u8>>,
}

#[derive(Debug)]
struct V4 {
    addresses: Vec<Ipv4Addr>,
    gateway: Ipv4Addr,
    neighbor: Neighbor,
}

#[derive(Debug)]
struct V6 {
    link_local: Address,
    global: Address,
    /// The reports that join the solicited-node groups.
    reports: Repeat,
    gateway: Gateway,
}

#[derive(Debug)]
struct Address {
    addr: Ipv6Addr,
    dad: Dad,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Dad {
    /// `sent` solicitations are out; the next one, or the end of the
    /// check, is at `next`.
    Tentative {
        sent: u8,
        next: Instant,
    },
    Preferred,
    Duplicate,
}

/// A message sent `left` more times, the next at `next`.
#[derive(Clone, Copy, Debug)]
struct Repeat {
    left: u8,
    next: Instant,
}

#[derive(Debug)]
enum Gateway {
    Configured {
        addr: Ipv6Addr,
        neighbor: Neighbor,
    },
    Learned {
        solicitations: Repeat,
        router: Option<Router>,
    },
}

#[derive(Debug)]
struct Router {
    addr: Ipv6Addr,
    until: Instant,
    neighbor: Neighbor,
}

/// A gateway's entry in the neighbor cache, in the states of RFC 4861
/// section 7.3.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Neighbor {
    /// The MAC is not known; the next multicast solicitation is at `next`.
    Incomplete { next: Instant },
    /// Confirmed until `until`.
    Reachable { mac: Mac, until: Instant },
    /// Known, but not confirmed lately.
    Stale { mac: Mac },
    /// Used while stale; checked at `probe`.
    Delay { mac: Mac, probe: Instant },
    /// Being checked: `sent` unicast solicitations are out, and the next
    /// one is at `next`.
    Probe { mac: Mac, sent: u8, next: Instant },
}

/// The solicitation a neighbor entry calls for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Solicit {
    /// To everyone who might have the address: broadcast ARP, or the
    /// address's solicited-node group.
    Multicast,
    /// To the MAC the entry holds, to check it.
    Unicast(Mac),
}

impl Neighbor {
    fn new(now: Instant) -> Neighbor {
        Neighbor::Incomplete { next: now }
    }

    fn mac(&self) -> Option<Mac> {
        match *self {
            Neighbor::Incomplete { .. } => None,
            Neighbor::Reachable { mac, .. }
            | Neighbor::Stale { mac }
            | Neighbor::Delay { mac, .. }
            | Neighbor::Probe { mac, .. } => Some(mac),
        }
    }

    /// When the entry next calls for a solicitation.
    fn due(&self) -> Option<Instant> {
        match *self {
            Neighbor::Incomplete { next } | Neighbor::Probe { next, .. } => Some(next),
            Neighbor::Delay { probe, .. } => Some(probe),
            Neighbor::Reachable { .. } | Neighbor::Stale { .. } => None,
        }
    }

    /// A reachable entry turns stale when its time is up (RFC 4861 section
    /// 7.3.3).
    fn expire(&mut self, now: Instant) {
        if let Neighbor::Reachable { mac, until } = *self
            && now >= until
        {
            *self = Neighbor::Stale { mac };
        }
    }

    /// The solicitation due at `now`, if any. After [`MAX_UNICAST_SOLICIT`]
    /// unanswered probes the entry is deleted and resolution starts over
    /// (RFC 4861 section 7.3.3).
    fn fire(&mut self, now: Instant) -> Option<Solicit> {
        let next = now + RETRANS_TIMER;
        match *self {
            Neighbor::Incomplete { next: at } if now >= at => {
                *self = Neighbor::Incomplete { next };
                Some(Solicit::Multicast)
            }
            Neighbor::Delay { mac, probe } if now >= probe => {
                *self = Neighbor::Probe { mac, sent: 1, next };
                Some(Solicit::Unicast(mac))
            }
            Neighbor::Probe {
                mac,
                sent,
                next: at,
            } if now >= at => {
                if sent >= MAX_UNICAST_SOLICIT {
                    *self = Neighbor::Incomplete { next };
                    Some(Solicit::Multicast)
                } else {
                    *self = Neighbor::Probe {
                        mac,
                        sent: sent + 1,
                        next,
                    };
                    Some(Solicit::Unicast(mac))
                }
            }
            _ => None,
        }
    }

    /// The gateway sent a message that carries its MAC but does not
    /// confirm it is reachable: a new or changed MAC makes the entry stale,
    /// and the same MAC changes nothing (RFC 4861 sections 6.3.4 and
    /// 7.2.3).
    fn heard(&mut self, mac: Mac) {
        if self.mac() != Some(mac) {
            *self = Neighbor::Stale { mac };
        }
    }

    /// A neighbor advertisement from the gateway, or an ARP reply, which
    /// counts as a solicited advertisement that overrides (RFC 4861 section
    /// 7.2.5).
    ///
    /// Returns whether the advertisement updated the entry. Only then does
    /// its Router flag count: an advertisement without a MAC for an
    /// incomplete entry is discarded, and one that names another MAC without
    /// the Override flag at most makes the entry stale and "does not update
    /// the entry in any other way".
    #[must_use]
    fn advertised(
        &mut self,
        now: Instant,
        mac: Option<Mac>,
        solicited: bool,
        overrides: bool,
    ) -> bool {
        let reachable = |mac| Neighbor::Reachable {
            mac,
            until: now + REACHABLE_TIME,
        };
        let Some(known) = self.mac() else {
            let Some(mac) = mac else {
                return false;
            };
            *self = if solicited {
                reachable(mac)
            } else {
                Neighbor::Stale { mac }
            };
            return true;
        };
        let changed = mac.is_some_and(|mac| mac != known);
        if changed && !overrides {
            if let Neighbor::Reachable { .. } = self {
                *self = Neighbor::Stale { mac: known };
            }
            return false;
        }
        let mac = mac.unwrap_or(known);
        if solicited {
            *self = reachable(mac);
        } else if changed {
            *self = Neighbor::Stale { mac };
        }
        true
    }

    /// A packet went to the gateway: a stale entry starts the wait before
    /// it is checked (RFC 4861 section 7.3.3).
    fn used(&mut self, now: Instant) {
        if let Neighbor::Stale { mac } = *self {
            *self = Neighbor::Delay {
                mac,
                probe: now + DELAY_FIRST_PROBE_TIME,
            };
        }
    }
}

impl Address {
    fn tentative(addr: Ipv6Addr, now: Instant) -> Address {
        Address {
            addr,
            dad: Dad::Tentative { sent: 0, next: now },
        }
    }

    fn state(&self) -> AddressState {
        match self.dad {
            Dad::Tentative { .. } => AddressState::Tentative,
            Dad::Preferred => AddressState::Preferred,
            Dad::Duplicate => AddressState::Duplicate,
        }
    }

    /// The check passes when the last solicitation got no answer for
    /// [`RETRANS_TIMER`] (RFC 4862 section 5.4).
    fn expire(&mut self, now: Instant) {
        if let Dad::Tentative { sent, next } = self.dad
            && sent >= DUP_ADDR_DETECT_TRANSMITS
            && now >= next
        {
            self.dad = Dad::Preferred;
        }
    }

    fn due(&self) -> Option<Instant> {
        match self.dad {
            Dad::Tentative { next, .. } => Some(next),
            _ => None,
        }
    }
}

impl V6 {
    fn addresses(&self) -> [&Address; 2] {
        [&self.link_local, &self.global]
    }

    fn state(&self, addr: Ipv6Addr) -> Option<AddressState> {
        self.addresses()
            .into_iter()
            .find(|a| a.addr == addr)
            .map(Address::state)
    }

    fn uses(&self, addr: Ipv6Addr) -> bool {
        self.state(addr) == Some(AddressState::Preferred)
    }

    /// Whether IPv6 still runs: not after the link-local address failed
    /// duplicate address detection (RFC 4862 section 5.4.5).
    fn enabled(&self) -> bool {
        self.link_local.dad != Dad::Duplicate
    }

    /// When the host can send from its link-local address: neighbor and
    /// router solicitations wait for it.
    fn ready(&self) -> Instant {
        match self.link_local.dad {
            Dad::Tentative { next, .. } => next,
            _ => Instant::ZERO,
        }
    }

    /// The groups the host listens to: all nodes, and the solicited-node
    /// group of each address.
    fn groups(&self) -> [Ipv6Addr; 3] {
        [
            ndp::ALL_NODES,
            ndp::solicited_node(self.link_local.addr),
            ndp::solicited_node(self.global.addr),
        ]
    }

    /// The gateway's address and entry, when there is one.
    fn gateway(&mut self) -> Option<(Ipv6Addr, &mut Neighbor)> {
        match &mut self.gateway {
            Gateway::Configured { addr, neighbor } => Some((*addr, neighbor)),
            Gateway::Learned {
                router: Some(r), ..
            } => Some((r.addr, &mut r.neighbor)),
            Gateway::Learned { router: None, .. } => None,
        }
    }

    fn expire(&mut self, now: Instant) {
        self.link_local.expire(now);
        self.global.expire(now);
        if let Gateway::Learned { router, .. } = &mut self.gateway
            && router.as_ref().is_some_and(|r| now >= r.until)
        {
            *router = None;
        }
        if let Some((_, neighbor)) = self.gateway() {
            neighbor.expire(now);
        }
    }
}

/// Whether a MAC can be a node's own: not all zeros and not a group.
fn station(mac: Mac) -> bool {
    mac != [0; 6] && !frame::is_group(&mac)
}

impl Host {
    /// A host as `config` describes it, starting at `now`. Its first frames
    /// are due at once.
    pub fn new(config: Config, now: Instant) -> Result<Host, ConfigError> {
        if !station(config.mac) {
            return Err(ConfigError::Mac(config.mac));
        }
        let v4 = config.ipv4.map(|c| -> Result<V4, ConfigError> {
            let bad = |a: Ipv4Addr| {
                a.is_unspecified() || a.is_broadcast() || a.is_multicast() || a.is_loopback()
            };
            if c.addresses.is_empty() {
                return Err(ConfigError::NoIpv4Addresses);
            }
            for (index, address) in c.addresses.iter().enumerate() {
                if c.addresses[..index].contains(address) {
                    return Err(ConfigError::DuplicateIpv4(*address));
                }
            }
            for a in c.addresses.iter().copied().chain([c.gateway]) {
                if bad(a) {
                    return Err(ConfigError::Ipv4(a));
                }
            }
            if c.addresses.contains(&c.gateway) {
                return Err(ConfigError::Ipv4(c.gateway));
            }
            Ok(V4 {
                addresses: c.addresses,
                gateway: c.gateway,
                neighbor: Neighbor::new(now),
            })
        });
        let link_local = frame::link_local(config.mac);
        let v6 = config.ipv6.map(|c| -> Result<V6, ConfigError> {
            let bad = |a: Ipv6Addr| a.is_unspecified() || a.is_multicast() || a.is_loopback();
            if bad(c.address) || c.address.is_unicast_link_local() {
                return Err(ConfigError::Ipv6(c.address));
            }
            let gateway = match c.gateway {
                Ipv6Gateway::Configured(addr) => {
                    if bad(addr) || addr == c.address || addr == link_local {
                        return Err(ConfigError::Ipv6(addr));
                    }
                    Gateway::Configured {
                        addr,
                        neighbor: Neighbor::new(now),
                    }
                }
                Ipv6Gateway::FromRouterAdvertisements => Gateway::Learned {
                    solicitations: Repeat {
                        left: MAX_RTR_SOLICITATIONS,
                        next: now,
                    },
                    router: None,
                },
            };
            Ok(V6 {
                link_local: Address::tentative(link_local, now),
                global: Address::tentative(c.address, now),
                reports: Repeat {
                    left: MLD_ROBUSTNESS,
                    next: now,
                },
                gateway,
            })
        });
        Ok(Host {
            mac: config.mac,
            mtu: config.mtu,
            v4: v4.transpose()?,
            v6: v6.transpose()?,
            outbox: VecDeque::new(),
        })
    }

    /// The host's MAC.
    pub fn mac(&self) -> Mac {
        self.mac
    }

    /// The host's IPv6 link-local address, made from its MAC.
    pub fn link_local(&self) -> Ipv6Addr {
        frame::link_local(self.mac)
    }

    /// Where duplicate address detection stands for `addr`, or `None` if it
    /// is not one of the host's IPv6 addresses.
    pub fn address_state(&self, addr: Ipv6Addr) -> Option<AddressState> {
        self.v6.as_ref()?.state(addr)
    }

    /// The IPv4 gateway's MAC, once known.
    pub fn ipv4_gateway(&self) -> Option<Mac> {
        self.v4.as_ref()?.neighbor.mac()
    }

    /// The IPv6 gateway's address, when there is one, and its MAC, once
    /// known.
    pub fn ipv6_gateway(&self) -> Option<(Ipv6Addr, Option<Mac>)> {
        match &self.v6.as_ref()?.gateway {
            Gateway::Configured { addr, neighbor } => Some((*addr, neighbor.mac())),
            Gateway::Learned { router, .. } => router.as_ref().map(|r| (r.addr, r.neighbor.mac())),
        }
    }

    /// Whether the host takes in a frame to `dst`: its own MAC, broadcast,
    /// or the multicast MAC of an IPv6 group it listens to
    /// ([RFC 2464](https://www.rfc-editor.org/rfc/rfc2464) section 7).
    pub fn accepts(&self, dst: Mac) -> bool {
        dst == self.mac
            || dst == frame::BROADCAST
            || self.v6.as_ref().is_some_and(|v6| {
                v6.enabled() && v6.groups().iter().any(|g| frame::multicast_mac(*g) == dst)
            })
    }

    /// Applies what time alone changes: finished address checks, expired
    /// routers and reachable entries gone stale.
    fn expire(&mut self, now: Instant) {
        if let Some(v4) = &mut self.v4 {
            v4.neighbor.expire(now);
        }
        if let Some(v6) = &mut self.v6 {
            v6.expire(now);
        }
    }

    /// Reads one frame from the segment at `now`.
    pub fn receive<'a>(&mut self, now: Instant, bytes: &'a [u8]) -> Received<'a> {
        self.expire(now);
        let Some(f) = Frame::parse(bytes) else {
            return Received::Drop(Dropped::Malformed);
        };
        if !station(f.src) {
            return Received::Drop(Dropped::BadSource);
        }
        if f.src == self.mac {
            return Received::Drop(Dropped::Looped);
        }
        if !self.accepts(f.dst) {
            return Received::Drop(Dropped::NotForUs);
        }
        match f.ethertype {
            frame::ARP => self.arp(now, f.payload),
            frame::IPV4 => self.ipv4(f.payload),
            frame::IPV6 => self.ipv6(now, f.src, f.payload),
            _ => Received::Drop(Dropped::OtherType),
        }
    }

    fn arp<'a>(&mut self, now: Instant, payload: &[u8]) -> Received<'a> {
        let Some(v4) = &mut self.v4 else {
            return Received::Drop(Dropped::Off);
        };
        let Ok(p) = arp::Packet::receive(payload) else {
            return Received::Drop(Dropped::Malformed);
        };
        if !station(p.sender_mac) {
            return Received::Drop(Dropped::Malformed);
        }
        if p.sender_ip == v4.gateway {
            // A reply to the host confirms the gateway, as a solicited
            // advertisement does; anything else only names its MAC.
            if p.operation == arp::Operation::Reply
                && v4.addresses.contains(&p.target_ip)
                && p.target_mac == self.mac
            {
                // A reply carries a MAC and overrides, so it always applies.
                let _ = v4.neighbor.advertised(now, Some(p.sender_mac), true, true);
            } else {
                v4.neighbor.heard(p.sender_mac);
            }
        }
        // An announcement asks nothing. Probes, from 0.0.0.0, are answered
        // so the prober sees the address is taken (RFC 5227 section 2.1.1).
        if p.operation == arp::Operation::Request
            && v4.addresses.contains(&p.target_ip)
            && !p.is_announcement()
        {
            let reply = p.reply(self.mac);
            self.outbox.push_back(frame::frame(
                p.sender_mac,
                self.mac,
                frame::ARP,
                &reply.encode(),
            ));
        }
        Received::Handled
    }

    fn ipv4<'a>(&self, payload: &'a [u8]) -> Received<'a> {
        let Some(v4) = &self.v4 else {
            return Received::Drop(Dropped::Off);
        };
        let Some(p) = frame::ip_packet(frame::IPV4, payload) else {
            return Received::Drop(Dropped::Malformed);
        };
        if !v4
            .addresses
            .contains(&Ipv4Addr::new(p[16], p[17], p[18], p[19]))
        {
            return Received::Drop(Dropped::NotOurs);
        }
        Received::World(p)
    }

    fn ipv6<'a>(&mut self, now: Instant, src: Mac, payload: &'a [u8]) -> Received<'a> {
        if !self.v6.as_ref().is_some_and(V6::enabled) {
            return Received::Drop(Dropped::Off);
        }
        let Some(p) = frame::ip_packet(frame::IPV6, payload) else {
            return Received::Drop(Dropped::Malformed);
        };
        // Neighbor discovery stays with the host. Anything else to its
        // address goes to the world, whose stack decides what to do with
        // headers it cannot read.
        match frame::upper(p) {
            Ok(Upper::Icmp6 {
                kind,
                msg,
                fragment,
            }) if frame::is_neighbor_discovery(kind) => {
                // Neighbor discovery is never fragmented (RFC 6980).
                if fragment {
                    return Received::Drop(Dropped::Malformed);
                }
                return self.neighbor_discovery(now, src, p, msg);
            }
            Ok(Upper::Problem) if frame::problem_hides_neighbor_discovery(p) => {
                return Received::Drop(Dropped::Malformed);
            }
            _ => {}
        }
        let v6 = self.v6.as_ref().expect("checked above");
        if !v6.uses(frame::destination_v6(p)) {
            return Received::Drop(Dropped::NotOurs);
        }
        Received::World(p)
    }

    fn neighbor_discovery<'a>(
        &mut self,
        now: Instant,
        src: Mac,
        packet: &[u8],
        msg: &[u8],
    ) -> Received<'a> {
        let Some(envelope) = Envelope::of(packet) else {
            return Received::Drop(Dropped::Malformed);
        };
        let Ok(message) = Message::receive(&envelope, msg) else {
            return Received::Drop(Dropped::Malformed);
        };
        let source_ll = message.source_link_layer();
        let target_ll = message.target_link_layer();
        if source_ll.is_some_and(|m| !station(m)) || target_ll.is_some_and(|m| !station(m)) {
            return Received::Drop(Dropped::Malformed);
        }
        let v6 = self.v6.as_mut().expect("the caller checked IPv6 is on");
        let mut answer = None;
        match message {
            Message::NeighborSolicitation(ns) => match v6.state(ns.target) {
                // Another node checks the same address: it is a duplicate.
                // A solicitation from a unicast address is address
                // resolution for an address the host does not use yet, and
                // goes unanswered (RFC 4862 section 5.4.3).
                Some(AddressState::Tentative) => {
                    if envelope.source.is_unspecified() {
                        Host::duplicate(v6, ns.target);
                    }
                }
                Some(AddressState::Preferred) => {
                    if let (Some(mac), Some((gateway, neighbor))) = (source_ll, v6.gateway())
                        && envelope.source == gateway
                    {
                        neighbor.heard(mac);
                    }
                    answer = Some((envelope.source, ns.target, source_ll.unwrap_or(src)));
                }
                Some(AddressState::Duplicate) | None => {}
            },
            Message::NeighborAdvertisement(na) => match v6.state(na.target) {
                // Another node already has the address (RFC 4862 section
                // 5.4.4).
                Some(AddressState::Tentative) => Host::duplicate(v6, na.target),
                Some(_) => {}
                None => {
                    if let Some((gateway, neighbor)) = v6.gateway()
                        && na.target == gateway
                    {
                        let applied =
                            neighbor.advertised(now, target_ll, na.solicited, na.overrides);
                        // A learned router that says, in an advertisement
                        // that updates its entry, that it is no longer one
                        // leaves the default router list (RFC 4861 section
                        // 7.2.5).
                        if let Gateway::Learned { router, .. } = &mut v6.gateway
                            && applied
                            && !na.router
                        {
                            *router = None;
                        }
                    }
                }
            },
            Message::RouterAdvertisement(ra) => {
                let from = envelope.source;
                let lifetime = Duration::from_secs(u64::from(ra.router_lifetime));
                match &mut v6.gateway {
                    Gateway::Configured { addr, neighbor } => {
                        if let Some(mac) = source_ll
                            && from == *addr
                        {
                            neighbor.heard(mac);
                        }
                    }
                    Gateway::Learned {
                        solicitations,
                        router,
                    } => match router {
                        Some(r) if r.addr == from => {
                            if lifetime.is_zero() {
                                *router = None;
                            } else {
                                r.until = now + lifetime;
                                if let Some(mac) = source_ll {
                                    r.neighbor.heard(mac);
                                }
                            }
                        }
                        // One default router at a time.
                        Some(_) => {}
                        None if !lifetime.is_zero() => {
                            let mut neighbor = Neighbor::new(now);
                            if let Some(mac) = source_ll {
                                neighbor.heard(mac);
                            }
                            *router = Some(Router {
                                addr: from,
                                until: now + lifetime,
                                neighbor,
                            });
                            solicitations.left = 0;
                        }
                        None => {}
                    },
                }
            }
            // Hosts ignore router solicitations (RFC 4861 section 6.2.6 is
            // for routers), and this host ignores redirects.
            Message::RouterSolicitation(_) | Message::Redirect(_) => {}
        }
        if let Some((source, target, mac)) = answer {
            self.advertise(source, target, mac);
        }
        Received::Handled
    }

    fn duplicate(v6: &mut V6, addr: Ipv6Addr) {
        for a in [&mut v6.link_local, &mut v6.global] {
            if a.addr == addr {
                a.dad = Dad::Duplicate;
            }
        }
    }

    /// Answers a neighbor solicitation from `source` for `target`, one of
    /// the host's addresses, as RFC 4861 section 7.2.4 says: to all nodes
    /// when the solicitation is duplicate address detection from the
    /// unspecified address, and otherwise to the source, at `mac`.
    fn advertise(&mut self, source: Ipv6Addr, target: Ipv6Addr, mac: Mac) {
        let to_all = source.is_unspecified();
        let na = Message::NeighborAdvertisement(NeighborAdvertisement {
            router: false,
            solicited: !to_all,
            overrides: true,
            target,
            options: vec![NdOption::TargetLinkLayer(self.mac)],
        });
        let (dst, dst_mac) = if to_all {
            (ndp::ALL_NODES, frame::multicast_mac(ndp::ALL_NODES))
        } else {
            (source, mac)
        };
        // A source no answer can go to, such as a multicast one, gets none.
        if let Ok(packet) = na.packet(target, dst) {
            self.outbox
                .push_back(frame::frame(dst_mac, self.mac, frame::IPV6, &packet));
        }
    }

    /// The next frame to send at `now`, or `None` when there is nothing to
    /// send until [`poll_at`](Host::poll_at) or the next frame in.
    pub fn transmit(&mut self, now: Instant) -> Option<Vec<u8>> {
        self.expire(now);
        self.run_timers(now);
        self.outbox.pop_front()
    }

    /// Queues the frames the timers call for at `now`.
    fn run_timers(&mut self, now: Instant) {
        let mac = self.mac;
        let mut out = Vec::new();
        if let Some(v6) = &mut self.v6
            && v6.enabled()
        {
            let link_local = v6.link_local.addr;
            let ll_ready = v6.link_local.dad == Dad::Preferred;
            // Join the groups before checking the addresses (RFC 4862
            // section 5.4.2).
            if v6.reports.left > 0 && now >= v6.reports.next {
                let source = if ll_ready {
                    link_local
                } else {
                    Ipv6Addr::UNSPECIFIED
                };
                out.push(report(mac, source, v6));
                v6.reports.left -= 1;
                v6.reports.next = now + UNSOLICITED_REPORT_INTERVAL;
            }
            for a in [&mut v6.link_local, &mut v6.global] {
                if let Dad::Tentative { sent, next } = a.dad
                    && sent < DUP_ADDR_DETECT_TRANSMITS
                    && now >= next
                {
                    out.push(solicitation(
                        mac,
                        Ipv6Addr::UNSPECIFIED,
                        a.addr,
                        Solicit::Multicast,
                        false,
                    ));
                    a.dad = Dad::Tentative {
                        sent: sent + 1,
                        next: now + RETRANS_TIMER,
                    };
                }
            }
            if ll_ready {
                if let Gateway::Learned {
                    solicitations,
                    router: None,
                } = &mut v6.gateway
                    && solicitations.left > 0
                    && now >= solicitations.next
                {
                    out.push(router_solicitation(mac, link_local));
                    solicitations.left -= 1;
                    solicitations.next = now + RTR_SOLICITATION_INTERVAL;
                }
                if let Some((gateway, neighbor)) = v6.gateway()
                    && let Some(how) = neighbor.fire(now)
                {
                    out.push(solicitation(mac, link_local, gateway, how, true));
                }
            }
        }
        if let Some(v4) = &mut self.v4
            && let Some(how) = v4.neighbor.fire(now)
        {
            let request = arp::Packet {
                operation: arp::Operation::Request,
                sender_mac: mac,
                sender_ip: v4.addresses[0],
                target_mac: [0; 6],
                target_ip: v4.gateway,
            };
            let dst = match how {
                Solicit::Multicast => frame::BROADCAST,
                Solicit::Unicast(m) => m,
            };
            out.push(frame::frame(dst, mac, frame::ARP, &request.encode()));
        }
        self.outbox.extend(out);
    }

    /// When the host's timers next call for a frame, or `None` if they do
    /// not until a frame comes in. Call [`transmit`](Host::transmit) then.
    pub fn poll_at(&self) -> Option<Instant> {
        let mut times = Vec::new();
        if let Some(v4) = &self.v4 {
            times.extend(v4.neighbor.due());
        }
        if let Some(v6) = &self.v6
            && v6.enabled()
        {
            if v6.reports.left > 0 {
                times.push(v6.reports.next);
            }
            times.extend(v6.addresses().iter().filter_map(|a| a.due()));
            // Solicitations wait for the link-local address.
            let ready = v6.ready();
            match &v6.gateway {
                Gateway::Configured { neighbor, .. } => {
                    times.extend(neighbor.due().map(|t| t.max(ready)));
                }
                Gateway::Learned {
                    router: Some(r), ..
                } => times.extend(r.neighbor.due().map(|t| t.max(ready))),
                Gateway::Learned {
                    solicitations,
                    router: None,
                } => {
                    if solicitations.left > 0 {
                        times.push(solicitations.next.max(ready));
                    }
                }
            }
        }
        times.into_iter().min()
    }

    /// The frame that carries `packet`, an IP packet from the world, at
    /// `now`: to the gateway of its family, or to the group MAC of a
    /// multicast or broadcast destination.
    pub fn send(&mut self, now: Instant, packet: &[u8]) -> Result<Vec<u8>, Unsent> {
        self.expire(now);
        let header = Header::parse(packet).ok_or(Unsent::Malformed)?;
        if packet.len() > usize::from(self.mtu) {
            return Err(Unsent::TooBig);
        }
        let neighbor = match header.src {
            IpAddr::V4(src) => {
                let v4 = self.v4.as_mut().ok_or(Unsent::Off)?;
                if !v4.addresses.contains(&src) {
                    return Err(Unsent::Source);
                }
                Some(&mut v4.neighbor)
            }
            IpAddr::V6(src) => {
                let v6 = self
                    .v6
                    .as_mut()
                    .filter(|v6| v6.enabled())
                    .ok_or(Unsent::Off)?;
                if !v6.uses(src) {
                    return Err(Unsent::Source);
                }
                v6.gateway().map(|(_, n)| n)
            }
        };
        let gateway = neighbor.as_ref().and_then(|n| n.mac());
        let (dst, ethertype) =
            frame::destination(packet, gateway, None).ok_or(Unsent::Unresolved)?;
        if let Some(n) = neighbor
            && Some(dst) == gateway
        {
            n.used(now);
        }
        Ok(frame::frame(dst, self.mac, ethertype, packet))
    }
}

/// The MLDv2 report that joins the solicited-node groups of the host's
/// addresses, with the record a join sends: change to exclude, with no
/// sources (RFC 3810 section 6.1). The all-nodes group is never reported
/// (RFC 3810 section 6).
fn report(mac: Mac, source: Ipv6Addr, v6: &V6) -> Vec<u8> {
    let mut groups: Vec<Ipv6Addr> = v6.groups()[1..].to_vec();
    groups.dedup();
    let report = Report {
        records: groups
            .into_iter()
            .map(|group| Record {
                kind: RecordType::ChangeToExclude,
                group,
                sources: vec![],
            })
            .collect(),
    };
    let packet = report
        .packet(source)
        .expect("a report from the link-local or unspecified address is valid");
    let dst = frame::multicast_mac(mld::ALL_MLDV2_ROUTERS);
    frame::frame(dst, mac, frame::IPV6, &packet)
}

/// A neighbor solicitation from `source` for `target`: to the target's
/// solicited-node group, or to the target at a known MAC. Duplicate
/// address detection sends from the unspecified address, without the
/// source link-layer address (RFC 4861 section 7.2.2; RFC 4862 section
/// 5.4.2).
fn solicitation(
    mac: Mac,
    source: Ipv6Addr,
    target: Ipv6Addr,
    how: Solicit,
    with_mac: bool,
) -> Vec<u8> {
    let ns = Message::NeighborSolicitation(NeighborSolicitation {
        target,
        options: if with_mac {
            vec![NdOption::SourceLinkLayer(mac)]
        } else {
            vec![]
        },
    });
    let (dst, dst_mac) = match how {
        Solicit::Multicast => {
            let group = ndp::solicited_node(target);
            (group, frame::multicast_mac(group))
        }
        Solicit::Unicast(m) => (target, m),
    };
    let packet = ns
        .packet(source, dst)
        .expect("a solicitation for a configured unicast address is valid");
    frame::frame(dst_mac, mac, frame::IPV6, &packet)
}

/// A router solicitation to all routers, from the link-local address with
/// the host's MAC (RFC 4861 section 6.3.7).
fn router_solicitation(mac: Mac, source: Ipv6Addr) -> Vec<u8> {
    let rs = Message::RouterSolicitation(RouterSolicitation {
        options: vec![NdOption::SourceLinkLayer(mac)],
    });
    let packet = rs
        .packet(source, ndp::ALL_ROUTERS)
        .expect("a router solicitation from a link-local address is valid");
    frame::frame(
        frame::multicast_mac(ndp::ALL_ROUTERS),
        mac,
        frame::IPV6,
        &packet,
    )
}

