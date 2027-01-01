//! Where packets go: by the ports' addresses and the routes.

use fictionet_core::{Address, Cidr, micros_to_ms};
use fictionet_layer_ip::{Limit, mask4, mask6};
use fictionet_net::Route;
use fictionet_net::time::Instant;

use crate::cuts;
use crate::header::{self, Seen};
use crate::interface::{self, Port, Used, owns};
use crate::kinds::{
    is_group, is_group_of_link, is_group_of_routers, is_link_local, is_unicast, is_v4, same,
    same_family,
};
use crate::memory::Held;
use crate::message::{self, Buffer, Neighbor, Report};
use crate::options::{self, LONGEST};
use crate::order::{self, RouteIndex};
use crate::room::Room;
use crate::{Error, Hop, Origin};

/// What the router decides by.
#[derive(Clone)]
pub struct Table<Ports, Routes> {
    pub ports: Ports,
    pub routes: Routes,
    /// Prefix-length index over the sorted `routes`.
    pub index: RouteIndex,
    /// The latest time given.
    pub now: Instant,
    /// When the first of the routes in force expires, in microseconds;
    /// `i64::MAX` when none does.
    pub expiry: i64,
    /// Whether a `Net` asked for packets.
    pub has_net: bool,
    /// How many of the `Net`'s packets wait.
    pub waiting: usize,
    /// The rate of the errors about the `Net`'s packets.
    pub limit: Limit,
    /// The Identification of the last IPv4 packet of the router's own.
    pub identification: u16,
}

/// How a packet that came in ended: sent on, or dropped for a reason.
#[derive(Clone, Copy)]
pub enum End {
    Forwarded,
    Malformed,
    Unrouted,
    Expired,
    TooBig,
    NoAnswer,
    Full,
    Refused,
    NoPort,
    Changed,
}

/// What is to be done with a packet.
#[derive(Clone, Copy)]
pub enum Fate {
    /// It goes to a hop.
    Pass(Held),
    /// It is an echo request for the router to answer, from this address.
    Answer(Address),
    /// It is dropped, and its sender hears why.
    Tell(End, Report),
    /// It is dropped.
    Drop(End),
}

/// Where the routes send a packet.
#[derive(Clone, Copy)]
enum Way {
    Hop(Hop),
    /// Nowhere: its sender hears of it.
    NoRoute,
    /// Nowhere: its destination is none a router sends to.
    Never,
}

/// The hop that the addresses and the routes give a packet, and the address
/// they were asked for.
#[derive(Clone, Copy)]
pub struct Found {
    pub stop: Address,
    pub hop: Hop,
}

/// Where a packet goes next.
#[derive(Clone, Copy)]
struct Stop {
    address: Address,
    /// Whether it has to be reached with no other router between.
    is_strict: bool,
    /// Whether it comes from a source route.
    is_followed: bool,
}

impl Stop {
    /// The destination `address` of a packet with no source route to follow.
    const fn at(address: Address) -> Self {
        Self {
            address,
            is_strict: false,
            is_followed: false,
        }
    }

    /// What becomes of a packet that can't get to this stop.
    const fn unreached(self) -> Fate {
        Fate::Tell(
            End::Unrouted,
            if self.is_followed {
                Report::RouteFailed
            } else {
                Report::NoRoute
            },
        )
    }
}

/// Whether `a` and `b` are the same hop.
const fn is_same_hop(a: Hop, b: Hop) -> bool {
    match (a, b) {
        (Hop::Host, Hop::Host) => true,
        (
            Hop::Port {
                port: a,
                address: x,
            },
            Hop::Port {
                port: b,
                address: y,
            },
        ) => (a == b) & same(x, y),
        _ => false,
    }
}

/// Whether a packet that takes `hop` is at `address` next.
pub const fn leads_to(hop: Hop, address: Address) -> bool {
    match hop {
        Hop::Host => true,
        Hop::Port { address: next, .. } => same(next, address),
    }
}

/// The way out of `port` to `address`.
const fn out_of(port: usize, address: Address) -> Way {
    Way::Hop(Hop::Port { port, address })
}

/// Whether `route` is in force at `now`: through the moment it expires.
const fn is_live(route: &Route, now: Instant) -> bool {
    match route.expires_at {
        Some(end) => now.total_micros() <= end.total_micros(),
        None => true,
    }
}

const fn add_one(count: &mut u64) {
    *count = count.saturating_add(1);
}

/// Whether each of `routes` names one of the `ports` ports and leads to an
/// address. A route for groups needs none: its packets go to their group.
pub const fn are_sound(routes: &[(usize, Route)], ports: usize) -> Result<(), Error> {
    let mut at = 0;
    while at < routes.len() {
        let (port, route) = &routes[at];
        if *port >= ports {
            return Err(Error::NoPort);
        }
        let to = route.cidr.address();
        let via = route.via_router;
        if !same_family(to, via) | !(is_unicast(via) | is_group(to)) {
            return Err(Error::Address);
        }
        at += 1;
    }
    Ok(())
}

impl<Ports, Routes, D> Table<Ports, Routes>
where
    Ports: Room<Item = Port<D>>,
    Routes: Room<Item = (usize, Route)>,
{
    /// The time in whole milliseconds, as the links count it.
    pub const fn now_ms(&self) -> u64 {
        micros_to_ms(self.now.total_micros())
    }

    /// Moves the clock to `now`, never back. Whether a route expired.
    pub const fn advance(&mut self, now: Instant) -> bool {
        if now.total_micros() > self.now.total_micros() {
            self.now = now;
        }
        self.expiry < self.now.total_micros()
    }

    /// Stably sorts the routes in place and rebuilds the lookup index.
    pub fn prepare_routes(&mut self) {
        self.index = order::prepare(self.routes.all_mut());
    }

    /// Finds the first time a route in force expires.
    pub fn find_expiry(&mut self) {
        let routes = self.routes.all();
        let mut first = i64::MAX;
        let mut at = 0;
        while at < routes.len() {
            let route = &routes[at].1;
            if let Some(end) = route.expires_at
                && is_live(route, self.now)
                && end.total_micros() < first
            {
                first = end.total_micros();
            }
            at += 1;
        }
        self.expiry = first;
    }

    /// The port of this number, if it is in use.
    pub fn port(&self, port: usize) -> Option<&Used<D>> {
        interface::at(self.ports.all(), port)
    }

    /// The port of this number, if it is in use, to change.
    pub fn port_mut(&mut self, port: usize) -> Option<&mut Used<D>> {
        interface::at_mut(self.ports.all_mut(), port)
    }

    /// How many packets from `from` wait.
    fn waiting(&self, from: Origin) -> usize {
        match from {
            Origin::Host => self.waiting,
            Origin::Port(port) => interface::waiting(self.ports.all(), port),
        }
    }

    /// Notes that `count` packets from `from` wait.
    fn set_waiting(&mut self, from: Origin, count: usize) {
        match from {
            Origin::Host => self.waiting = count,
            Origin::Port(port) => {
                if let Some(used) = self.port_mut(port) {
                    used.waiting = count;
                }
            }
        }
    }

    /// One more packet from `from` waits.
    pub fn one_waits(&mut self, from: Origin) {
        self.set_waiting(from, self.waiting(from).saturating_add(1));
    }

    /// One packet from `from` waits no longer.
    pub fn one_goes(&mut self, from: Origin) {
        self.set_waiting(from, self.waiting(from).saturating_sub(1));
    }

    /// Whose packets hold the most slots; `from` among equals.
    pub fn busiest(&self, from: Origin) -> Origin {
        let own = self.waiting(from);
        let (mut busiest, mut most) = if self.waiting > own {
            (Origin::Host, self.waiting)
        } else {
            (from, own)
        };
        let ports = self.ports.all();
        let mut port = 0;
        while port < ports.len() {
            let waiting = interface::waiting(ports, port);
            if waiting > most {
                most = waiting;
                busiest = Origin::Port(port);
            }
            port += 1;
        }
        busiest
    }

    /// Counts a packet from `from` that ended so.
    pub fn count(&mut self, from: Origin, end: End) {
        let Origin::Port(port) = from else {
            return;
        };
        let Some(used) = self.port_mut(port) else {
            return;
        };
        let counts = &mut used.counts;
        add_one(match end {
            End::Forwarded => &mut counts.forwarded,
            End::Malformed => &mut counts.malformed,
            End::Unrouted => &mut counts.unrouted,
            End::Expired => &mut counts.expired,
            End::TooBig => &mut counts.too_big,
            End::NoAnswer => &mut counts.no_answer,
            End::Full => &mut counts.full,
            End::Refused => &mut counts.refused,
            End::NoPort => &mut counts.no_port,
            End::Changed => &mut counts.changed,
        });
    }

    /// Where the packet `seen` from `from` goes by the addresses and the
    /// routes: to its destination, or the next stop of its source route. Else
    /// what becomes of a packet that has no way. The router wrote it when
    /// `is_made`.
    pub fn find(&self, from: Origin, is_made: bool, seen: &Seen<'_>) -> Result<Found, Fate> {
        if matches!(from, Origin::Port(_)) && !is_made && owns(self.ports.all(), from, seen.source)
        {
            return Err(Fate::Drop(End::Unrouted));
        }
        if let Some(octet) = seen.fault {
            return Err(Fate::Tell(End::Malformed, Report::Wrong(octet)));
        }
        let stop = match from {
            Origin::Port(_) if !is_made => self.stop(from, seen)?,
            _ => Stop::at(seen.destination),
        };
        let hop = match self.way(from, is_made, stop.address) {
            Way::Hop(hop) => hop,
            Way::NoRoute => return Err(stop.unreached()),
            Way::Never => return Err(Fate::Drop(End::Unrouted)),
        };
        if stop.is_strict & stop.is_followed & !leads_to(hop, stop.address) {
            return Err(stop.unreached());
        }
        Ok(Found {
            stop: stop.address,
            hop,
        })
    }

    /// Whether the hop found for a packet from `from` that waits is still
    /// the one that would be found.
    pub fn still_finds(&self, from: Origin, held: &Held) -> bool {
        match self.way(from, held.is_made, held.stop) {
            Way::Hop(hop) => is_same_hop(hop, held.found),
            _ => false,
        }
    }

    /// What becomes of the packet `seen` from `from` that the rule lets go to
    /// `hop`.
    pub fn settle(
        &self,
        from: Origin,
        is_made: bool,
        seen: &Seen<'_>,
        found: Found,
        hop: Hop,
    ) -> Fate {
        let why = match hop {
            Hop::Host => self.why_not_for_host(from, is_made, seen),
            Hop::Port { port, address } => {
                let arrival = match from {
                    Origin::Port(arrival) if !is_made => Some(arrival),
                    _ => None,
                };
                self.why_not_out(arrival, seen, port, address)
            }
        };
        if let Some(fate) = why {
            return fate;
        }
        Fate::Pass(Held {
            is_made,
            stop: found.stop,
            found: found.hop,
            hop,
            sent: 0,
            is_asked: false,
        })
    }

    /// Where the packet `seen`, which came in at `from`, goes next.
    fn stop(&self, from: Origin, seen: &Seen<'_>) -> Result<Stop, Fate> {
        let ports = self.ports.all();
        if seen.is_plain || !options::has_route(header::header4(seen.octets)) {
            return Ok(Stop::at(seen.destination));
        }
        let is_strict = options::is_strict(header::header4(seen.octets));
        if owns(ports, from, seen.destination) {
            let address = next_stop(ports, from, seen.octets);
            return Ok(Stop {
                address,
                is_strict,
                is_followed: !same(address, seen.destination),
            });
        }
        if is_strict {
            return Err(Fate::Tell(End::Unrouted, Report::OffRoute));
        }
        Ok(Stop::at(seen.destination))
    }

    /// What else becomes of a packet for the router itself than to wait for
    /// its `Net`.
    fn why_not_for_host(&self, from: Origin, is_made: bool, seen: &Seen<'_>) -> Option<Fate> {
        if !is_made && header::is_echo_request(seen) {
            if !is_unicast(seen.source) || self.broadcast_port(seen.source).is_some() {
                return Some(Fate::Drop(End::Unrouted));
            }
            if let Some(me) = self.answerer(from, seen) {
                return Some(Fate::Answer(me));
            }
        }
        if !self.has_net {
            return Some(Fate::Drop(End::NoPort));
        }
        None
    }

    /// The address the echo request `seen` from `from` is answered from: the
    /// one it was sent to, or for one sent to a group or an anycast address
    /// the one of its port nearest to the sender (RFC 4443 section 4.2).
    fn answerer(&self, from: Origin, seen: &Seen<'_>) -> Option<Address> {
        let ports = self.ports.all();
        let to = seen.destination;
        if interface::has_unicast(ports, to) {
            return Some(to);
        }
        if !owns(ports, from, to) && !is_group_of_routers(to) {
            return None;
        }
        match from {
            Origin::Port(port) => interface::source_for(ports, port, seen.source),
            Origin::Host => self.source_towards(Hop::Host, seen.source),
        }
    }

    /// What else becomes of a packet for `address` on the link of `port` than
    /// to go there. It passes through from the port `arrival`, if from one.
    fn why_not_out(
        &self,
        arrival: Option<usize>,
        seen: &Seen<'_>,
        port: usize,
        address: Address,
    ) -> Option<Fate> {
        let Some(used) = self.port(port) else {
            return Some(Fate::Drop(End::NoPort));
        };
        if !same_family(address, seen.destination) {
            return Some(Fate::Drop(End::NoPort));
        }
        if let Some(arrival) = arrival {
            if !is_unicast(seen.source) || self.broadcast_port(seen.source).is_some() {
                return Some(Fate::Drop(End::Unrouted));
            }
            if seen.hops <= 1 {
                return Some(Fate::Tell(End::Expired, Report::OutOfHops));
            }
            // An IPv4 router passes on none of these even on their own link
            // (RFC 3927 section 7).
            let is_other_link = (arrival != port) | is_v4(seen.source);
            if is_other_link & is_link_local(seen.destination) {
                return Some(Fate::Drop(End::Unrouted));
            }
            if is_other_link & is_link_local(seen.source) {
                return Some(match seen.source {
                    Address::V4(_) => Fate::Drop(End::Unrouted),
                    Address::V6(_) => Fate::Tell(End::Unrouted, Report::StaysOnLink),
                });
            }
        }
        if !used.link.supports_family(&address) {
            return Some(Fate::Tell(End::Unrouted, Report::NoRoute));
        }
        let mtu = used.mtu(address);
        if seen.octets.len() > mtu as usize {
            if !header::may_be_cut(seen.octets) {
                return Some(Fate::Tell(End::TooBig, Report::TooBig(mtu)));
            }
            if !cuts::have_offsets(seen.octets, mtu) {
                return Some(Fate::Drop(End::TooBig));
            }
        }
        None
    }

    /// The way of a packet from `from` to `to`, by the ports' addresses and
    /// networks and the routes. A link-local address is on the link that the
    /// packet, or the one it is about, came from.
    fn way(&self, from: Origin, is_made: bool, to: Address) -> Way {
        let here = match from {
            Origin::Port(_) if !is_made => Way::Hop(Hop::Host),
            _ => Way::Never,
        };
        if is_group(to) {
            return match self.route_for(to) {
                Some((port, route)) if !is_group_of_link(to) & is_group(route.cidr.address()) => {
                    out_of(port, to)
                }
                _ => here,
            };
        }
        if !is_unicast(to) {
            return Way::Never;
        }
        if owns(self.ports.all(), from, to) {
            return Way::Hop(Hop::Host);
        }
        if is_link_local(to) {
            return match from {
                Origin::Port(port) if is_made | !is_v4(to) => out_of(port, to),
                _ => Way::Never,
            };
        }
        let route = self.route_for(to);
        if let Some(network) = self.broadcast_port(to) {
            return match (route, from) {
                (Some((port, route)), _) if route.cidr.length() == 32 => out_of(port, to),
                (_, Origin::Port(port)) if port == network => here,
                _ => Way::Never,
            };
        }
        if let Some((port, length)) = self.network_for(to)
            && !matches!(route, Some((_, route)) if route.cidr.length() > length)
        {
            return out_of(port, to);
        }
        let Some((port, route)) = route else {
            return Way::NoRoute;
        };
        let via = route.via_router;
        if owns(self.ports.all(), Origin::Port(port), via) {
            return Way::Hop(Hop::Host);
        }
        out_of(port, via)
    }

    /// The route in force with the longest prefix that has `to`, the first of
    /// equals (RFC 1812 section 5.2.4.3).
    fn route_for(&self, to: Address) -> Option<(usize, Route)> {
        let routes = self.routes.all();
        match to {
            Address::V4(bytes) => self.route_for_v4(routes, to, u32::from_be_bytes(bytes)),
            Address::V6(bytes) => self.route_for_v6(routes, to, u128::from_be_bytes(bytes)),
        }
    }

    /// Longest-prefix lookup over the sorted IPv4 prefix slice `routes[..v4_end]`.
    fn route_for_v4(
        &self,
        routes: &[(usize, Route)],
        to: Address,
        addr: u32,
    ) -> Option<(usize, Route)> {
        let end = if self.index.v4_end <= routes.len() {
            self.index.v4_end
        } else {
            routes.len()
        };
        let mut lens = self.index.v4_lens & 0x1_ffff_ffff;
        while lens != 0 {
            let zeros = lens.leading_zeros();
            let len = (63 - zeros) as u8;
            lens &= !(1u64 << len);
            if let Some(found) = self.find_v4_at(routes, end, to, addr, len) {
                return Some(found);
            }
        }
        None
    }

    /// First index in `routes[..end]` whose IPv4 `(length, masked)` is not less
    /// than `(len, target)`.
    const fn lower_bound_v4(
        routes: &[(usize, Route)],
        end: usize,
        len: u8,
        mask: u32,
        target: u32,
    ) -> usize {
        let mut lo = 0usize;
        let mut hi = end;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if v4_key_lt(routes[mid].1.cidr, len, mask, target) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// First live IPv4 route on an active port matching `(len, addr & mask4(len))`.
    fn find_v4_at(
        &self,
        routes: &[(usize, Route)],
        end: usize,
        to: Address,
        addr: u32,
        len: u8,
    ) -> Option<(usize, Route)> {
        let mask = mask4(len);
        let target = addr & mask;
        let mut at = Self::lower_bound_v4(routes, end, len, mask, target);
        while at < end {
            let (port, route) = routes[at];
            if route.cidr.length() != len {
                return None;
            }
            if !v4_same_prefix(route.cidr, mask, target) {
                return None;
            }
            if self.leads_match(port, &route, to) {
                return Some((port, route));
            }
            at += 1;
        }
        None
    }

    /// Longest-prefix lookup over the sorted IPv6 prefix slice `routes[v4_end..]`.
    fn route_for_v6(
        &self,
        routes: &[(usize, Route)],
        to: Address,
        addr: u128,
    ) -> Option<(usize, Route)> {
        let start = if self.index.v4_end <= routes.len() {
            self.index.v4_end
        } else {
            routes.len()
        };
        if self.index.v6_len_128
            && let Some(found) = self.find_v6_at(routes, start, to, addr, 128)
        {
            return Some(found);
        }
        if let Some(found) =
            self.route_for_v6_band(routes, start, to, addr, self.index.v6_lens_hi, 64)
        {
            return Some(found);
        }
        self.route_for_v6_band(routes, start, to, addr, self.index.v6_lens_lo, 0)
    }

    /// Checks all IPv6 prefix lengths `base + bit` set in `lens`, highest first.
    fn route_for_v6_band(
        &self,
        routes: &[(usize, Route)],
        start: usize,
        to: Address,
        addr: u128,
        mut lens: u64,
        base: u8,
    ) -> Option<(usize, Route)> {
        while lens != 0 {
            let zeros = lens.leading_zeros();
            let bit = (63 - zeros) as u8;
            lens &= !(1u64 << bit);
            if let Some(found) = self.find_v6_at(routes, start, to, addr, base + bit) {
                return Some(found);
            }
        }
        None
    }

    /// First index in `routes[start..]` whose IPv6 `(length, masked)` is not
    /// less than `(len, target)`.
    const fn lower_bound_v6(
        routes: &[(usize, Route)],
        start: usize,
        len: u8,
        mask: u128,
        target: u128,
    ) -> usize {
        let mut lo = start;
        let mut hi = routes.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if v6_key_lt(routes[mid].1.cidr, len, mask, target) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// First live IPv6 route on an active port matching `(len, addr & mask6(len))`.
    fn find_v6_at(
        &self,
        routes: &[(usize, Route)],
        start: usize,
        to: Address,
        addr: u128,
        len: u8,
    ) -> Option<(usize, Route)> {
        let mask = mask6(len);
        let target = addr & mask;
        let mut at = Self::lower_bound_v6(routes, start, len, mask, target);
        while at < routes.len() {
            let (port, route) = routes[at];
            if route.cidr.length() != len {
                return None;
            }
            if !v6_same_prefix(route.cidr, mask, target) {
                return None;
            }
            if self.leads_match(port, &route, to) {
                return Some((port, route));
            }
            at += 1;
        }
        None
    }

    /// Whether `route`, whose prefix already contains `to`, is in force on an
    /// active `port` with a matching next-hop family.
    fn leads_match(&self, port: usize, route: &Route, to: Address) -> bool {
        same_family(route.via_router, to) && is_live(route, self.now) && self.port(port).is_some()
    }

    /// The port whose network has `to`, with the length of its prefix: the
    /// longest, and the first of equals.
    fn network_for(&self, to: Address) -> Option<(usize, u8)> {
        let ports = self.ports.all();
        let mut found = ports.len();
        let mut longest = 0;
        let mut port = 0;
        while port < ports.len() {
            let (has, length) = match interface::network_of(ports, port, to) {
                Some(length) => (true, length),
                None => (false, 0),
            };
            if has & ((found == ports.len()) | (length > longest)) {
                found = port;
                longest = length;
            }
            port += 1;
        }
        if found == ports.len() {
            return None;
        }
        Some((found, longest))
    }

    /// The port that has a network with the broadcast address `to`.
    fn broadcast_port(&self, to: Address) -> Option<usize> {
        let ports = self.ports.all();
        let mut port = 0;
        while port < ports.len() {
            if interface::broadcasts(ports, port, to) {
                return Some(port);
            }
            port += 1;
        }
        None
    }

    /// Whether the packet `seen`, which came in at `from`, may have come as
    /// a broadcast or multicast of the link: only one for a group or a
    /// broadcast address does (RFC 1812 section 5.3.4).
    pub fn is_for_many(&self, seen: &Seen<'_>) -> bool {
        is_group(seen.destination) || self.broadcast_port(seen.destination).is_some()
    }

    /// Whether an ICMP error may be sent about the packet `seen`.
    pub fn may_be_told(&self, seen: &Seen<'_>) -> bool {
        header::may_be_told(seen)
            && self.broadcast_port(seen.source).is_none()
            && self.broadcast_port(seen.destination).is_none()
    }

    /// The better first hop of the sender of `seen`, which came in at `from`
    /// and goes to `hop`: it leaves by the port it came in at, and its sender
    /// and that hop are on one network there (RFC 1812 section 5.2.7.2, RFC
    /// 4861 section 8.2).
    pub fn better_hop(&self, from: Origin, seen: &Seen<'_>, hop: Hop) -> Option<Neighbor> {
        let (Origin::Port(arrival), Hop::Port { port, address }) = (from, hop) else {
            return None;
        };
        if (arrival != port) || owns(self.ports.all(), from, seen.source) {
            return None;
        }
        let Some(used) = self.port(port) else {
            return None;
        };
        let is_better = match address {
            Address::V4(_) => {
                used.is_shared(seen.source, address)
                    && !options::has_route(header::header4(seen.octets))
            }
            // The target is a router's link-local address or the destination
            // itself.
            Address::V6(_) => {
                used.network_of(seen.source).is_some()
                    && used.link_local().is_some()
                    && (is_link_local(address) || same(address, seen.destination))
            }
        };
        if is_better && used.link.hardware_addr().is_some() {
            Some(used.neighbor(address))
        } else {
            None
        }
    }

    /// Writes the ICMP message `report` about the packet `seen` from `from`
    /// to its source into `out`, and gives its length, at most `most`; `None`
    /// when none may go. The rate of these is limited for each origin (RFC 1812
    /// section 4.3.2.8, RFC 4443 section 2.4 (f)).
    pub fn report(
        &mut self,
        from: Origin,
        seen: &Seen<'_>,
        report: Report,
        most: usize,
        out: &mut Buffer,
    ) -> Option<usize> {
        if !self.may_be_told(seen) {
            return None;
        }
        let Way::Hop(hop) = self.way(from, true, seen.source) else {
            return None;
        };
        let Some(source) = self.teller(from, hop, seen.source, report) else {
            return None;
        };
        let mtu = self.mtu_by(hop, most);
        if !self.may_tell(from) {
            return None;
        }
        self.identification = self.identification.wrapping_add(1);
        let ends = (source, seen.source);
        match message::write(seen.octets, report, ends, mtu, self.identification, out) {
            Some(len) if len <= most => Some(len),
            _ => None,
        }
    }

    /// The address the message `report` to `to`, which leaves by `hop`, comes
    /// from.
    fn teller(&self, from: Origin, hop: Hop, to: Address, report: Report) -> Option<Address> {
        match report {
            Report::Redirect(Neighbor {
                address: Address::V6(_),
                ..
            }) => self.redirect_source(from),
            _ => self.source_towards(hop, to),
        }
    }

    /// The largest packet that goes to `hop`, of those up to `most`.
    fn mtu_by(&self, hop: Hop, most: usize) -> usize {
        if let Hop::Port { port, address } = hop
            && let Some(used) = self.port(port)
        {
            return most.min(used.mtu(address) as usize);
        }
        most
    }

    /// Whether the rate of messages about packets from `from` allows one now,
    /// which then counts.
    fn may_tell(&mut self, from: Origin) -> bool {
        let now = self.now_ms();
        match from {
            Origin::Host => self.limit.take(now),
            Origin::Port(port) => match self.port_mut(port) {
                Some(used) => used.limit.take(now),
                None => false,
            },
        }
    }

    /// The link-local address of the port `from`.
    fn redirect_source(&self, from: Origin) -> Option<Address> {
        match from {
            Origin::Port(port) => match self.port(port) {
                Some(used) => used.link_local(),
                None => None,
            },
            Origin::Host => None,
        }
    }

    /// The port the default route leaves by.
    pub fn default_port(&self) -> Option<&Used<D>> {
        let route = match self.route_for(Address::v4(0)) {
            None => self.route_for(Address::v6(0)),
            some => some,
        };
        match route {
            Some((port, _)) => self.port(port),
            None => None,
        }
    }

    /// The address a message to `to` by `hop` comes from: the leaving port's,
    /// or the first the router has (RFC 1812 section 4.3.2.4).
    pub fn source_towards(&self, hop: Hop, to: Address) -> Option<Address> {
        let ports = self.ports.all();
        if let Hop::Port { port, .. } = hop {
            let source = interface::source_for(ports, port, to);
            if source.is_some() {
                return source;
            }
        }
        let mut port = 0;
        while port < ports.len() {
            let source = interface::source_for(ports, port, to);
            if source.is_some() {
                return source;
            }
            port += 1;
        }
        None
    }

    /// Writes into the IPv4 `header`, of a packet from `from` that leaves by
    /// `hop`, what its options ask of a router.
    pub fn write_options(&self, header: &mut [u8], from: Origin, hop: Hop) {
        let Hop::Port { address, .. } = hop else {
            return;
        };
        let Some(Address::V4(me)) = self.source_towards(hop, address) else {
            return;
        };
        let ports = self.ports.all();
        // The router has no time of day, so the time is not a standard one,
        // which the high-order bit says (RFC 791 section 3.1).
        let clock = (self.now_ms() as u32) | 0x8000_0000;
        options::record(header, ports, from, me, clock);
        options::follow_route(header, ports, from, me);
    }
}

/// Where the source route of the packet `p` from `from` leads, whose
/// destination is one of the router's addresses.
fn next_stop<D>(ports: &[Port<D>], from: Origin, p: &[u8]) -> Address {
    let mut copy = [0; LONGEST];
    let header = header::header4(p);
    copy[..header.len()].copy_from_slice(header);
    options::follow_route(&mut copy[..header.len()], ports, from, [0; 4]);
    Address::V4([copy[16], copy[17], copy[18], copy[19]])
}

/// Whether `cidr` orders strictly before IPv4 key `(len, target)` under `mask`.
const fn v4_key_lt(cidr: Cidr, len: u8, mask: u32, target: u32) -> bool {
    let rlen = cidr.length();
    if rlen == len {
        match cidr.address() {
            Address::V4(b) => (u32::from_be_bytes(b) & mask) < target,
            Address::V6(_) => false,
        }
    } else {
        rlen < len
    }
}

/// Whether `cidr` is an IPv4 prefix whose masked address equals `target`.
const fn v4_same_prefix(cidr: Cidr, mask: u32, target: u32) -> bool {
    match cidr.address() {
        Address::V4(b) => (u32::from_be_bytes(b) & mask) == target,
        Address::V6(_) => false,
    }
}

/// Whether `cidr` orders strictly before IPv6 key `(len, target)` under `mask`.
const fn v6_key_lt(cidr: Cidr, len: u8, mask: u128, target: u128) -> bool {
    let rlen = cidr.length();
    if rlen == len {
        match cidr.address() {
            Address::V6(b) => (u128::from_be_bytes(b) & mask) < target,
            Address::V4(_) => true,
        }
    } else {
        rlen < len
    }
}

/// Whether `cidr` is an IPv6 prefix whose masked address equals `target`.
const fn v6_same_prefix(cidr: Cidr, mask: u128, target: u128) -> bool {
    match cidr.address() {
        Address::V6(b) => (u128::from_be_bytes(b) & mask) == target,
        Address::V4(_) => false,
    }
}
