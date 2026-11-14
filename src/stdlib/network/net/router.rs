//! [`Router`]: forwards each packet out of the plug whose prefix best
//! matches its destination.

use std::cmp::Reverse;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use fictionet::Packet;
use fictionet::stdlib::layer::Budget;
use fictionet::stdlib::network::{icmp, ip};
use fictionet::time::Instant;
use fictionet_buf::{Fork, Table};

use super::super::route::Prefix;
use super::{Element, Ending, Out, Plug, Role, Room};

/// A router: an element that sends each packet out of the plug whose
/// route's prefix best matches the packet's destination, or out of its
/// fallback when none does. A packet with no route and no fallback, or
/// that is neither IPv4 nor IPv6, is dropped. A packet whose best route
/// is the plug it came in at goes back out of it, as on a real router.
///
/// Its plugs join it in [`Role::Route`] and [`Role::Fallback`]. A route
/// for a prefix routed already moves the prefix to the new plug, and a
/// plug left with no prefix is unplugged, which closes its end. A plug
/// may join in a route with no prefix yet, as a real router takes an
/// interface before any route points at it: it carries what comes in at
/// it, and gets packets once a later route for it gives it prefixes. A
/// plug whose end closes loses its routes.
///
/// It lowers each packet's TTL or hop limit by one, and changes nothing
/// else (the IPv4 header checksum follows the TTL). A packet that arrives
/// with a TTL or hop limit of 0 or 1 is dropped, so a loop of routes
/// cannot carry it forever. Once the router has an
/// [address](Router::address) of the packet's family, it also answers the
/// sender with an ICMP "time exceeded", which is what `traceroute` reads.
/// Packets to or from the router's own addresses keep their TTL. A router
/// made with [`keep_ttl`](Router::keep_ttl) changes no packet.
pub struct Router {
    /// Each routed prefix, and the plug it goes out of.
    routes: Table<Prefix, Plug>,
    /// Each plug's prefixes.
    by_plug: Table<Plug, Vec<Prefix>>,
    /// How many routes have each family (IPv4 or not) and length, so a
    /// lookup tries only the lengths in use, longest first.
    lengths: Table<(bool, Reverse<u8>), usize>,
    fallback: Option<Plug>,
    v4: Option<Ipv4Addr>,
    v6: Option<Ipv6Addr>,
    keep_ttl: bool,
    /// What a forwarded packet is charged to when its TTL changes and
    /// another holder shares its bytes: the router keeps nothing, so
    /// nothing limits it.
    budget: Budget,
}

impl Default for Router {
    fn default() -> Router {
        Router::new()
    }
}

impl Router {
    /// A router with no routes and no address.
    pub fn new() -> Router {
        Router {
            routes: Table::default(),
            by_plug: Table::default(),
            lengths: Table::default(),
            fallback: None,
            v4: None,
            v6: None,
            keep_ttl: false,
            budget: Budget::unlimited(),
        }
    }

    /// The router with an address of `addr`'s family, replacing the one it
    /// had. Its ICMP "time exceeded" answers come from it, and packets to
    /// or from it keep their TTL. It does not change delivery: a packet
    /// for it still takes its best route.
    pub fn address(mut self, addr: IpAddr) -> Router {
        match addr {
            IpAddr::V4(a) => self.v4 = Some(a),
            IpAddr::V6(a) => self.v6 = Some(a),
        }
        self
    }

    /// The router made private, invisible to the packets it forwards: it
    /// leaves their TTL and hop limit as they are. A network that should
    /// look like one hop uses this. Such a router can carry a packet
    /// around a loop of routes forever, so use it only where every way
    /// back to it passes something that lowers the TTL itself.
    pub fn keep_ttl(mut self) -> Router {
        self.keep_ttl = true;
        self
    }

    /// The plug that packets for `dst` go out of: its best route's, or the
    /// fallback.
    pub fn best(&self, dst: IpAddr) -> Option<Plug> {
        let v4 = dst.is_ipv4();
        self.lengths
            .range((v4, Reverse(u8::MAX))..=(v4, Reverse(0)))
            .find_map(|(&(_, Reverse(len)), _)| {
                self.routes
                    .get(&Prefix { addr: dst, len }.canonical())
                    .copied()
            })
            .or(self.fallback)
    }

    /// Whether `addr` is one of the router's own.
    fn is_own(&self, addr: IpAddr) -> bool {
        match addr {
            IpAddr::V4(a) => self.v4 == Some(a),
            IpAddr::V6(a) => self.v6 == Some(a),
        }
    }

    /// Routes `prefix` out of `plug`, and returns the plug it went out of
    /// before, if another.
    fn insert(&mut self, prefix: Prefix, plug: Plug) -> Option<Plug> {
        let old = self.unroute(prefix);
        self.routes.insert(prefix, plug);
        match self.by_plug.get_mut(&plug) {
            Some(prefixes) => prefixes.push(prefix),
            None => {
                self.by_plug.insert(plug, vec![prefix]);
            }
        }
        let key = (prefix.addr.is_ipv4(), Reverse(prefix.len));
        let n = self.lengths.get(&key).copied().unwrap_or(0);
        self.lengths.insert(key, n + 1);
        old.filter(|&old| old != plug)
    }

    /// Drops the route for `prefix`, and returns the plug it went out of.
    fn unroute(&mut self, prefix: Prefix) -> Option<Plug> {
        let plug = self.routes.remove(&prefix)?;
        if let Some(prefixes) = self.by_plug.get_mut(&plug) {
            prefixes.retain(|p| *p != prefix);
            if prefixes.is_empty() {
                self.by_plug.remove(&plug);
            }
        }
        let key = (prefix.addr.is_ipv4(), Reverse(prefix.len));
        match self.lengths.get(&key).copied() {
            Some(1) => {
                self.lengths.remove(&key);
            }
            Some(n) => {
                self.lengths.insert(key, n - 1);
            }
            None => {}
        }
        Some(plug)
    }

    /// Answers a packet whose TTL or hop limit ran out with ICMP "time
    /// exceeded", sent toward its source, when the router has an address
    /// of its family.
    fn expired(&self, packet: &Packet, out: &mut Out) {
        let from = match ip::version(packet) {
            Some(4) => self.v4.map(IpAddr::V4),
            _ => self.v6.map(IpAddr::V6),
        };
        if let Some(answer) = from.and_then(|from| icmp::time_exceeded(packet, from))
            && let Some(src) = ip::source(packet)
            && let Some(plug) = self.best(src)
        {
            out.send(plug, answer);
        }
    }
}

impl Element for Router {
    fn forward(
        &mut self,
        _: Instant,
        _: Plug,
        mut packet: Packet,
        _: &mut Room<'_>,
        out: &mut Out,
    ) {
        let Some(dst) = ip::destination(&packet) else {
            return;
        };
        if !self.keep_ttl
            && !self.is_own(dst)
            && !ip::source(&packet).is_some_and(|src| self.is_own(src))
            && packet.header_mut(&self.budget).map(ip::hop) == Some(ip::Hop::Expired)
        {
            self.expired(&packet, out);
            return;
        }
        if let Some(plug) = self.best(dst) {
            out.send(plug, packet);
        }
    }

    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool {
        match role {
            Role::Route(prefixes) => {
                let mut prefixes: Vec<Prefix> =
                    prefixes.into_iter().map(Prefix::canonical).collect();
                prefixes.sort_unstable();
                prefixes.dedup();
                for prefix in prefixes {
                    if let Some(old) = self.insert(prefix, plug)
                        && self.by_plug.get(&old).is_none()
                        && self.fallback != Some(old)
                    {
                        out.unplug(old);
                    }
                }
                true
            }
            Role::Fallback => {
                if let Some(old) = self.fallback.replace(plug)
                    && self.by_plug.get(&old).is_none()
                {
                    out.unplug(old);
                }
                true
            }
            Role::Member(_) | Role::Gateway | Role::Attachment => false,
        }
    }

    fn closed(&mut self, _: Instant, plug: Plug, _: &Ending) {
        if let Some(prefixes) = self.by_plug.get(&plug).cloned() {
            for prefix in prefixes {
                self.unroute(prefix);
            }
        }
        if self.fallback == Some(plug) {
            self.fallback = None;
        }
    }
}

/// A fork routes the same way, with a budget of its own.
impl Fork for Router {
    fn fork(&self) -> Router {
        Router {
            routes: self.routes.fork(),
            by_plug: self.by_plug.fork(),
            lengths: self.lengths.fork(),
            fallback: self.fallback,
            v4: self.v4,
            v6: self.v6,
            keep_ttl: self.keep_ttl,
            budget: Budget::unlimited(),
        }
    }
}
