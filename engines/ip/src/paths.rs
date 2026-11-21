//! Routes, failed gateways and Path MTU estimates: the route cache (RFC
//! 1122 3.3.1.2), dead gateway detection (RFC 1122 3.3.1.4), Redirects (RFC
//! 1122 3.2.2.2), Path MTU Discovery (RFC 1191 3, 5, 6; RFC 8201 4, 5) and
//! the queries GET_MAXSIZES and GET_SRCADDR (RFC 1122 3.4).
//!
//! A route is found through a hash index on its destination, a path
//! through one on its source, destination and TOS, so a lookup costs the
//! same however many there are. A full cache gives up its least recently
//! changed entry. The paths whose estimates age are kept in the order of
//! their next aging notice, so the clock reads only the first.

use fictionet_core::net::Address;
use fictionet_core::pool::Packets;
use fictionet_interface_datagrams::{PathNotice, Reply, Up};
use fictionet_interface_packets::{Confirm, DeliveryProblem, FromIp, LinkFailure};

use crate::engine::{
    Ip, Memory, PathMtu, Route, address_words, max_message6, passed, path_on, path_words, route_on,
    route_tos,
};
use crate::receive::quoted_upper;
use crate::table::END;
use crate::walk6::payload_length6;
use crate::wire::{be16, be32, be128, byte_at};

/// The octets of an IPv4 packet a quote can cover and the history keeps
/// (RFC 1812 4.3.2.3: 576 less two headers).
const QUOTE_ROOM4: usize = 548;

/// The octets of an IPv6 packet a quote can cover (RFC 4443 2.4(c): 1280
/// less two headers).
const QUOTE_ROOM6: usize = 1232;

/// The hash words of a route's destination: a destination's routes, one
/// per TOS, share a bucket.
const fn destination_words(destination: &Address) -> [u64; 4] {
    let (a, b) = address_words(destination);
    [a, b, 0x52, 0]
}

/// RFC 1191 5: the plateau below both the current estimate and the quoted
/// datagram's size, for a report from a router that names no MTU. With the
/// quote's Total Length at least the estimate, the router's Total Length is
/// taken to include the header.
fn legacy_mtu(current: u64, total: u64, header: u64) -> u64 {
    let corrected = if current <= total {
        if total > header { total - header } else { 0 }
    } else {
        total
    };
    let bound = if current < corrected {
        current
    } else {
        corrected
    };
    let plateaus = [
        65535u64, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68,
    ];
    let mut i = 0;
    let mut found = 68;
    let mut done = false;
    while i < 11 {
        if !done & (plateaus[i] < bound) {
            found = plateaus[i];
            done = true;
        }
        i += 1;
    }
    found
}

/// Whether `address` is one of the addresses of a source route in the
/// options of the kept IPv4 packet `p`.
fn routed_via(p: &[u8], address: u32) -> bool {
    let ihl = (byte_at(p, 0) & 15) as usize * 4;
    let mut at = 20;
    let mut found = false;
    while at < ihl {
        let kind = byte_at(p, at);
        if kind == 0 {
            at = ihl;
        } else if kind == 1 {
            at += 1;
        } else {
            let len = byte_at(p, at + 1) as usize;
            if (kind == 131) | (kind == 137) {
                let count = if len >= 3 { (len - 3) / 4 } else { 0 };
                let mut k = 0;
                while k < count {
                    found |= be32(p, at + 3 + 4 * k) == address;
                    k += 1;
                }
            }
            at = if len < 2 { ihl } else { at + len };
        }
    }
    found
}

/// Whether the quoted IPv4 header `quote` names the kept sent packet `p`
/// (RFC 1191 6.3; RFC 8201 4): Version 4, the source, the destination (or an
/// address of its source route), the protocol, the Identification unless
/// `p` had Don't Fragment set, and every quoted data octet the history
/// holds equal to `p`'s.
fn quote_matches4(quote: &[u8], p: &[u8]) -> bool {
    let q = if quote.len() > QUOTE_ROOM4 {
        &quote[..QUOTE_ROOM4]
    } else {
        quote
    };
    let ihl = (byte_at(q, 0) & 15) as usize * 4;
    if (q.len() < 20) | (ihl < 20) | (ihl > q.len()) | (p.len() < 20) {
        return false;
    }
    if (byte_at(q, 0) >> 4 != 4) | (byte_at(p, 0) >> 4 != 4) {
        return false;
    }
    if be32(q, 12) != be32(p, 12) {
        return false;
    }
    let destination = be32(q, 16);
    if (destination != be32(p, 16)) && !routed_via(p, destination) {
        return false;
    }
    if byte_at(q, 9) != byte_at(p, 9) {
        return false;
    }
    let df = byte_at(p, 6) & 0x40 != 0;
    if !df & ((byte_at(q, 4) != byte_at(p, 4)) | (byte_at(q, 5) != byte_at(p, 5))) {
        return false;
    }
    let sent_ihl = (byte_at(p, 0) & 15) as usize * 4;
    let total = be16(p, 2) as usize;
    let end = if total < p.len() { total } else { p.len() };
    let available = if end > sent_ihl { end - sent_ihl } else { 0 };
    let quoted = q.len() - ihl;
    if quoted > available {
        return false;
    }
    let mut k = 0;
    let mut same = true;
    while k < quoted {
        same &= q[ihl + k] == byte_at(p, sent_ihl + k);
        k += 1;
    }
    same
}

/// Whether the quote `q` holds a whole IPv4 header: 20 octets or more,
/// Version 4, and an Internet Header Length of at least 5 words that fits.
pub(crate) fn quoted_header4(q: &[u8]) -> bool {
    let ihl = (byte_at(q, 0) & 15) as usize * 4;
    (q.len() >= 20) & (byte_at(q, 0) >> 4 == 4) & (ihl >= 20) & (ihl <= q.len())
}

/// The upper-layer protocol and offset of a quoted IPv6 packet.
fn quoted_protocol6(x: &[u8]) -> Option<(u8, usize)> {
    if x.len() < 40 {
        return None;
    }
    if x[0] >> 4 != 6 {
        return None;
    }
    quoted_upper(x, x[6], 40)
}

/// `q` from `from` equals `sent` from `start` over the octets `q` has
/// there, which `sent` must hold.
fn same_after(q: &[u8], from: usize, sent: &[u8], start: usize) -> bool {
    let wanted = if from < q.len() { q.len() - from } else { 0 };
    let available = if start < sent.len() {
        sent.len() - start
    } else {
        0
    };
    if available < wanted {
        return false;
    }
    let mut k = 0;
    let mut same = true;
    while k < wanted {
        same &= q[from + k] == sent[start + k];
        k += 1;
    }
    same
}

/// Whether the quoted IPv6 packet `q`, cut to the octets the history keeps,
/// names the kept sent octets `sent` (RFC 8201 4): Version 6, the
/// addresses, the Payload Length, the Next Header and the quoted
/// upper-layer octets.
fn quote_matches6(quote: &[u8], sent: &[u8]) -> bool {
    let q = if quote.len() > QUOTE_ROOM6 {
        &quote[..QUOTE_ROOM6]
    } else {
        quote
    };
    if (q.len() < 40) | (sent.len() < 40) {
        return false;
    }
    if (q[0] >> 4 != 6) | (sent[0] >> 4 != 6) {
        return false;
    }
    let mut k = 8;
    let mut same = true;
    while k < 40 {
        same &= q[k] == sent[k];
        k += 1;
    }
    if !same {
        return false;
    }
    if q[6] != sent[6] {
        return false;
    }
    if payload_length6(q) != payload_length6(sent) {
        return false;
    }
    let Some(quoted) = quoted_protocol6(q) else {
        return true;
    };
    let Some(original) = quoted_protocol6(sent) else {
        return true;
    };
    if quoted.0 != original.0 {
        return false;
    }
    same_after(q, quoted.1, sent, original.1)
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Ip<P, M> {
    // -----------------------------------------------------------------
    // Routes.

    /// The row of the route for `destination` and `tos`, or `END`.
    fn route_row(&self, destination: &Address, tos: u8) -> usize {
        if self.routes.len() == 0 {
            return END;
        }
        let hash = self.hash(destination_words(destination));
        let mut row = self.route_index.first(hash);
        while row != END {
            if let Some(r) = self.routes.get(row) {
                if route_on(r, destination, tos) {
                    return row;
                }
            }
            row = self.routes.bucket_next(row);
        }
        END
    }

    /// The gateway the route cache holds for a destination.
    pub(crate) fn route(&self, destination: &Address, tos: u8) -> Option<Address> {
        match self.routes.copied(self.route_row(destination, tos)) {
            Some(r) => Some(r.gateway),
            None => None,
        }
    }

    /// Takes the route in row `row` out of the cache.
    fn drop_route(&mut self, row: usize) {
        let hash = match self.routes.copied(row) {
            Some(r) => self.hash(destination_words(&r.destination)),
            None => return,
        };
        self.route_index.drop_row(&mut self.routes, hash, row);
        let mut chain = self.route_chain;
        let _ = self.routes.remove(&mut chain, row);
        self.route_chain = chain;
    }

    /// Adds the route a next hop chose, if any; a full cache first gives
    /// up its least recently changed route.
    pub(crate) fn add_route(&mut self, added: Option<Route>) {
        let Some(r) = added else {
            return;
        };
        if self.routes.is_full() {
            let oldest = self.route_chain.head;
            self.drop_route(oldest);
        }
        let hash = self.hash(destination_words(&r.destination));
        let mut chain = self.route_chain;
        let pushed = self.routes.push_back(&mut chain, r);
        self.route_chain = chain;
        if let Ok(row) = pushed {
            self.route_index.add(&mut self.routes, hash, row);
        }
    }

    /// The route in row `row` goes through `gateway` from now on, and its
    /// paths lose their pending probes (RFC 8201 5.2: the path may have
    /// changed).
    fn move_route(&mut self, row: usize, gateway: Address) {
        let r = match self.routes.get_mut(row) {
            Some(r) => {
                r.gateway = gateway;
                *r
            }
            None => return,
        };
        let mut chain = self.route_chain;
        self.routes.move_to_back(&mut chain, row);
        self.route_chain = chain;
        self.clear_probes(&r);
    }

    // -----------------------------------------------------------------
    // Failed gateways (RFC 1122 3.3.1.4).

    fn failed_row(&self, g: &Address) -> usize {
        let mut row = self.failed_chain.head;
        while row != END {
            if let Some(f) = self.failed.get(row) {
                if f.same(g) {
                    return row;
                }
            }
            row = self.failed.next(row);
        }
        END
    }

    pub(crate) fn failed_gateway(&self, g: &Address) -> bool {
        self.failed_row(g) != END
    }

    /// Removes the failed mark on `g`.
    fn unfail(&mut self, g: &Address) {
        let row = self.failed_row(g);
        let mut chain = self.failed_chain;
        let _ = self.failed.remove(&mut chain, row);
        self.failed_chain = chain;
    }

    /// The first default gateway of the family other than `g`; with
    /// `working`, only one not judged failed.
    fn other_gateway(&self, ipv6: bool, g: &Address, working: bool) -> Option<Address> {
        let n = self.config.gateway_count(ipv6);
        let mut i = 0;
        while i < n {
            let c = self.config.gateway(ipv6, i);
            if !c.same(g) & (!working | !self.failed_gateway(&c)) {
                return Some(c);
            }
            i += 1;
        }
        None
    }

    /// Whether every default gateway of the family other than `g` is judged
    /// failed.
    fn others_failed(&self, ipv6: bool, g: &Address) -> bool {
        let n = self.config.gateway_count(ipv6);
        let mut i = 0;
        while i < n {
            let c = self.config.gateway(ipv6, i);
            if !c.same(g) & !self.failed_gateway(&c) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// The gateway a route through the failed `g` moves to: one not judged
    /// failed, else, when all have failed, any other.
    fn replacement(&self, ipv6: bool, g: &Address) -> Option<Address> {
        match self.other_gateway(ipv6, g, true) {
            Some(c) => Some(c),
            None => {
                if self.others_failed(ipv6, g) {
                    self.other_gateway(ipv6, g, false)
                } else {
                    None
                }
            }
        }
    }

    /// Gateway `g` failed (RFC 1122 3.3.1.4): mark it, and move every route
    /// through it to another usable default. A full table of marks gives up
    /// its oldest. The move walks the routes once: a gateway fails rarely,
    /// and each route it carried must change.
    fn gateway_failed(&mut self, g: Address) {
        let next = self.replacement(g.is_v6(), &g);
        if !self.failed_gateway(&g) {
            if self.failed.is_full() {
                let mut chain = self.failed_chain;
                let oldest = chain.head;
                let _ = self.failed.remove(&mut chain, oldest);
                self.failed_chain = chain;
            }
            let mut chain = self.failed_chain;
            let _ = self.failed.push_back(&mut chain, g);
            self.failed_chain = chain;
        }
        let Some(n) = next else {
            return;
        };
        let mut row = self.route_chain.head;
        let mut left = self.route_chain.len;
        while left > 0 {
            let after = self.routes.next(row);
            let through = match self.routes.copied(row) {
                Some(r) => r.gateway.same(&g),
                None => false,
            };
            if through {
                self.move_route(row, n);
            }
            row = after;
            left -= 1;
        }
    }

    /// RFC 1122 3.4 ADVISE_DELIVPROB. Positive advice clears the failed
    /// mark of the route's gateway and, for IPv6, confirms the neighbor
    /// reachable (RFC 4861 7.3.1); negative advice judges the gateway failed
    /// and tells the link delivery to it is failing (RFC 1122 2.3.2.1).
    pub(crate) fn advise(&mut self, positive: bool, remote: &Address, tos: u8) {
        let hop = match self.next_hop(remote, remote, tos) {
            Some(hop) => hop.next,
            None => return,
        };
        let routed = self.route(remote, tos);
        if positive {
            if let Some(g) = routed {
                self.unfail(&g);
            }
            if let Address::V6(n) = hop {
                self.hand_down(FromIp::Confirm(Confirm { neighbor: n }));
            }
            return;
        }
        self.hand_down(FromIp::Problem(DeliveryProblem { neighbor: hop }));
        if let Some(g) = routed {
            self.gateway_failed(g);
        }
    }

    /// A transmission failed through `failure.next_hop`: when that is the
    /// destination's current gateway, it is judged failed.
    pub(crate) fn link_failure(&mut self, failure: &LinkFailure) {
        if let Some(g) = self.route(&failure.destination, failure.tos) {
            if g.same(&failure.next_hop) {
                self.gateway_failed(g);
            }
        }
    }

    /// RFC 1122 3.2.2.2 and RFC 4861 8.3: a valid Redirect moves the routes
    /// through `sender` for `destination` to `gateway`; an invalid one is
    /// silently discarded. A Redirect from a gateway clears its failed mark.
    pub(crate) fn redirect(
        &mut self,
        sender: Address,
        destination: Address,
        tos: Option<u8>,
        gateway: Address,
    ) {
        if gateway.is_v6() != destination.is_v6() {
            return;
        }
        if !self.config.redirect_on_net(&sender, &gateway) {
            return;
        }
        let hash = self.hash(destination_words(&destination));
        let mut named = false;
        let mut row = self.route_index.first(hash);
        while row != END {
            let after = self.routes.bucket_next(row);
            let hit = match self.routes.copied(row) {
                Some(r) => {
                    let on = match tos {
                        Some(t) => route_on(&r, &destination, t),
                        None => r.destination.same(&destination),
                    };
                    on & r.gateway.same(&sender)
                }
                None => false,
            };
            if hit {
                named = true;
                if let Some(r) = self.routes.get(row) {
                    if !r.gateway.same(&gateway) {
                        self.move_route(row, gateway);
                    }
                }
            }
            row = after;
        }
        if named {
            self.unfail(&sender);
        }
    }

    // -----------------------------------------------------------------
    // Paths.

    /// The row of the path entry for the triple, or `END`.
    fn path_row(&self, source: &Address, destination: &Address, tos: u8) -> usize {
        if self.paths.len() == 0 {
            return END;
        }
        let key_tos = route_tos(destination.is_v6(), tos);
        let hash = self.hash(path_words(source, destination, key_tos));
        let mut row = self.path_index.first(hash);
        while row != END {
            if let Some(e) = self.paths.get(row) {
                if path_on(e, source, destination, tos) {
                    return row;
                }
            }
            row = self.paths.bucket_next(row);
        }
        END
    }

    /// The Path MTU estimate held for a path.
    pub(crate) fn known_mtu(
        &self,
        source: &Address,
        destination: &Address,
        tos: u8,
    ) -> Option<u32> {
        match self.paths.copied(self.path_row(source, destination, tos)) {
            Some(e) => Some(e.mtu),
            None => None,
        }
    }

    /// EMTU_S for IPv4 (RFC 1122 3.3.3; RFC 1191 3).
    pub(crate) fn emtu_s4(&self, source: u32, destination: u32, tos: u8) -> u64 {
        match self.known_mtu(&Address::V4(source), &Address::V4(destination), tos) {
            Some(v) => v as u64,
            None => {
                let first = self.config.discover4 | self.config.connected4(source, destination);
                if first | (self.config.mtu4 < 576) {
                    self.config.mtu4 as u64
                } else {
                    576
                }
            }
        }
    }

    /// EMTU_S for IPv6. RFC 8201 1: "Nodes not implementing Path MTU
    /// Discovery must use the IPv6 minimum link MTU ... as the maximum
    /// packet size", whatever the destination.
    pub(crate) fn emtu_s6(&self, source: u128, destination: u128) -> u64 {
        match self.known_mtu(&Address::V6(source), &Address::V6(destination), 0) {
            Some(v) => v as u64,
            None => {
                if self.config.discover6 {
                    self.config.mtu6 as u64
                } else {
                    1280
                }
            }
        }
    }

    /// When the estimate `e` next sends an aging notice (RFC 1191 6.3; RFC
    /// 8201 5.3), at the clock `now`: none when it does not age.
    fn ages_at(&self, e: &PathMtu, now: u64) -> Option<u64> {
        let Some(age) = self.config.pmtu_age else {
            return None;
        };
        let ipv6 = e.destination.is_v6();
        let enabled = if ipv6 {
            self.config.discover6
        } else {
            self.config.discover4
        };
        let first = if ipv6 {
            self.config.mtu6
        } else {
            self.config.mtu4
        };
        if !enabled | (e.mtu >= first) {
            return None;
        }
        let probe = self.config.probe_interval as u64;
        let floor = if probe > 300000 { probe } else { 300000 };
        let interval = if age as u64 > floor {
            age as u64
        } else {
            floor
        };
        let base = latest(e.last_error, e.last_increase, e.last_probe);
        let periods = if now > base {
            (now - base) / interval + 1
        } else {
            1
        };
        if periods > u64::MAX / interval {
            return None;
        }
        let span = periods * interval;
        if span > u64::MAX - base {
            None
        } else {
            Some(base + span)
        }
    }

    /// Puts `entry` in the path table, in row `row` when it holds the path,
    /// else in a new row (a full table gives up the first path that does
    /// not age, else the first that does), with its next aging time worked
    /// out. It goes last in its chain: every change of an estimate sets one
    /// of its times to now, so the aging paths stay in the order of their
    /// next notice.
    fn put_path(&mut self, row: usize, entry: PathMtu) {
        let mut e = entry;
        e.ages_at = self.ages_at(&e, self.now);
        let ages = e.ages_at.is_some();
        let hash = self.hash(path_words(&e.source, &e.destination, e.tos));
        let aged = match self.paths.copied(row) {
            Some(held) => Some(held.ages_at.is_some()),
            None => None,
        };
        if let Some(was) = aged {
            if let Some(held) = self.paths.get_mut(row) {
                *held = e;
            }
            let mut from = if was {
                self.path_chain
            } else {
                self.still_chain
            };
            if was == ages {
                self.paths.move_to_back(&mut from, row);
                if was {
                    self.path_chain = from;
                } else {
                    self.still_chain = from;
                }
                return;
            }
            let mut to = if ages {
                self.path_chain
            } else {
                self.still_chain
            };
            self.paths.relink(&mut from, &mut to, row);
            if was {
                self.path_chain = from;
                self.still_chain = to;
            } else {
                self.still_chain = from;
                self.path_chain = to;
            }
            return;
        }
        if self.paths.is_full() {
            let still = self.still_chain.len != 0;
            let first = if still {
                self.still_chain.head
            } else {
                self.path_chain.head
            };
            let old = match self.paths.copied(first) {
                Some(old) => self.hash(path_words(&old.source, &old.destination, old.tos)),
                None => 0,
            };
            self.path_index.drop_row(&mut self.paths, old, first);
            let mut chain = if still {
                self.still_chain
            } else {
                self.path_chain
            };
            let _ = self.paths.remove(&mut chain, first);
            if still {
                self.still_chain = chain;
            } else {
                self.path_chain = chain;
            }
        }
        let mut chain = if ages {
            self.path_chain
        } else {
            self.still_chain
        };
        let pushed = self.paths.push_back(&mut chain, e);
        if ages {
            self.path_chain = chain;
        } else {
            self.still_chain = chain;
        }
        if let Ok(new) = pushed {
            self.path_index.add(&mut self.paths, hash, new);
        }
    }

    /// The entry for the triple: the one held, or a new one at the
    /// first-hop MTU, its notices to `protocol`.
    fn path_entry(
        &self,
        row: usize,
        source: Address,
        destination: Address,
        tos: u8,
        protocol: u8,
    ) -> PathMtu {
        match self.paths.copied(row) {
            Some(e) => e,
            None => PathMtu {
                source,
                destination,
                tos: route_tos(destination.is_v6(), tos),
                mtu: if destination.is_v6() {
                    self.config.mtu6
                } else {
                    self.config.mtu4
                },
                last_error: None,
                last_increase: None,
                last_probe: None,
                probe_mtu: None,
                protocol,
                ages_at: None,
            },
        }
    }

    /// Lowers the estimate of the path in `row` (`END`: a new path) to
    /// `reduced`, its last error now and its probe forgotten; a lower
    /// estimate is noticed to the path's protocol.
    fn lower_path(&mut self, row: usize, entry: PathMtu, reduced: u32) {
        let noticed = reduced < entry.mtu;
        let updated = PathMtu {
            mtu: reduced,
            last_error: Some(self.now),
            probe_mtu: None,
            ..entry
        };
        self.put_path(row, updated);
        if noticed {
            self.hand_up(Up::PathMtu {
                protocol: updated.protocol,
                notice: PathNotice {
                    source: updated.source,
                    destination: updated.destination,
                    tos: updated.tos,
                    mtu: updated.mtu,
                },
            });
        }
    }

    /// The kept sent IPv4 packet the quote `q` names, as its destination and
    /// TOS; none when the history no longer holds it.
    fn quoted_path4(&self, q: &[u8]) -> (Address, u8) {
        let mut k = 0;
        while k < self.sent.len() {
            if let Some(p) = self.sent.get(k) {
                let kept = p.prefix.as_ref();
                if !p.ipv6 & quote_matches4(q, kept) {
                    return (Address::V4(be32(kept, 16)), byte_at(kept, 1));
                }
            }
            k += 1;
        }
        (Address::V4(be32(q, 16)), byte_at(q, 1))
    }

    /// Whether the history holds a sent IPv6 packet the quote `q` names.
    fn sent_named6(&self, q: &[u8]) -> bool {
        let mut k = 0;
        while k < self.sent.len() {
            if let Some(p) = self.sent.get(k) {
                if p.ipv6 & quote_matches6(q, p.prefix.as_ref()) {
                    return true;
                }
            }
            k += 1;
        }
        false
    }

    /// An IPv4 Fragmentation Needed and DF Set (RFC 1191 3, 5) with
    /// discovery on, the ICMP message `bytes`: every report whose quote
    /// holds an IPv4 header lowers the estimate of the quoted path to
    /// max(68, min(estimate, reported)), or the plateau below it when the
    /// router reports 0. The path is the quoted source, with the destination
    /// and TOS of the kept sent packet the quote names (a source-routed
    /// datagram is quoted with a hop as its destination), or the quoted
    /// ones.
    pub(crate) fn too_big4(&mut self, bytes: &[u8]) {
        let q = if bytes.len() >= 8 {
            &bytes[8..]
        } else {
            &bytes[..0]
        };
        if !quoted_header4(q) {
            return;
        }
        let source = Address::V4(be32(q, 12));
        let (destination, tos) = self.quoted_path4(q);
        let row = self.path_row(&source, &destination, tos);
        let entry = self.path_entry(row, source, destination, tos, byte_at(q, 9));
        let reported = be16(bytes, 6) as u64;
        let old = entry.mtu as u64;
        let reduced = if reported == 0 {
            let ihl = (byte_at(q, 0) & 15) as u64 * 4;
            legacy_mtu(old, be16(q, 2) as u64, ihl)
        } else {
            let lower = if reported < old { reported } else { old };
            if lower > 68 { lower } else { 68 }
        };
        self.lower_path(row, entry, reduced as u32);
    }

    /// An ICMPv6 Packet Too Big with discovery on (RFC 8201 4, 5.2): a report
    /// below 1280 octets, or one whose quote names no packet the history
    /// holds, is discarded; otherwise the estimate becomes max(1280,
    /// min(estimate, reported)). Returns whether it was taken.
    pub(crate) fn too_big6(&mut self, bytes: &[u8]) -> bool {
        let reported = be32(bytes, 4) as u64;
        let q = if bytes.len() >= 8 {
            &bytes[8..]
        } else {
            &bytes[..0]
        };
        if reported < 1280 {
            return false;
        }
        if !self.sent_named6(q) {
            return false;
        }
        let source = Address::V6(be128(q, 8));
        let destination = Address::V6(be128(q, 24));
        let protocol = match quoted_protocol6(q) {
            Some((p, _)) => p,
            None => byte_at(q, 6),
        };
        let row = self.path_row(&source, &destination, 0);
        let entry = self.path_entry(row, source, destination, 0, protocol);
        let old = entry.mtu as u64;
        let lower = if reported < old { reported } else { old };
        let reduced = if lower > 1280 { lower } else { 1280 };
        self.lower_path(row, entry, reduced as u32);
        true
    }

    /// The path in row `row` after a probe of size `mtu` went out: its last
    /// probe now, its probe size `mtu`. A path with no entry gets one.
    pub(crate) fn probe_path(
        &mut self,
        source: &Address,
        destination: &Address,
        tos: u8,
        mtu: u32,
    ) {
        let row = self.path_row(source, destination, tos);
        let entry = self.path_entry(row, *source, *destination, tos, 0);
        let probed = PathMtu {
            last_probe: Some(self.now),
            probe_mtu: Some(mtu),
            ..entry
        };
        self.put_path(row, probed);
    }

    /// The paths of a route whose gateway changed lose their pending probe:
    /// those the route is for. Walks the paths: a route changes rarely.
    fn clear_probes(&mut self, r: &Route) {
        let first = self.path_chain.head;
        self.clear_probes_in(first, r);
        let first = self.still_chain.head;
        self.clear_probes_in(first, r);
    }

    /// `clear_probes` along the chain from `first`.
    fn clear_probes_in(&mut self, first: usize, r: &Route) {
        let mut row = first;
        while row != END {
            if let Some(e) = self.paths.get_mut(row) {
                if route_on(r, &e.destination, e.tos) {
                    e.probe_mtu = None;
                }
            }
            row = self.paths.next(row);
        }
    }

    /// Whether the path entry `e` keeps a probe from being sent now (RFC
    /// 1191 6.3, 6.5; RFC 8201 5.4); with `cleared`, a probe on the path
    /// itself does not count.
    fn blocks_probe(
        &self,
        e: &PathMtu,
        source: &Address,
        destination: &Address,
        tos: u8,
        cleared: bool,
    ) -> bool {
        let ipv6 = destination.is_v6();
        let on = path_on(e, source, destination, tos);
        let counts = if ipv6 {
            on
        } else {
            !e.destination.is_v6() & e.destination.same(destination)
        };
        if !counts {
            return false;
        }
        let now = self.now;
        let error = match e.last_error {
            Some(t) => !passed(t, 300000, now),
            None => false,
        };
        let probe = match e.last_probe {
            Some(t) => !(cleared & on) & !passed(t, self.config.probe_interval as u64, now),
            None => false,
        };
        let increase = match e.last_increase {
            Some(t) => !ipv6 & !passed(t, 60000, now),
            None => false,
        };
        error | probe | increase
    }

    /// Whether a probe may go on the path now. For IPv6 only the path's own
    /// entry counts, found through the index; an IPv4 probe is held back by
    /// any path to the destination, so the paths are walked (probes are
    /// rare and the transport chooses when).
    pub(crate) fn probe_allowed(
        &self,
        source: &Address,
        destination: &Address,
        tos: u8,
        cleared: bool,
    ) -> bool {
        let enabled = if destination.is_v6() {
            self.config.discover6
        } else {
            self.config.discover4
        };
        if !enabled {
            return false;
        }
        if destination.is_v6() {
            return match self.paths.copied(self.path_row(source, destination, tos)) {
                Some(e) => !self.blocks_probe(&e, source, destination, tos, cleared),
                None => true,
            };
        }
        !self.blocked_in(self.path_chain.head, source, destination, tos, cleared)
            & !self.blocked_in(self.still_chain.head, source, destination, tos, cleared)
    }

    /// Whether a path of the chain from `row` keeps an IPv4 probe back.
    fn blocked_in(
        &self,
        first: usize,
        source: &Address,
        destination: &Address,
        tos: u8,
        cleared: bool,
    ) -> bool {
        let mut row = first;
        while row != END {
            if let Some(e) = self.paths.get(row) {
                if self.blocks_probe(e, source, destination, tos, cleared) {
                    return true;
                }
            }
            row = self.paths.next(row);
        }
        false
    }

    /// A transport confirms a probe of `mtu` reached its destination (RFC
    /// 1191 6.5; RFC 4821 7.6): the path takes the larger estimate, noticed
    /// to the protocol that asked. A probe that was not pending, or a size
    /// outside the family's limits, is refused.
    pub(crate) fn probe_succeeded(
        &mut self,
        protocol: u8,
        source: Address,
        destination: Address,
        tos: u8,
        mtu: u32,
    ) {
        let ipv6 = destination.is_v6();
        let low = if ipv6 { 1280 } else { 68 };
        let high = if ipv6 {
            self.config.mtu6
        } else {
            self.config.mtu4
        };
        let row = self.path_row(&source, &destination, tos);
        let pending = match self.paths.copied(row) {
            Some(e) => {
                let asked = match e.probe_mtu {
                    Some(p) => p == mtu,
                    None => false,
                };
                asked & (e.mtu < mtu)
            }
            None => false,
        };
        let confirms = (source.is_v6() == ipv6) & (mtu >= low) & (mtu <= high) & pending
            && self.probe_allowed(&source, &destination, tos, true);
        if !confirms {
            self.hand_up(Up::RefusedSetting {
                protocol,
                value: mtu,
            });
            return;
        }
        let Some(entry) = self.paths.get(row) else {
            return;
        };
        let raised = PathMtu {
            mtu,
            last_increase: Some(self.now),
            probe_mtu: None,
            ..*entry
        };
        self.put_path(row, raised);
        self.hand_up(Up::PathMtu {
            protocol,
            notice: PathNotice {
                source,
                destination,
                tos: route_tos(ipv6, tos),
                mtu,
            },
        });
    }

    /// The aging notices due by `now` (RFC 1191 6.3; RFC 8201 5.3): each
    /// path whose time has come tells its protocol it may probe, and moves
    /// last with its next time. Only the first path is read when none is
    /// due.
    pub(crate) fn announce_aging(&mut self, now: u64) {
        let mut left = self.path_chain.len;
        while left > 0 {
            left -= 1;
            let row = self.path_chain.head;
            let e = match self.paths.copied(row) {
                Some(e) => e,
                None => return,
            };
            let due = match e.ages_at {
                Some(t) => t <= now,
                None => false,
            };
            if !due {
                return;
            }
            self.hand_up(Up::ProbeDue {
                protocol: e.protocol,
                notice: PathNotice {
                    source: e.source,
                    destination: e.destination,
                    tos: e.tos,
                    mtu: e.mtu,
                },
            });
            let next = self.ages_at(&e, now);
            if let Some(held) = self.paths.get_mut(row) {
                held.ages_at = next;
            }
            let mut chain = self.path_chain;
            self.paths.move_to_back(&mut chain, row);
            self.path_chain = chain;
        }
    }

    /// When the first aging notice is due.
    pub(crate) fn aging_due(&self) -> Option<u64> {
        match self.paths.copied(self.path_chain.head) {
            Some(e) => e.ages_at,
            None => None,
        }
    }

    // -----------------------------------------------------------------
    // Queries (RFC 1122 3.4).

    /// GET_MAXSIZES(local, remote, TOS): MMS_R and MMS_S for the pair (RFC
    /// 1122 3.3.2, 3.3.3). Addresses of different families have none.
    #[must_use]
    pub fn max_sizes(&self, local: &Address, remote: &Address, tos: u8) -> (u64, u64) {
        match (local, remote) {
            (Address::V4(l), Address::V4(r)) => {
                let limit = self.config.limit4();
                let emtu = self.emtu_s4(*l, *r, tos);
                let capped = if emtu < 65535 { emtu } else { 65535 };
                let mms_r = if limit > 20 { limit - 20 } else { 0 };
                let mms_s = if capped > 20 { capped - 20 } else { 0 };
                (mms_r, mms_s)
            }
            (Address::V6(l), Address::V6(r)) => (
                max_message6(self.config.emtu6 as u64),
                max_message6(self.emtu_s6(*l, *r)),
            ),
            (Address::V4(_), Address::V6(_)) => (0, 0),
            (Address::V6(_), Address::V4(_)) => (0, 0),
        }
    }

    /// GET_SRCADDR(remote, TOS) (RFC 1122 3.3.4.2, 3.4): a local address of
    /// the remote's family that may be a source.
    #[must_use]
    pub fn source(&self, remote: &Address, tos: u8) -> Option<Address> {
        let _ = tos;
        match remote {
            Address::V4(_) => match self.config.first_local4() {
                Some(a) => Some(Address::V4(a)),
                None => None,
            },
            Address::V6(_) => match self.addresses.first_source() {
                Some(a) => Some(Address::V6(a)),
                None => None,
            },
        }
    }

    /// Answers a query of `protocol` (RFC 1122 3.4).
    pub(crate) fn query(
        &mut self,
        protocol: u8,
        query: fictionet_interface_datagrams::Query<Address>,
    ) {
        let reply = match query {
            fictionet_interface_datagrams::Query::SrcAddr { remote, tos } => Reply::SrcAddr {
                local_address: self.source(&remote, tos),
            },
            fictionet_interface_datagrams::Query::MaxSizes {
                local_address,
                remote,
                tos,
            } => {
                let (receive, send) = self.max_sizes(&local_address, &remote, tos);
                Reply::MaxSizes {
                    receive: receive as usize,
                    send: send as usize,
                }
            }
            fictionet_interface_datagrams::Query::Advise {
                positive,
                local_address,
                remote,
                tos,
            } => {
                self.advise(positive, &remote, tos);
                Reply::Advise {
                    positive,
                    local_address,
                    remote,
                    tos,
                }
            }
        };
        self.hand_up(Up::Answer { protocol, reply });
    }
}

/// The latest of three times, none counting as zero.
fn latest(a: Option<u64>, b: Option<u64>, c: Option<u64>) -> u64 {
    let a = match a {
        Some(t) => t,
        None => 0,
    };
    let b = match b {
        Some(t) => t,
        None => 0,
    };
    let c = match c {
        Some(t) => t,
        None => 0,
    };
    let ab = if a > b { a } else { b };
    if ab > c { ab } else { c }
}
