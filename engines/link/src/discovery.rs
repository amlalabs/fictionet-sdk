//! Neighbor Discovery messages received (RFC 4861 6.3.4, 7.2.3 to 7.2.5,
//! 8.3; RFC 4862 5.4.3, 5.4.4, 5.5.3), Router Solicitations sent (RFC 4861
//! 6.3.7), and the Default Router List and Prefix List they keep.

use fictionet_core::pool::Id;
use fictionet_interface_packets as packets;

use crate::memory::Memory;
use fictionet_interface_packets::LinkParameters;
use fictionet_proto_link::ndp;

use crate::machine::{Heard, Ipv6, Link, Need};
use crate::rows::{Body, Prefix, Router, Status};
use crate::setup::Mac;
use crate::wire::{self, Envelope, Message, NdOption, PrefixOption};
use crate::{ALL_NODES, ALL_ROUTERS, is_link_local, is_multicast, multicast_mac};

/// `RTR_SOLICITATION_INTERVAL` (RFC 4861 10).
const SOLICITATION_INTERVAL_MS: u64 = 4000;
/// `MAX_ANYCAST_DELAY_TIME` (RFC 4861 10).
const ANYCAST_DELAY_MS: u64 = 1000;

/// What became of a packet that holds a Neighbor Discovery message.
pub enum Nd {
    /// It goes on to IP.
    Ip,
    /// The link took it.
    Taken,
    /// The link took a Router Advertisement whose remaining options wait
    /// for room, from here.
    Paused(Rest),
}

/// Where a Router Advertisement's processing stands: the options from
/// `cursor` on are still to be read, and then the report of new link
/// parameters is owed when `LinkMTU` or `CurHopLimit` differ from the
/// values before it.
#[derive(Clone, Copy, Debug)]
pub struct Rest {
    message: Message,
    cursor: usize,
    multicast: bool,
    mtu: u16,
    hop_limit: u8,
    /// The room the next step needs.
    need: Need,
}

impl Rest {
    /// The same advertisement, waiting for `need` from `cursor` on.
    const fn at(self, cursor: usize, need: Need) -> Self {
        Self {
            message: self.message,
            cursor,
            multicast: self.multicast,
            mtu: self.mtu,
            hop_limit: self.hop_limit,
            need,
        }
    }
}

/// A Router Advertisement whose options wait for room: its packet, kept
/// until they are read, and where it stands.
pub struct Advert<P> {
    packet: P,
    rest: Rest,
}

/// The end of a lifetime of `seconds` from `now`; all ones is infinity
/// (RFC 4861 4.6.2), `None`.
pub const fn expiry(now: u64, seconds: u32) -> Option<u64> {
    if seconds == u32::MAX {
        None
    } else {
        Some(now.saturating_add(1000 * seconds as u64))
    }
}

/// Whether a lifetime ending at `end` still runs at `now`.
pub const fn alive(now: u64, end: Option<u64>) -> bool {
    match end {
        Some(at) => now < at,
        None => true,
    }
}

/// Whether `address` lies in the prefix `prefix`/`length` (RFC 4861 5.2).
pub const fn covers(prefix: u128, length: u8, address: u128) -> bool {
    if length == 0 {
        return true;
    }
    if length >= 128 {
        return prefix == address;
    }
    let mask = u128::MAX << (128 - length as u32);
    prefix & mask == address & mask
}

impl<M: Memory> Link<M> {
    /// A packet that holds a Neighbor Discovery message: taken here when
    /// the message passed the codec's checks (RFC 4861 6.1, 7.1, 8.1),
    /// else sent on to IP.
    pub(crate) fn receive_nd(&mut self, bytes: &[u8], envelope: &Envelope) -> Nd {
        let Some(message) = wire::read_nd(bytes, envelope, self.view()) else {
            return Nd::Ip;
        };
        let source = envelope.source;
        let destination = envelope.destination;
        if self.tentative(destination) {
            return Nd::Taken;
        }
        if !is_multicast(destination) && !self.assigned(destination) {
            return Nd::Taken;
        }
        match message.header {
            ndp::Header::RouterSolicitation => {}
            ndp::Header::RouterAdvertisement { .. } => {
                return self.advertisement(bytes, source, destination, &message);
            }
            ndp::Header::NeighborSolicitation { target } => {
                self.solicitation(bytes, source, target, &message);
            }
            ndp::Header::NeighborAdvertisement {
                router,
                solicited,
                overrides,
                target,
            } => {
                let flags = (router, solicited, overrides);
                self.neighbor_advertisement(bytes, target, flags, &message);
            }
            ndp::Header::Redirect {
                target,
                destination: redirected,
            } => self.redirect(bytes, source, target, redirected, &message),
        }
        Nd::Taken
    }

    /// The first link-layer address option of `message` of the kind
    /// `source` names: Source (RFC 4861 4.6.1, type 1) or Target (type 2).
    fn link_option(bytes: &[u8], message: &Message, source: bool) -> Option<Mac> {
        let mut cursor = 0;
        while let Some(option) = wire::next_option(bytes, message, &mut cursor) {
            match option {
                NdOption::Source(mac) => {
                    if source {
                        return Some(mac);
                    }
                }
                NdOption::Target(mac) => {
                    if !source {
                        return Some(mac);
                    }
                }
                NdOption::Prefix(_) | NdOption::Mtu(_) => {}
            }
        }
        None
    }

    /// A Neighbor Solicitation (RFC 4861 7.2.3, 7.2.4; RFC 4862 5.4.3).
    fn solicitation(&mut self, bytes: &[u8], source: u128, target: u128, message: &Message) {
        let Some((_, address)) = self.find_address(target) else {
            return;
        };
        if !alive(self.now, address.valid_until) {
            return;
        }
        if matches!(address.status, Status::Tentative) {
            self.heard_dad_solicitation(target, source);
            return;
        }
        if source != 0
            && let Some(mac) = Self::link_option(bytes, message, true)
        {
            self.learn6(source, mac, None);
        }
        let destination = if source == 0 { ALL_NODES } else { source };
        let header = ndp::Header::NeighborAdvertisement {
            router: false,
            solicited: source != 0,
            overrides: !address.anycast,
            target,
        };
        let length = wire::nd_length(&header, true);
        let Some(mut packet) = self.packet(length) else {
            return;
        };
        let link = Some((2, self.config.mac));
        if wire::write_nd(target, destination, header, link, packet.as_mut()).is_none() {
            return;
        }
        if address.anycast {
            let delay = self.draw(ANYCAST_DELAY_MS);
            if let Some(id) = self.table.add(Body::Delayed(packet)) {
                self.table.arm(id, self.now.saturating_add(delay));
            }
        } else {
            self.deliver(destination, packet);
        }
    }

    /// An answer for an anycast target, its delay over (RFC 4861 7.2.7),
    /// sent while its source is still the interface's.
    pub(crate) fn delayed_timer(&mut self, id: Id) {
        let Some(Body::Delayed(packet)) = self.table.remove(id) else {
            return;
        };
        let bytes = packet.as_ref();
        let destination = wire::destination6(bytes);
        if self.assigned(wire::source6(bytes)) {
            self.deliver(destination, packet);
        }
    }

    /// A Neighbor Advertisement (RFC 4861 7.2.5; RFC 4862 5.4.4: one for a
    /// tentative address means it is a duplicate).
    fn neighbor_advertisement(
        &mut self,
        bytes: &[u8],
        target: u128,
        flags: (bool, bool, bool),
        message: &Message,
    ) {
        if let Some((id, address)) = self.find_address(target) {
            if matches!(address.status, Status::Tentative) {
                self.duplicate(id);
            }
            return;
        }
        let supplied = Self::link_option(bytes, message, false);
        self.advertised(target, flags, supplied);
    }

    /// A Redirect (RFC 4861 8.3): the Destination Cache sends `destination`
    /// to `target`, which is the destination itself, on-link, or a better
    /// router. The codec has checked that it came from the current first
    /// hop (8.1).
    fn redirect(
        &mut self,
        bytes: &[u8],
        source: u128,
        target: u128,
        destination: u128,
        message: &Message,
    ) {
        let first = self.first_hop(destination);
        let accepted = match first {
            Some(hop) => hop == source,
            None => false,
        };
        if !accepted
            || is_multicast(destination)
            || (!is_link_local(target) && target != destination)
        {
            return;
        }
        self.note_destination(destination, target);
        let router = target != destination;
        match Self::link_option(bytes, message, false) {
            Some(mac) => {
                let flag = if router { Some(true) } else { None };
                self.learn6(target, mac, flag);
            }
            None => {
                if router && let Some((id, mut n)) = self.find_neighbor(target) {
                    n.router = true;
                    self.set_neighbor(id, n);
                }
            }
        }
    }

    /// A Router Advertisement (RFC 4861 6.3.4). Its options are read as
    /// the up ring has room for what they report; those it has no room for
    /// wait (`Nd::Paused`).
    fn advertisement(
        &mut self,
        bytes: &[u8],
        source: u128,
        destination: u128,
        message: &Message,
    ) -> Nd {
        let ndp::Header::RouterAdvertisement {
            cur_hop_limit,
            managed,
            other,
            router_lifetime,
            reachable_time,
            retrans_timer,
        } = message.header
        else {
            return Nd::Taken;
        };
        self.advertising_router(source, router_lifetime);
        let (mtu, hop_limit) = (self.mtu, self.hop_limit);
        if cur_hop_limit != 0 {
            self.hop_limit = cur_hop_limit;
        }
        let reachable = u64::from(reachable_time);
        if reachable != 0 && reachable != self.base_reachable_ms {
            self.base_reachable_ms = reachable;
            self.reachable_ms = self.draw_reachable(reachable);
            self.redraw_at = self.now.saturating_add(7_200_000);
        }
        if retrans_timer != 0 {
            self.retrans_ms = u64::from(retrans_timer);
        }
        self.heard = Heard::Advertisement;
        if self.solicitations > 0 && router_lifetime > 0 {
            self.solicit_at = None;
        }
        self.managed = managed;
        self.other = other;
        match Self::link_option(bytes, message, true) {
            Some(mac) => self.learn6(source, mac, Some(true)),
            None => {
                if let Some((id, mut n)) = self.find_neighbor(source) {
                    n.router = true;
                    self.set_neighbor(id, n);
                }
            }
        }
        let rest = Rest {
            message: *message,
            cursor: 0,
            multicast: is_multicast(destination),
            mtu,
            hop_limit,
            need: Need::NOTHING,
        };
        match self.advertised_options(bytes, rest) {
            Some(paused) => Nd::Paused(paused),
            None => Nd::Taken,
        }
    }

    /// The Prefix Information and MTU options from `rest`'s cursor on,
    /// each in turn (RFC 4861 9), then the report of new link parameters.
    /// Where the up ring has no room for what comes next, where it stands.
    fn advertised_options(&mut self, bytes: &[u8], rest: Rest) -> Option<Rest> {
        let mut cursor = rest.cursor;
        loop {
            let at = cursor;
            let Some(option) = wire::next_option(bytes, &rest.message, &mut cursor) else {
                break;
            };
            match option {
                NdOption::Prefix(prefix) => {
                    if !self.fits(Need::PREFIX) {
                        return Some(rest.at(at, Need::PREFIX));
                    }
                    self.on_link_prefix(&prefix);
                    self.autonomous_prefix(&prefix, rest.multicast);
                }
                NdOption::Mtu(mtu) => self.advertised_mtu(mtu),
                NdOption::Source(_) | NdOption::Target(_) => {}
            }
        }
        if self.mtu == rest.mtu && self.hop_limit == rest.hop_limit {
            return None;
        }
        if !self.fits(Need::REPORT) {
            return Some(rest.at(cursor, Need::REPORT));
        }
        self.give_up(packets::ToIp::Parameters(LinkParameters {
            link_mtu: u32::from(self.mtu),
            cur_hop_limit: self.hop_limit,
        }));
        None
    }

    /// An MTU option (RFC 4861 4.6.4, 6.3.4): a valid value no larger than
    /// the link's own is the new `LinkMTU`.
    fn advertised_mtu(&mut self, mtu: u32) {
        let most = u32::from(self.config.mtu());
        if mtu >= 1280 && mtu <= most {
            self.mtu = mtu as u16;
        }
    }

    /// Keeps a Router Advertisement whose options wait for room, its
    /// packet with it, and stalls the link until there is room.
    pub(crate) fn park(&mut self, packet: M::Packet, rest: Rest) {
        self.stall = Some(rest.need);
        self.advert = Some(Advert { packet, rest });
    }

    /// Reads on in the Router Advertisement that waited for room, if one
    /// did. Whether one did.
    pub(crate) fn resume_advert(&mut self) -> bool {
        let Some(advert) = self.advert.take() else {
            return false;
        };
        let paused = self.advertised_options(advert.packet.as_ref(), advert.rest);
        if let Some(rest) = paused {
            self.park(advert.packet, rest);
        }
        true
    }

    pub(crate) fn router(&self, id: Id) -> Option<Router> {
        match self.table.get(id) {
            Some(row) => match &row.body {
                Body::Router(r) => Some(*r),
                _ => None,
            },
            None => None,
        }
    }

    fn prefix(&self, id: Id) -> Option<Prefix> {
        match self.table.get(id) {
            Some(row) => match &row.body {
                Body::Prefix(p) => Some(*p),
                _ => None,
            },
            None => None,
        }
    }

    /// The Default Router List entry of `address`.
    fn find_router(&self, address: u128) -> Option<Id> {
        let mut at = self.routers;
        while let Some(id) = at {
            let Some(router) = self.router(id) else {
                return None;
            };
            if router.address == address {
                return Some(id);
            }
            at = router.next;
        }
        None
    }

    /// Whether `address` is a default router.
    pub(crate) fn is_router(&self, address: u128) -> bool {
        match self.find_router(address) {
            Some(id) => match self.router(id) {
                Some(router) => router.expires > self.now,
                None => false,
            },
            None => false,
        }
    }

    /// The router of the list at place `index`, counted from its head.
    fn router_at(&self, index: u64) -> Option<u128> {
        let mut at = self.routers;
        let mut place = 0;
        while let Some(id) = at {
            let Some(router) = self.router(id) else {
                return None;
            };
            if place == index {
                return Some(router.address);
            }
            place += 1;
            at = router.next;
        }
        None
    }

    /// The advertising router's entry: created, refreshed, or removed for a
    /// lifetime of zero (RFC 4861 6.3.4). A full list may give up a random
    /// entry for a new router.
    fn advertising_router(&mut self, address: u128, lifetime: u16) {
        self.expire_routers();
        let known = self.find_router(address).is_some();
        if lifetime > 0 && !known && self.router_count >= self.config.routers_max {
            let victim = self.draw(u64::from(self.router_count));
            if victim > 0
                && let Some(old) = self.router_at(victim - 1)
            {
                self.remove_router(old);
            }
        }
        if lifetime == 0 {
            self.remove_router(address);
            return;
        }
        let expires = self.now.saturating_add(1000 * u64::from(lifetime));
        if let Some(id) = self.find_router(address) {
            if let Some(row) = self.table.get_mut(id)
                && let Body::Router(router) = &mut row.body
            {
                router.expires = expires;
            }
            return;
        }
        if self.router_count >= self.config.routers_max || self.table.free() == 0 {
            return;
        }
        let entry = Router {
            address,
            expires,
            next: self.routers,
        };
        if let Some(id) = self.table.add(Body::Router(entry)) {
            self.routers = Some(id);
            self.router_count += 1;
        }
    }

    /// Takes routers whose lifetime has run out off the list (RFC 4861
    /// 6.3.5).
    fn expire_routers(&mut self) {
        let mut at = self.routers;
        while let Some(id) = at {
            let Some(router) = self.router(id) else {
                return;
            };
            at = router.next;
            if router.expires <= self.now {
                self.remove_router(router.address);
            }
        }
    }

    /// Takes `address` off the Default Router List.
    pub(crate) fn remove_router(&mut self, address: u128) {
        let mut before: Option<Id> = None;
        let mut at = self.routers;
        while let Some(id) = at {
            let Some(router) = self.router(id) else {
                return;
            };
            if router.address == address {
                match before {
                    None => self.routers = router.next,
                    Some(previous) => {
                        if let Some(row) = self.table.get_mut(previous)
                            && let Body::Router(r) = &mut row.body
                        {
                            r.next = router.next;
                        }
                    }
                }
                let _ = self.table.remove(id);
                self.router_count -= 1;
                return;
            }
            before = Some(id);
            at = router.next;
        }
    }

    /// Whether an on-link prefix covers `address` (RFC 4861 5.2).
    pub(crate) fn on_link(&self, address: u128) -> bool {
        let mut at = self.prefixes;
        while let Some(id) = at {
            let Some(prefix) = self.prefix(id) else {
                return false;
            };
            if alive(self.now, prefix.expires) && covers(prefix.address, prefix.length, address) {
                return true;
            }
            at = prefix.next;
        }
        false
    }

    /// Takes the prefix `address`/`length` off the Prefix List, or the
    /// oldest when `oldest` is set; also any whose lifetime has run out.
    fn remove_prefix(&mut self, address: u128, length: u8, oldest: bool) {
        let mut before: Option<Id> = None;
        let mut at = self.prefixes;
        while let Some(id) = at {
            let Some(prefix) = self.prefix(id) else {
                return;
            };
            let same = prefix.length == length && prefix.address == address;
            let last = oldest && prefix.next.is_none();
            if same || last || !alive(self.now, prefix.expires) {
                match before {
                    None => self.prefixes = prefix.next,
                    Some(previous) => {
                        if let Some(row) = self.table.get_mut(previous)
                            && let Body::Prefix(p) = &mut row.body
                        {
                            p.next = prefix.next;
                        }
                    }
                }
                let _ = self.table.remove(id);
                self.prefix_count -= 1;
            } else {
                before = Some(id);
            }
            at = prefix.next;
        }
    }

    /// A Prefix Information option with the on-link flag (RFC 4861 6.3.4):
    /// the prefix is added, refreshed, or, with a valid lifetime of zero,
    /// timed out. A link-local prefix is ignored.
    fn on_link_prefix(&mut self, option: &PrefixOption) {
        if !option.on_link
            || option.length > 128
            || (option.length >= 10 && is_link_local(option.prefix))
        {
            return;
        }
        self.remove_prefix(option.prefix, option.length, false);
        let expires = expiry(self.now, option.valid);
        if !alive(self.now, expires) {
            return;
        }
        if self.prefix_count >= self.config.prefixes_max {
            self.remove_prefix(option.prefix, option.length, true);
        }
        if self.table.free() <= 2 {
            return;
        }
        let entry = Prefix {
            address: option.prefix,
            length: option.length,
            expires,
            next: self.prefixes,
        };
        if let Some(id) = self.table.add(Body::Prefix(entry)) {
            self.prefixes = Some(id);
            self.prefix_count += 1;
        }
    }

    /// Sends the next Router Solicitation (RFC 4861 6.3.7): from an
    /// assigned address with the Source Link-Layer Address option, or from
    /// the unspecified address without it; at most
    /// `router_solicitations_max`, `RTR_SOLICITATION_INTERVAL` apart.
    pub(crate) fn solicit_router(&mut self) {
        if matches!(self.ipv6, Ipv6::Disabled)
            || self.solicitations >= self.config.router_solicitations_max
        {
            self.solicit_at = None;
            return;
        }
        let source = match self.first_assigned() {
            Some(address) => address,
            None => 0,
        };
        let option = if source == 0 { None } else { Some(1) };
        let header = ndp::Header::RouterSolicitation;
        self.send_nd(
            source,
            ALL_ROUTERS,
            multicast_mac(ALL_ROUTERS),
            header,
            option,
        );
        self.solicitations += 1;
        self.solicit_at = if self.solicitations < self.config.router_solicitations_max {
            Some(self.now.saturating_add(SOLICITATION_INTERVAL_MS))
        } else {
            None
        };
    }
}
