//! The interface's IPv6 addresses: Duplicate Address Detection (RFC 4862
//! 5.4), the addresses formed from prefixes and their lifetimes (5.3,
//! 5.5.3, 5.5.4), the addresses IP installs and withdraws, and what the
//! link reports to IP about each.

use fictionet_core::pool::Id;
use fictionet_interface_packets as packets;

use crate::memory::Memory;
use fictionet_interface_packets::{AddressReport, AddressRequest};
use fictionet_proto_link::ndp;

use crate::discovery::{alive, covers, expiry};
use crate::machine::{Ipv6, Link, Need};
use crate::rows::{Body, Local, Origin, Status};
use crate::setup::{Autoconfigure, Identifier, Loopback};
use crate::table::Key;
use crate::wire::PrefixOption;
use crate::{is_link_local, is_multicast, link_local_address, multicast_mac, solicited_node};

/// `MAX_RTR_SOLICITATION_DELAY`, the most the first DAD solicitation waits
/// (RFC 4862 5.4.2; RFC 4861 10).
const DAD_DELAY_MS: u64 = 1000;
/// Two hours, RFC 4862 5.5.3 e)'s floor.
const TWO_HOURS_MS: u64 = 7_200_000;

/// The valid lifetime of an address formed from a prefix, after an
/// advertisement of `valid` seconds: RFC 4862 5.5.3 e)'s rule. A lifetime
/// above two hours or above the remaining one is taken; otherwise one of at
/// most two hours stays, and a longer one is cut to two hours. (No
/// advertisement here is authenticated.)
pub const fn updated_valid(now: u64, old: Option<u64>, valid: u32) -> Option<u64> {
    if valid == u32::MAX {
        return None;
    }
    let advertised = 1000 * valid as u64;
    let Some(end) = old else {
        let floor = if advertised > TWO_HOURS_MS {
            advertised
        } else {
            TWO_HOURS_MS
        };
        return Some(now.saturating_add(floor));
    };
    let remaining = end.saturating_sub(now);
    if advertised > TWO_HOURS_MS || advertised > remaining {
        Some(now.saturating_add(advertised))
    } else if remaining <= TWO_HOURS_MS {
        old
    } else {
        Some(now.saturating_add(TWO_HOURS_MS))
    }
}

impl<M: Memory> Link<M> {
    fn address(&self, id: Id) -> Option<Local> {
        match self.table.get(id) {
            Some(row) => match &row.body {
                Body::Address(a) => Some(*a),
                _ => None,
            },
            None => None,
        }
    }

    fn set_address(&mut self, id: Id, entry: Local) {
        if let Some(row) = self.table.get_mut(id)
            && let Body::Address(a) = &mut row.body
        {
            *a = entry;
        }
    }

    /// The interface's address `address`.
    pub(crate) fn find_address(&self, address: u128) -> Option<(Id, Local)> {
        let Some(id) = self.table.find(Key::Address(address)) else {
            return None;
        };
        match self.address(id) {
            Some(a) => Some((id, a)),
            None => None,
        }
    }

    /// Whether `address` is assigned: on the interface, tested, and valid
    /// (RFC 4862 2; a deprecated address is still assigned, 5.5.4).
    pub(crate) fn assigned(&self, address: u128) -> bool {
        match self.find_address(address) {
            Some((_, a)) => {
                !matches!(a.status, Status::Tentative) && alive(self.now, a.valid_until)
            }
            None => false,
        }
    }

    /// Whether `address` is tentative (RFC 4862 5.4).
    pub(crate) fn tentative(&self, address: u128) -> bool {
        match self.find_address(address) {
            Some((_, a)) => matches!(a.status, Status::Tentative) && alive(self.now, a.valid_until),
            None => false,
        }
    }

    /// The newest assigned address.
    pub(crate) fn first_assigned(&self) -> Option<u128> {
        let mut at = self.addresses;
        while let Some(id) = at {
            let Some(a) = self.address(id) else {
                return None;
            };
            if !matches!(a.status, Status::Tentative) && alive(self.now, a.valid_until) {
                return Some(a.address);
            }
            at = a.next;
        }
        None
    }

    /// Whether the interface listens to the solicited-node group whose low
    /// 24 bits are `low`: one of its addresses ends so (RFC 4861 7.2.1;
    /// RFC 4862 5.4.2).
    pub(crate) fn listens(&self, low: u128) -> bool {
        let mut at = self.addresses;
        while let Some(id) = at {
            let Some(a) = self.address(id) else {
                return false;
            };
            if a.address & 0x00ff_ffff == low {
                return true;
            }
            at = a.next;
        }
        false
    }

    /// Reports `report` to IP.
    fn report(&mut self, report: AddressReport) {
        self.give_up(packets::ToIp::Address(report));
    }

    /// Puts the link-local address on the interface (RFC 4862 5.3).
    pub(crate) fn start_link_local(&mut self) {
        let address = link_local_address(self.config.interface_id);
        self.install(address, false, Origin::Formed, 64, (None, None), false);
    }

    /// Puts `address` on the interface: tentative while it is tested, when
    /// it needs the test (RFC 4862 5.4: every unicast address unless
    /// `DupAddrDetectTransmits` is zero, never an anycast one), else assigned
    /// at once and reported. The first solicitation waits a random delay
    /// when it would be the first message sent, or answers a multicast
    /// advertisement (RFC 4862 5.4.2). `lifetimes` are the valid and
    /// preferred lifetimes' ends.
    fn install(
        &mut self,
        address: u128,
        anycast: bool,
        origin: Origin,
        prefix_length: u8,
        lifetimes: (Option<u64>, Option<u64>),
        multicast: bool,
    ) {
        let (valid_until, preferred_until) = lifetimes;
        if self.find_address(address).is_some()
            || is_multicast(address)
            || address == 0
            || !alive(self.now, valid_until)
            || self.table.free() <= 2
        {
            return;
        }
        let tested = !anycast && self.config.dad_transmits != 0;
        let delay = if tested && (self.address_count == 0 || multicast) {
            self.draw(DAD_DELAY_MS)
        } else {
            0
        };
        let status = if tested {
            Status::Tentative
        } else if alive(self.now, preferred_until) {
            Status::Preferred
        } else {
            Status::Deprecated
        };
        let entry = Local {
            address,
            status,
            anycast,
            origin,
            prefix_length,
            valid_until,
            preferred_until,
            dad_sent: 0,
            dad_heard: 0,
            dad_due: self.now.saturating_add(delay),
            next: self.addresses,
        };
        let Some(id) = self.table.add_keyed(Body::Address(entry)) else {
            return;
        };
        self.addresses = Some(id);
        self.address_count += 1;
        if matches!(origin, Origin::Formed) && !is_link_local(address) {
            self.formed += 1;
        }
        if !tested {
            self.assign(id, entry);
        }
        self.arm_address(id);
    }

    /// The address passed its test, or needed none: it is assigned, and
    /// reported (RFC 4862 5.4: "Once an address is determined to be
    /// unique, it may be assigned to an interface").
    fn assign(&mut self, id: Id, mut entry: Local) {
        entry.status = if alive(self.now, entry.preferred_until) {
            Status::Preferred
        } else {
            Status::Deprecated
        };
        self.set_address(id, entry);
        self.report(AddressReport::Assigned(entry.address));
        if matches!(entry.status, Status::Deprecated) {
            self.report(AddressReport::Deprecated(entry.address));
        }
    }

    /// Arms address `id` for its next change: its DAD step, the end of its
    /// preferred lifetime, or the end of its valid lifetime.
    fn arm_address(&mut self, id: Id) {
        let Some(a) = self.address(id) else {
            return;
        };
        let step = match a.status {
            Status::Tentative => Some(a.dad_due),
            Status::Preferred => a.preferred_until,
            Status::Deprecated => None,
        };
        let due = match (step, a.valid_until) {
            (Some(x), Some(y)) => Some(if x < y { x } else { y }),
            (Some(x), None) => Some(x),
            (None, y) => y,
        };
        match due {
            Some(at) => self.table.arm(id, at),
            None => self.table.disarm(id),
        }
    }

    /// The places address `id`'s timer may fill now: the report that it is
    /// invalid, its DAD solicitation, the reports of its assignment, or the
    /// report that it is deprecated.
    pub(crate) fn address_need(&self, id: Id) -> Need {
        let Some(a) = self.address(id) else {
            return Need::NOTHING;
        };
        if !alive(self.now, a.valid_until) {
            return Need::REPORT;
        }
        match a.status {
            Status::Tentative => {
                if a.dad_due > self.now {
                    Need::NOTHING
                } else if a.dad_sent >= self.config.dad_transmits {
                    Need::ASSIGNED
                } else {
                    Need::FRAME
                }
            }
            Status::Preferred => {
                if alive(self.now, a.preferred_until) {
                    Need::NOTHING
                } else {
                    Need::REPORT
                }
            }
            Status::Deprecated => Need::NOTHING,
        }
    }

    /// Address `id`'s timer (RFC 4862 5.4.2, 5.4.5, 5.5.4).
    pub(crate) fn address_timer(&mut self, id: Id) {
        let Some(mut a) = self.address(id) else {
            return;
        };
        if !alive(self.now, a.valid_until) {
            self.remove_address(id);
            self.report(AddressReport::Invalid(a.address));
            return;
        }
        match a.status {
            Status::Tentative => {
                if a.dad_due <= self.now {
                    if a.dad_sent >= self.config.dad_transmits {
                        self.assign(id, a);
                    } else {
                        let header = ndp::Header::NeighborSolicitation { target: a.address };
                        let group = solicited_node(a.address);
                        self.send_nd(0, group, multicast_mac(group), header, None);
                        a.dad_sent += 1;
                        a.dad_due = self.now.saturating_add(self.retrans_ms);
                        self.set_address(id, a);
                    }
                }
            }
            Status::Preferred => {
                if !alive(self.now, a.preferred_until) {
                    a.status = Status::Deprecated;
                    self.set_address(id, a);
                    self.report(AddressReport::Deprecated(a.address));
                }
            }
            Status::Deprecated => {}
        }
        self.arm_address(id);
    }

    /// Takes address `id` off the interface.
    fn remove_address(&mut self, id: Id) {
        let Some(gone) = self.address(id) else {
            return;
        };
        let mut before: Option<Id> = None;
        let mut at = self.addresses;
        while let Some(here) = at {
            let Some(a) = self.address(here) else {
                break;
            };
            if here == id {
                match before {
                    None => self.addresses = a.next,
                    Some(previous) => {
                        if let Some(row) = self.table.get_mut(previous)
                            && let Body::Address(p) = &mut row.body
                        {
                            p.next = a.next;
                        }
                    }
                }
                break;
            }
            before = Some(here);
            at = a.next;
        }
        let _ = self.table.remove_keyed(id);
        self.address_count -= 1;
        if matches!(gone.origin, Origin::Formed) && !is_link_local(gone.address) {
            self.formed -= 1;
        }
    }

    /// A tentative address is a duplicate: it leaves the interface,
    /// unassigned, and is reported (RFC 4862 5.4.5). A duplicate
    /// link-local address formed from the hardware address disables IP on
    /// the interface.
    pub(crate) fn duplicate(&mut self, id: Id) {
        let Some(a) = self.address(id) else {
            return;
        };
        self.remove_address(id);
        let disable = is_link_local(a.address)
            && matches!(a.origin, Origin::Formed)
            && matches!(self.config.identifier, Identifier::Hardware);
        if disable {
            self.ipv6 = Ipv6::Disabled;
            self.solicit_at = None;
        }
        self.report(AddressReport::Duplicate {
            address: a.address,
            ipv6_disabled: disable,
        });
    }

    /// A DAD solicitation for the tentative `target` from `source` (RFC
    /// 4862 5.4.3): from another node, the address is a duplicate; this
    /// node's own, looped back, is counted and not.
    pub(crate) fn heard_dad_solicitation(&mut self, target: u128, source: u128) {
        if source != 0 {
            return;
        }
        let Some((id, mut a)) = self.find_address(target) else {
            return;
        };
        let heard = a.dad_heard.saturating_add(1);
        let own = match self.config.loopback {
            Loopback::On => a.dad_sent,
            Loopback::Off => 0,
        };
        if a.dad_sent == 0 || heard > own {
            self.duplicate(id);
        } else {
            a.dad_heard = heard;
            self.set_address(id, a);
        }
    }

    /// IP installs or withdraws an address. A withdrawn address is invalid:
    /// "not assigned to any interface" (RFC 4862 2).
    pub(crate) fn change_address(&mut self, change: AddressRequest) {
        match change {
            AddressRequest::Install {
                address,
                anycast,
                preferred_lifetime,
                valid_lifetime,
            } => {
                if matches!(self.ipv6, Ipv6::Enabled) {
                    let lifetimes = (
                        self.lifetime_end(valid_lifetime),
                        self.lifetime_end(preferred_lifetime),
                    );
                    self.install(address, anycast, Origin::Installed, 128, lifetimes, false);
                }
            }
            AddressRequest::Withdraw(address) => {
                if let Some((id, _)) = self.find_address(address) {
                    self.remove_address(id);
                    self.report(AddressReport::Invalid(address));
                }
            }
        }
    }

    /// The end of a lifetime of `seconds` from now; `None`, infinity, never
    /// ends.
    const fn lifetime_end(&self, seconds: Option<u32>) -> Option<u64> {
        match seconds {
            Some(s) => Some(self.now.saturating_add(1000 * s as u64)),
            None => None,
        }
    }

    /// The address formed from `prefix`, if there is one.
    fn formed_from(&self, prefix: &PrefixOption) -> Option<(Id, Local)> {
        let mut at = self.addresses;
        while let Some(id) = at {
            let Some(a) = self.address(id) else {
                return None;
            };
            if matches!(a.origin, Origin::Formed)
                && a.prefix_length == prefix.length
                && covers(prefix.prefix, prefix.length, a.address)
            {
                return Some((id, a));
            }
            at = a.next;
        }
        None
    }

    /// A Prefix Information option with the autonomous flag (RFC 4862
    /// 5.5.3): an address is formed from a new 64-bit prefix and the
    /// interface identifier, or the lifetimes of the one formed before are
    /// updated. The option is ignored for the link-local prefix, or when
    /// its preferred lifetime exceeds its valid lifetime.
    pub(crate) fn autonomous_prefix(&mut self, prefix: &PrefixOption, multicast: bool) {
        let usable = matches!(self.config.autoconfigure, Autoconfigure::On)
            && prefix.autonomous
            && !is_link_local(prefix.prefix)
            && prefix.preferred <= prefix.valid
            && prefix.length == 64;
        if !usable {
            return;
        }
        match self.formed_from(prefix) {
            None => {
                if self.formed >= self.config.autoconfigured_max {
                    return;
                }
                let address = prefix.prefix | u128::from_be_bytes(self.identifier_bits());
                let lifetimes = (
                    expiry(self.now, prefix.valid),
                    expiry(self.now, prefix.preferred),
                );
                self.install(address, false, Origin::Formed, 64, lifetimes, multicast);
            }
            Some((id, a)) => self.refresh(id, a, prefix),
        }
    }

    /// The interface identifier as the low 64 bits of an address.
    const fn identifier_bits(&self) -> [u8; 16] {
        let mut bits = [0; 16];
        let mut at = 0;
        while at < 8 {
            bits[8 + at] = self.config.interface_id[at];
            at += 1;
        }
        bits
    }

    /// New lifetimes for a formed address (RFC 4862 5.5.3 e)), and the
    /// report when it becomes deprecated or preferred again.
    fn refresh(&mut self, id: Id, mut a: Local, prefix: &PrefixOption) {
        let before = a.status;
        a.valid_until = updated_valid(self.now, a.valid_until, prefix.valid);
        a.preferred_until = expiry(self.now, prefix.preferred);
        if !matches!(a.status, Status::Tentative) {
            a.status = if alive(self.now, a.preferred_until) {
                Status::Preferred
            } else {
                Status::Deprecated
            };
        }
        self.set_address(id, a);
        if matches!(before, Status::Preferred) && matches!(a.status, Status::Deprecated) {
            self.report(AddressReport::Deprecated(a.address));
        } else if matches!(before, Status::Deprecated) && matches!(a.status, Status::Preferred) {
            self.report(AddressReport::Preferred(a.address));
        }
        self.arm_address(id);
    }
}
