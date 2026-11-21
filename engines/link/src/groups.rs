//! The multicast groups IP asks the link to deliver (RFC 1112 7.3:
//! `JoinLocalGroup` and `LeaveLocalGroup`), and the Ethernet group
//! addresses that carry them.

use fictionet_core::net::Address;
use fictionet_core::pool::{Id, Packet, Packets, Slot};
use fictionet_interface_packets::Membership;

use crate::machine::Link;
use crate::rows::{Body, Row};
use crate::setup::Mac;
use crate::table::{Key, Timer};
use crate::{is_multicast, multicast_mac};

/// An Ethernet address as the number its octets spell big-endian.
pub const fn mac_number(mac: Mac) -> u64 {
    let mut number = 0;
    let mut at = 0;
    while at < 6 {
        number = number << 8 | mac[at] as u64;
        at += 1;
    }
    number
}

/// The Ethernet address of an IP host group: for IPv4, 01-00-5E-00-00-00
/// and the group's low 23 bits (RFC 1112 6.4); for IPv6, 33-33 and its low
/// 32 bits (RFC 2464 section 7). `None` for an address that is no group.
pub const fn group_mac(group: Address) -> Option<Mac> {
    match group {
        Address::V4(a) => {
            if a >> 28 != 0xe {
                return None;
            }
            let o = a.to_be_bytes();
            Some([0x01, 0x00, 0x5e, o[1] & 0x7f, o[2], o[3]])
        }
        Address::V6(a) => {
            if is_multicast(a) {
                Some(multicast_mac(a))
            } else {
                None
            }
        }
    }
}

/// The key of IP's membership of `group`.
const fn member_key(group: Address) -> Key {
    match group {
        Address::V4(a) => Key::Member4(a),
        Address::V6(a) => Key::Member6(a),
    }
}

impl<P, K, R, X, T> Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    /// Whether frames to the group address `mac` are delivered for a group
    /// IP joined.
    pub(crate) fn delivers(&self, mac: Mac) -> bool {
        self.table.find(Key::Group(mac_number(mac))).is_some()
    }

    /// IP joins or leaves a group: "The `JoinLocalGroup` operation requests
    /// the local network module to accept and deliver up subsequently
    /// arriving packets destined to the given IP host group address. The
    /// `LeaveLocalGroup` operation requests the local network module to stop
    /// delivering up packets destined to the given IP host group address"
    /// (RFC 1112 7.3). Several groups can share one Ethernet address, which
    /// is delivered while any of them is joined.
    pub(crate) fn membership(&mut self, change: Membership) {
        match change {
            Membership::Join(group) => self.join(group),
            Membership::Leave(group) => self.leave(group),
        }
    }

    fn join(&mut self, group: Address) {
        let Some(mac) = group_mac(group) else {
            return;
        };
        if self.table.find(member_key(group)).is_some() {
            return;
        }
        let key = Key::Group(mac_number(mac));
        if let Some(id) = self.table.find(key) {
            if self.table.add_keyed(Body::Member(group)).is_none() {
                return;
            }
            if let Some(row) = self.table.get_mut(id)
                && let Body::Group(_, count) = &mut row.body
            {
                *count += 1;
            }
            return;
        }
        if self.table.free() < 2 {
            return;
        }
        let _ = self.table.add_keyed(Body::Member(group));
        let _ = self.table.add_keyed(Body::Group(mac, 1));
    }

    fn leave(&mut self, group: Address) {
        let Some(mac) = group_mac(group) else {
            return;
        };
        let Some(member) = self.table.find(member_key(group)) else {
            return;
        };
        let _ = self.table.remove_keyed(member);
        let Some(id) = self.table.find(Key::Group(mac_number(mac))) else {
            return;
        };
        let last = match self.table.get_mut(id) {
            Some(row) => match &mut row.body {
                Body::Group(_, count) => {
                    *count -= 1;
                    *count == 0
                }
                _ => false,
            },
            None => false,
        };
        if last {
            let _ = self.table.remove_keyed(id);
        }
    }
}
