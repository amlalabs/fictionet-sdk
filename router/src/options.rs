//! What a router writes into the IPv4 options of a packet on its way (RFC 1812
//! sections 4.2.2.2 and 5.3.13), and where they are wrong.

use fictionet_core::Address;
use fictionet_proto_ip::ip::{Direction, check_v4_option_contents};

use crate::Origin;
use crate::interface::{Port, owns};

/// Record Route.
const RECORD: u8 = 7;
/// Internet Timestamp.
const TIMESTAMP: u8 = 68;
/// Loose Source Route.
const LOOSE: u8 = 131;
/// Strict Source Route.
const STRICT: u8 = 137;
/// Router Alert.
const ALERT: u8 = 148;

/// Room for the longest IPv4 header.
pub const LONGEST: usize = 60;

/// Where the option at `at` of `header` ends; the header's end at the End of
/// Option List.
pub const fn end_of(header: &[u8], at: usize) -> usize {
    let kind = header[at];
    let end = if kind == 0 {
        header.len()
    } else if (kind == 1) | (at + 1 >= header.len()) {
        at + 1
    } else {
        at + header[at + 1] as usize
    };
    if (end <= at) | (end > header.len()) {
        return header.len();
    }
    end
}

/// The octet of `header` that a Parameter Problem names: the first that is
/// wrong in its options, or the start of a second one of a kind that may be
/// there once (RFC 1812 sections 4.3.3.5 and 5.2.4.1).
pub fn fault(header: &[u8]) -> Option<u8> {
    let mut copy = [0; LONGEST];
    copy[..header.len()].copy_from_slice(header);
    let mut seen = 0;
    let mut at = 20;
    while at < header.len() {
        let once = once_bit(header[at]);
        if seen & once != 0 {
            return Some(at as u8);
        }
        seen |= once;
        let end = end_of(header, at);
        let Ok(()) = check_v4_option_contents(&copy, end, Direction::Receive) else {
            return Some((at + fault_in(&header[at..])) as u8);
        };
        at = end;
    }
    None
}

/// A bit for each option a router writes into, which "appears at most once in
/// a datagram" (RFC 791 section 3.1), and one for both source routes; zero for
/// any other.
const fn once_bit(kind: u8) -> u8 {
    match kind {
        RECORD => 1,
        TIMESTAMP => 2,
        LOOSE | STRICT => 4,
        _ => 0,
    }
}

/// Which octet of the option at the front of `rest` is wrong: its type, for
/// one whose length can't be; else its length, its pointer or its flags.
const fn fault_in(rest: &[u8]) -> usize {
    if rest.len() < 2 || (rest[1] < 2) | (rest[1] as usize > rest.len()) {
        return 0;
    }
    let least = if (rest[0] == TIMESTAMP) | (rest[0] == ALERT) {
        4
    } else {
        3
    };
    if (rest[1] < least) | (rest[0] == ALERT) {
        return 1;
    }
    if rest[0] != TIMESTAMP {
        let has_whole_addresses = rest[1] % 4 == 3;
        return if has_whole_addresses { 2 } else { 1 };
    }
    let is_full = (rest[2] > rest[1]) & (rest[2] > 4);
    if is_full | !matches!(rest[3] & 15, 0 | 1 | 3) {
        3
    } else {
        2
    }
}

/// The source route of `header`.
const fn route_of(header: &[u8]) -> Option<usize> {
    let mut at = 20;
    while at < header.len() {
        if (header[at] == LOOSE) | (header[at] == STRICT) {
            return Some(at);
        }
        at = end_of(header, at);
    }
    None
}

/// Whether `header` has a source route.
pub const fn has_route(header: &[u8]) -> bool {
    route_of(header).is_some()
}

/// Whether the source route of `header` names every router on the way.
pub const fn is_strict(header: &[u8]) -> bool {
    match route_of(header) {
        Some(at) => header[at] == STRICT,
        None => false,
    }
}

/// Follows the source route of `header`, which came from `from`: while the
/// packet is for one of the router's addresses and its route goes on, the
/// next address of the route becomes its destination, and `me` takes that
/// address's slot (RFC 1812 sections 5.2.3 and 5.2.4.1).
pub fn follow_route<D>(header: &mut [u8], ports: &[Port<D>], from: Origin, me: [u8; 4]) {
    let Some(at) = route_of(header) else {
        return;
    };
    while follow_one(header, at, ports, from, me) {}
}

/// Follows one address of the source route at `at` of `header`, if the
/// packet is for the router and the route goes on.
fn follow_one<D>(
    header: &mut [u8],
    at: usize,
    ports: &[Port<D>],
    from: Origin,
    me: [u8; 4],
) -> bool {
    if (header[at + 2] > header[at + 1]) || !owns(ports, from, Address::V4(quad(header, 16))) {
        return false;
    }
    let slot = at + header[at + 2] as usize - 1;
    let next = quad(header, slot);
    header[slot..slot + 4].copy_from_slice(&me);
    header[at + 2] += 4;
    header[16..20].copy_from_slice(&next);
    true
}

/// Writes the address `me` into the Record Route of `header`, and the time
/// `clock` into its Timestamp, where they have a slot left.
pub fn record<D>(header: &mut [u8], ports: &[Port<D>], from: Origin, me: [u8; 4], clock: u32) {
    let mut at = 20;
    while at < header.len() {
        let end = end_of(header, at);
        if header[at] == RECORD {
            if header[at + 2] <= header[at + 1] {
                let slot = at + header[at + 2] as usize - 1;
                header[slot..slot + 4].copy_from_slice(&me);
                header[at + 2] += 4;
            }
        } else if header[at] == TIMESTAMP {
            stamp(&mut header[at..end], ports, from, me, clock);
        }
        at = end;
    }
}

/// Stamps the Timestamp `option` (RFC 791 section 3.1). An option that asks
/// for the times of machines it names is stamped at its next name when that
/// is one of the router's, and counts no overflow, as Linux does.
fn stamp<D>(option: &mut [u8], ports: &[Port<D>], from: Origin, me: [u8; 4], clock: u32) {
    let flag = option[3] & 15;
    if option[2] > option[1] {
        if flag != 3 {
            option[3] += 16;
        }
        return;
    }
    let slot = option[2] as usize - 1;
    let time = clock.to_be_bytes();
    if flag == 0 {
        option[slot..slot + 4].copy_from_slice(&time);
        option[2] += 4;
        return;
    }
    if flag == 1 {
        option[slot..slot + 4].copy_from_slice(&me);
    } else if !owns(ports, from, Address::V4(quad(option, slot))) {
        return;
    }
    option[slot + 4..slot + 8].copy_from_slice(&time);
    option[2] += 8;
}

/// The four octets at `at`.
pub const fn quad(p: &[u8], at: usize) -> [u8; 4] {
    [p[at], p[at + 1], p[at + 2], p[at + 3]]
}
