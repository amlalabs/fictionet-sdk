//! Dynamic multicast group membership (`IGMPv2` RFC 2236 and `MLDv2` RFC 3810).
//!
//! Keeps caller-bounded group membership tables on [`Host`](crate::Host)'s cold
//! tail (zero `unsafe`, zero heap allocation, zero hot-path unicast overhead)
//! and constructs wire-level `IGMPv2` Reports/Leaves and `MLDv2` Reports.

use fictionet_proto_ip::{ipv4, ipv6};

use crate::igmp;
use crate::mld;

/// Maximum number of dynamically joined multicast groups per address family.
pub const GROUPS: usize = 8;

/// An empty IPv4 multicast group slot.
pub const NO_GROUP4: u32 = 0;

/// An empty IPv6 multicast group slot.
pub const NO_GROUP6: u128 = 0;

/// Length of an IPv4 packet carrying an `IGMPv2` message (20-byte IPv4 header
/// plus 8-byte `IGMPv2` header).
pub const IGMP_PACKET_LEN: usize = ipv4::HEADER_MIN + igmp::HEADER_LEN;

/// Length of an IPv6 packet carrying a single-record `MLDv2` Report (40-byte
/// IPv6 header plus 28-byte `MLDv2` Report).
pub const MLD_REPORT_PACKET_LEN: usize = ipv6::HEADER + mld::SINGLE_REPORT_LEN;

/// Whether `group` is a dynamically joinable/reportable IPv4 multicast address
/// (RFC 2236 sections 3 and 6): in `224.0.0.0/4` and not `224.0.0.1`
/// (all-systems is permanently joined and never reported).
#[must_use]
pub const fn is_reportable_group4(group: u32) -> bool {
    (group >> 28 == 14) & (group != igmp::ALL_HOSTS)
}

/// Whether `addr` is an IPv6 link-local unicast address (`fe80::/10`, RFC 4291
/// section 2.5.6).
#[must_use]
pub const fn is_link_local6(addr: u128) -> bool {
    (addr >> 118) == 0x3fa
}

/// Whether `src` is a valid IPv6 source address for an `MLDv2` Report (RFC
/// 3810 section 5.2.13): a link-local unicast address or the unspecified
/// address `::`.
#[must_use]
pub const fn valid_mld_report_source(src: u128) -> bool {
    (src == 0) | is_link_local6(src)
}

/// Whether `group` is a dynamically joinable IPv6 multicast address (RFC 3810
/// section 6).
///
/// Must be multicast (`ff00::/8`), scope at least 2 (link-local or greater),
/// and not `ff02::1` (all-nodes is permanently listened to and never
/// reported).
#[must_use]
pub const fn is_reportable_group6(group: u128) -> bool {
    let is_mc = (group >> 120) == 0xff;
    let scope = ((group >> 112) as u8) & 0x0f;
    is_mc & (scope >= 2) & (group != mld::ALL_NODES)
}

/// Whether `group` is present in `groups[..len]`.
#[must_use]
pub const fn has_group4(groups: &[u32], len: usize, group: u32) -> bool {
    let mut at = 0;
    let mut found = false;
    while (at < len) & !found {
        if groups[at] == group {
            found = true;
        }
        at += 1;
    }
    found
}

/// Adds `group` to `groups[..*len]` if it is reportable and not already
/// present. Returns `true` if `group` is now a member (newly added or already
/// present), `false` if not reportable or the table is full.
pub const fn join_group4(groups: &mut [u32], len: &mut usize, group: u32) -> bool {
    if !is_reportable_group4(group) {
        return false;
    }
    if has_group4(groups, *len, group) {
        return true;
    }
    if *len >= groups.len() {
        return false;
    }
    groups[*len] = group;
    *len += 1;
    true
}

/// Removes `group` from `groups[..*len]` if it is reportable and present.
/// Returns `true` if removed, `false` otherwise.
pub const fn leave_group4(groups: &mut [u32], len: &mut usize, group: u32) -> bool {
    if !is_reportable_group4(group) {
        return false;
    }
    let mut at = 0;
    let mut removed = false;
    while (at < *len) & !removed {
        if groups[at] == group {
            let last = *len - 1;
            groups[at] = groups[last];
            groups[last] = NO_GROUP4;
            *len = last;
            removed = true;
        } else {
            at += 1;
        }
    }
    removed
}

/// Whether `group` is present in `groups[..len]`.
#[must_use]
pub const fn has_group6(groups: &[u128], len: usize, group: u128) -> bool {
    let mut at = 0;
    let mut found = false;
    while (at < len) & !found {
        if groups[at] == group {
            found = true;
        }
        at += 1;
    }
    found
}

/// Adds `group` to `groups[..*len]` if it is reportable and not already
/// present. Returns `true` if `group` is now a member, `false` if not
/// reportable or the table is full.
pub const fn join_group6(groups: &mut [u128], len: &mut usize, group: u128) -> bool {
    if !is_reportable_group6(group) {
        return false;
    }
    if has_group6(groups, *len, group) {
        return true;
    }
    if *len >= groups.len() {
        return false;
    }
    groups[*len] = group;
    *len += 1;
    true
}

/// Removes `group` from `groups[..*len]` if it is reportable and present.
/// Returns `true` if removed, `false` otherwise.
pub const fn leave_group6(groups: &mut [u128], len: &mut usize, group: u128) -> bool {
    if !is_reportable_group6(group) {
        return false;
    }
    let mut at = 0;
    let mut removed = false;
    while (at < *len) & !removed {
        if groups[at] == group {
            let last = *len - 1;
            groups[at] = groups[last];
            groups[last] = NO_GROUP6;
            *len = last;
            removed = true;
        } else {
            at += 1;
        }
    }
    removed
}

/// Writes an IPv4-encapsulated `IGMPv2` Membership Report for `group` into
/// `out` (RFC 2236 sections 2, 3, and 6).
///
/// Uses IP TTL 1, protocol 2, destination `group`, and atomic `DF=1`/`ID=0`.
/// Returns `Some(IGMP_PACKET_LEN)` on success, `None` if `group` is not
/// reportable or `out` is too short.
pub fn write_igmp_report_packet(src: u32, group: u32, out: &mut [u8]) -> Option<usize> {
    if !is_reportable_group4(group) {
        return None;
    }
    if out.len() < IGMP_PACKET_LEN {
        return None;
    }
    let msg = igmp::Message {
        kind: igmp::Kind::V2Report,
        max_resp_time: 0,
        group,
    };
    if !igmp::write(&mut out[ipv4::HEADER_MIN..IGMP_PACKET_LEN], &msg) {
        return None;
    }
    let hdr = ipv4::Outgoing {
        tos: 0,
        identification: 0,
        dont_fragment: true,
        ttl: 1,
        protocol: igmp::PROTOCOL,
        source: src,
        destination: group,
    };
    if !ipv4::write(&mut out[..IGMP_PACKET_LEN], &hdr) {
        return None;
    }
    Some(IGMP_PACKET_LEN)
}

/// Writes an IPv4-encapsulated `IGMPv2` Leave Group message for `group` into
/// `out` (RFC 2236 sections 2, 3, and 6).
///
/// Uses IP TTL 1, protocol 2, destination `224.0.0.2`, and atomic `DF=1`/`ID=0`.
/// Returns `Some(IGMP_PACKET_LEN)` on success, `None` if `group` is not
/// reportable or `out` is too short.
pub fn write_igmp_leave_packet(src: u32, group: u32, out: &mut [u8]) -> Option<usize> {
    if !is_reportable_group4(group) {
        return None;
    }
    if out.len() < IGMP_PACKET_LEN {
        return None;
    }
    let msg = igmp::Message {
        kind: igmp::Kind::Leave,
        max_resp_time: 0,
        group,
    };
    if !igmp::write(&mut out[ipv4::HEADER_MIN..IGMP_PACKET_LEN], &msg) {
        return None;
    }
    let hdr = ipv4::Outgoing {
        tos: 0,
        identification: 0,
        dont_fragment: true,
        ttl: 1,
        protocol: igmp::PROTOCOL,
        source: src,
        destination: igmp::ALL_ROUTERS,
    };
    if !ipv4::write(&mut out[..IGMP_PACKET_LEN], &hdr) {
        return None;
    }
    Some(IGMP_PACKET_LEN)
}

/// Writes an IPv6-encapsulated single-record `MLDv2` Report for `group` into
/// `out` (RFC 3810 sections 5 and 5.2.14).
///
/// Uses Hop Limit 1, Next Header 58, destination `ff02::16`, and a valid
/// link-local or `::` source. Returns `Some(MLD_REPORT_PACKET_LEN)` on
/// success, `None` if `group` is not reportable, `src` is invalid, or `out`
/// is too short.
pub fn write_mld_report_packet(
    src: u128,
    group: u128,
    record_type: mld::RecordType,
    out: &mut [u8],
) -> Option<usize> {
    if !is_reportable_group6(group) {
        return None;
    }
    if !valid_mld_report_source(src) {
        return None;
    }
    if out.len() < MLD_REPORT_PACKET_LEN {
        return None;
    }
    let rec = mld::ReportRecord {
        record_type,
        multicast_address: group,
    };
    if !mld::write_v2_report_single(
        src,
        mld::ALL_MLDV2_ROUTERS,
        &rec,
        &mut out[ipv6::HEADER..MLD_REPORT_PACKET_LEN],
    ) {
        return None;
    }
    let hdr = ipv6::Outgoing {
        traffic_class: 0,
        flow_label: 0,
        next_header: ipv6::ICMPV6,
        hop_limit: 1,
        source: src,
        destination: mld::ALL_MLDV2_ROUTERS,
    };
    if !ipv6::write(&mut out[..MLD_REPORT_PACKET_LEN], &hdr) {
        return None;
    }
    Some(MLD_REPORT_PACKET_LEN)
}
