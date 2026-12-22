//! Dynamic multicast group membership (`IGMPv2` RFC 2236 and `MLDv2` RFC 3810).
//!
//! Keeps caller-bounded group membership tables on [`Host`](crate::Host)'s cold
//! tail (safe Rust, zero heap allocation, zero hot-path unicast overhead)
//! and constructs wire-level `IGMPv2` Reports/Leaves and `MLDv2` Reports.

use fictionet_codec::checksum::internet;
use fictionet_proto_ip::ipv6;

use crate::igmp;
use crate::mld;

/// Maximum number of dynamically joined multicast groups per address family.
pub const GROUPS: usize = 8;

/// An empty IPv4 multicast group slot.
pub const NO_GROUP4: u32 = 0;

/// An empty IPv6 multicast group slot.
pub const NO_GROUP6: u128 = 0;

/// Length of the IPv4 header of an IGMP message: twenty octets and the
/// Router Alert option (RFC 2236 section 2: IGMP messages "contain the IP
/// Router Alert option [RFC 2113] in their IP header").
const IGMP_IPV4_HEADER: usize = 24;

/// Length of an IPv4 packet carrying an `IGMPv2` message.
pub const IGMP_PACKET_LEN: usize = IGMP_IPV4_HEADER + igmp::HEADER_LEN;

/// The Hop-by-Hop Options header of an `MLDv2` Report: Next Header 58, the
/// Router Alert of MLD (RFC 2711 section 2.1, value 0) and two octets of
/// padding.
const MLD_HOP_BY_HOP: [u8; 8] = [ipv6::ICMPV6, 0, 5, 2, 0, 0, 1, 0];

/// Where the `MLDv2` Report starts in its packet.
const MLD_REPORT_AT: usize = ipv6::HEADER + 8;

/// Length of an IPv6 packet carrying a single-record `MLDv2` Report.
pub const MLD_REPORT_PACKET_LEN: usize = MLD_REPORT_AT + mld::SINGLE_REPORT_LEN;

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

/// Writes an IPv4-encapsulated `IGMPv2` message of `kind` for `group` into
/// `out` (RFC 2236 sections 2, 3, and 6): a Membership Report to the group,
/// or a Leave Group to all routers, `224.0.0.2`.
///
/// Uses IP TTL 1, protocol 2, the Router Alert option and atomic
/// `DF=1`/`ID=0`. Returns `Some(IGMP_PACKET_LEN)` on success, `None` if
/// `group` is not reportable or `out` is too short.
pub fn write_igmp_packet(src: u32, kind: igmp::Kind, group: u32, out: &mut [u8]) -> Option<usize> {
    if !is_reportable_group4(group) {
        return None;
    }
    if out.len() < IGMP_PACKET_LEN {
        return None;
    }
    let msg = igmp::Message {
        kind,
        max_resp_time: 0,
        group,
    };
    if !igmp::write(&mut out[IGMP_IPV4_HEADER..IGMP_PACKET_LEN], &msg) {
        return None;
    }
    let destination = match kind {
        igmp::Kind::Leave => igmp::ALL_ROUTERS,
        _ => group,
    };
    write_igmp_header(src, destination, &mut out[..IGMP_IPV4_HEADER]);
    Some(IGMP_PACKET_LEN)
}

/// Writes into `h` the IPv4 header of an `IGMPv2` message from `src` to
/// `destination`, with the Router Alert option (RFC 2113 section 2.1).
fn write_igmp_header(src: u32, destination: u32, h: &mut [u8]) {
    h[0] = 0x46;
    h[1] = 0;
    h[2..4].copy_from_slice(&(IGMP_PACKET_LEN as u16).to_be_bytes());
    h[4..6].copy_from_slice(&[0, 0]);
    h[6..8].copy_from_slice(&[0x40, 0]);
    h[8] = 1;
    h[9] = igmp::PROTOCOL;
    h[10..12].copy_from_slice(&[0, 0]);
    h[12..16].copy_from_slice(&src.to_be_bytes());
    h[16..20].copy_from_slice(&destination.to_be_bytes());
    h[20..24].copy_from_slice(&[0x94, 4, 0, 0]);
    let sum = internet(&h[..IGMP_IPV4_HEADER]);
    h[10..12].copy_from_slice(&sum.to_be_bytes());
}

/// Writes an IPv6-encapsulated single-record `MLDv2` Report for `group` into
/// `out` (RFC 3810 sections 5 and 5.2.14).
///
/// Uses Hop Limit 1, a Hop-by-Hop Options header with the Router Alert
/// before the `ICMPv6` message, destination `ff02::16`, and a valid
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
        &mut out[MLD_REPORT_AT..MLD_REPORT_PACKET_LEN],
    ) {
        return None;
    }
    let hdr = ipv6::Outgoing {
        traffic_class: 0,
        flow_label: 0,
        next_header: ipv6::HOP_BY_HOP,
        hop_limit: 1,
        source: src,
        destination: mld::ALL_MLDV2_ROUTERS,
    };
    if !ipv6::write(&mut out[..MLD_REPORT_PACKET_LEN], &hdr) {
        return None;
    }
    out[ipv6::HEADER..MLD_REPORT_AT].copy_from_slice(&MLD_HOP_BY_HOP);
    Some(MLD_REPORT_PACKET_LEN)
}
