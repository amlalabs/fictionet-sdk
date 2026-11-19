//! The zone set (brief step 5): trusted configuration the world supplies as
//! literal octets behind an owned handle. Every name in it is in
//! uncompressed wire form, each label after its length octet and the root
//! octet last (RFC 1035 section 3.1), so the engine reads names in place.
//! The engine's own names (`names::Name`) have the same form, so the reads
//! here take any octets and a position: a name in the zone set, or the
//! wire of a name the engine holds.
//!
//! `Input::ReplaceZones` (brief step 5) is the caller of everything here;
//! until it lands only the tests call it.

use crate::message::{be16, be32, octet};
use fictionet_core::domain_names::case_equal;

/// The name at `a` is valid (RFC 1035 sections 2.3.4 and 3.1, RFC 2181
/// section 11): every label 1 to 63 octets, the whole name, length octets
/// and root octet included, at most 255 octets. A label of 64 to 255
/// octets can be written in the zone set, so it is checked here.
#[allow(dead_code)]
pub(crate) fn valid_name(x: &[u8], a: usize) -> bool {
    let mut here = a;
    while here < x.len() {
        let tag = x[here];
        if tag == 0 {
            return here - a < 255;
        }
        if tag > 63 {
            return false;
        }
        here += tag as usize + 1;
    }
    false
}

/// Where the name at `a` ends: the position after its root octet.
#[allow(dead_code)]
pub(crate) fn name_end(x: &[u8], a: usize) -> usize {
    let mut here = a;
    while here < x.len() {
        let tag = x[here];
        if tag == 0 {
            return here + 1;
        }
        here += tag as usize + 1;
    }
    here
}

/// The checks `Zone.Valid` makes of one record that read only its owner
/// name and its fixed fields. A record in the zone set is its owner name,
/// TYPE (2 octets), CLASS (2), TTL (4), the RDATA length (4) and the RDATA
/// (RFC 1035 section 3.2.1, with a 4-octet length). The owner is a valid
/// name at or below the zone's origin (the name at `origin`), the CLASS is
/// the zone's, the TTL is at most 2^31 - 1 (RFC 2181 section 8: its high
/// bit is clear), and the TYPE is neither OPT (RFC 6891 section 6.1.1) nor
/// a query-only type 251 to 255 (RFC 1035 section 3.2.3, RFC 6895 section
/// 3.1).
#[allow(dead_code)]
pub(crate) fn record_fields_ok(x: &[u8], at: usize, origin: usize, class: u16) -> bool {
    let end = name_end(x, at);
    let kind = be16(x, end);
    valid_name(x, at)
        && below(x, at, x, origin)
        && be16(x, end + 2) == class
        && octet(x, end + 4) < 128
        && kind != 41
        && !(251 <= kind && kind <= 255)
}

/// Where the record at `at` ends: after its owner, the 12 octets of fixed
/// fields and as many RDATA octets as its length field says.
#[allow(dead_code)]
pub(crate) fn record_end(x: &[u8], at: usize) -> usize {
    let end = name_end(x, at);
    end + 12 + be32(x, end + 8) as usize
}

/// `record_fields_ok` for each of the `count` records from `here` on.
fn records_fields_ok(x: &[u8], here: usize, count: u32, origin: usize, class: u16) -> bool {
    let mut at = here;
    let mut k = 0;
    while k < count {
        if !record_fields_ok(x, at, origin, class) {
            return false;
        }
        at = record_end(x, at);
        k += 1;
    }
    true
}

/// Some record of the `count` from `here` on is an NS record (TYPE 2)
/// owned by the origin, the name at `origin`: the zone's apex NS set
/// (RFC 1034 section 4.2.1, RFC 2181 section 6).
#[allow(dead_code)]
pub(crate) fn has_apex_ns(x: &[u8], here: usize, count: u32, origin: usize) -> bool {
    let mut at = here;
    let mut k = 0;
    while k < count {
        if be16(x, name_end(x, at)) == 2 && same_name(x, at, x, origin) {
            return true;
        }
        at = record_end(x, at);
        k += 1;
    }
    false
}

/// The checks `Zone.Valid` makes of the zone at `at` that read only its
/// header and its records' owners and fixed fields. A zone in the zone set
/// is its origin name, CLASS (2 octets), the primary server's name, the
/// record count (4 octets) and the records. The origin and the primary are
/// valid names, the CLASS is not ANY (255, RFC 1035 section 3.2.5: a query
/// class), the primary is not the origin (RFC 2181 section 7.3), and every
/// record passes `record_fields_ok`.
#[allow(dead_code)]
pub(crate) fn zone_fields_ok(x: &[u8], at: usize) -> bool {
    let class_at = name_end(x, at);
    let class = be16(x, class_at);
    let primary = class_at + 2;
    let count_at = name_end(x, primary);
    valid_name(x, at)
        && valid_name(x, primary)
        && class != 255
        && !same_name(x, primary, x, at)
        && records_fields_ok(x, count_at + 4, be32(x, count_at), at, class)
}

/// The names at `a` in `x` and at `b` in `y` are the same without regard
/// to ASCII case (RFC 1035 section 2.3.3, RFC 4343 section 3): the same
/// label lengths, and the label octets equal after folding A-Z to a-z.
#[allow(dead_code)]
pub(crate) fn same_name(x: &[u8], a: usize, y: &[u8], b: usize) -> bool {
    let mut here = a;
    let mut there = b;
    while here < x.len() {
        let tag = x[here];
        if there >= y.len() || y[there] != tag {
            return false;
        }
        if tag == 0 {
            return true;
        }
        if !same_label(x, here, y, there) {
            return false;
        }
        here += tag as usize + 1;
        there += tag as usize + 1;
    }
    false
}

/// The label at `here` in `x` and the one at `there` in `y`, both of the
/// length `x[here]`, have the same octets after ASCII case folding. A
/// label that runs past the end of its octets matches nothing.
fn same_label(x: &[u8], here: usize, y: &[u8], there: usize) -> bool {
    if here >= x.len() || there >= y.len() {
        return false;
    }
    let n = x[here] as usize;
    let a = here + 1;
    let b = there + 1;
    if n > x.len() - a || n > y.len() - b {
        return false;
    }
    case_equal(&x[a..a + n], &y[b..b + n])
}

/// How many labels the name at `a` has before the root.
fn labels(x: &[u8], a: usize) -> usize {
    let mut here = a;
    let mut count = 0;
    while here < x.len() {
        let tag = x[here];
        if tag == 0 {
            return count;
        }
        here += tag as usize + 1;
        count += 1;
    }
    count
}

/// Where the name at `a` continues after its first `n` labels.
fn skip(x: &[u8], a: usize, n: usize) -> usize {
    let mut here = a;
    let mut k = 0;
    while k < n {
        here += octet(x, here) as usize + 1;
        k += 1;
    }
    here
}

/// The spec's `below`: the name at `a` in `x` ends in the name at `b` in
/// `y`, compared without case, label by label from the root (RFC 1034
/// section 3.1: a domain contains the names below its node). The root is
/// above every name.
#[allow(dead_code)]
pub(crate) fn below(x: &[u8], a: usize, y: &[u8], b: usize) -> bool {
    let mine = labels(x, a);
    let theirs = labels(y, b);
    if theirs > mine {
        return false;
    }
    same_name(x, skip(x, a, mine - theirs), y, b)
}
