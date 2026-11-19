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

use crate::message::octet;
use fictionet_core::domain_names::fold_case;

/// The names at `a` in `x` and at `b` in `y` are the same without regard
/// to ASCII case (RFC 1035 section 2.3.3, RFC 4343 section 3): the same
/// label lengths, and the label octets equal after folding A-Z to a-z.
#[allow(dead_code)]
pub(crate) fn same_name(x: &[u8], a: usize, y: &[u8], b: usize) -> bool {
    let mut here = a;
    let mut there = b;
    while here < x.len() {
        let tag = x[here];
        if octet(y, there) != tag {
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
/// length `x[here]`, have the same octets after ASCII case folding.
fn same_label(x: &[u8], here: usize, y: &[u8], there: usize) -> bool {
    let tag = octet(x, here) as usize;
    let mut k = 1;
    while k <= tag {
        if fold_case(octet(x, here + k)) != fold_case(octet(y, there + k)) {
            return false;
        }
        k += 1;
    }
    true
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
