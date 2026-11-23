//! Domain names in uncompressed wire form (RFC 1035 section 3.1): each
//! label after its length octet, the root octet last. Every name the server
//! keeps or builds has this form, so a name is read in place from any octets
//! at a position. Names are compared without ASCII case (RFC 1035 section
//! 2.3.3, RFC 4343 section 3) and stored as they were given (RFC 4343
//! section 4.1).

use fictionet_proto_domain_names::fold_case;

/// The longest name, root octet included (RFC 1035 section 2.3.4).
pub const NAME_MAX: usize = 255;

/// The octet at `at`, or 0 past the end.
pub(crate) fn octet(x: &[u8], at: usize) -> u8 {
    if at < x.len() { x[at] } else { 0 }
}

/// Whether `x` is exactly one valid name: labels of 1 to 63 octets ending
/// in the root, at most 255 octets in all (RFC 1035 sections 2.3.4 and
/// 3.1).
pub fn valid(x: &[u8]) -> bool {
    if x.len() > NAME_MAX {
        return false;
    }
    let mut at = 0;
    while at < x.len() {
        let tag = x[at] as usize;
        if tag == 0 {
            return at + 1 == x.len();
        }
        if tag > 63 {
            return false;
        }
        at += tag + 1;
    }
    false
}

/// The position after the root octet of the valid name at `at`.
pub(crate) fn end(x: &[u8], at: usize) -> usize {
    let mut here = at;
    while here < x.len() {
        let tag = x[here] as usize;
        if tag == 0 {
            return here + 1;
        }
        here += tag + 1;
    }
    here
}

/// The labels of the name at `at`, the root not counted.
pub(crate) fn count(x: &[u8], at: usize) -> usize {
    let mut here = at;
    let mut labels = 0;
    while here < x.len() {
        let tag = x[here] as usize;
        if tag == 0 {
            return labels;
        }
        labels += 1;
        here += tag + 1;
    }
    labels
}

/// Where the name at `at` continues after its first `k` labels: the
/// ancestor `k` levels up.
pub(crate) fn skip(x: &[u8], at: usize, k: usize) -> usize {
    let mut here = at;
    let mut left = k;
    while left > 0 {
        let tag = octet(x, here) as usize;
        if tag == 0 {
            return here;
        }
        here += tag + 1;
        left -= 1;
    }
    here
}

/// Whether the label at `a` in `x` and the one at `b` in `y` are equal
/// without ASCII case.
fn same_label(x: &[u8], a: usize, y: &[u8], b: usize) -> bool {
    let tag = octet(x, a);
    if tag != octet(y, b) {
        return false;
    }
    let len = tag as usize;
    let mut i = 1;
    while i <= len {
        if fold_case(octet(x, a + i)) != fold_case(octet(y, b + i)) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the name at `a` in `x` and the name at `b` in `y` are the same
/// name (RFC 1035 section 2.3.3: without ASCII case).
pub fn same(x: &[u8], a: usize, y: &[u8], b: usize) -> bool {
    let mut p = a;
    let mut q = b;
    while p < x.len() {
        if !same_label(x, p, y, q) {
            return false;
        }
        let tag = x[p] as usize;
        if tag == 0 {
            return true;
        }
        p += tag + 1;
        q += tag + 1;
    }
    false
}

/// Whether the name at `a` in `x` is at or below the name at `b` in `y`
/// (`Name.AtOrBelow`): the labels of the second end the first.
pub fn at_or_below(x: &[u8], a: usize, y: &[u8], b: usize) -> bool {
    let below = count(x, a);
    let above = count(y, b);
    if below < above {
        return false;
    }
    same(x, skip(x, a, below - above), y, b)
}

/// Whether the name at `a` in `x` is strictly below the name at `b` in
/// `y`.
pub fn strictly_below(x: &[u8], a: usize, y: &[u8], b: usize) -> bool {
    let below = count(x, a);
    let above = count(y, b);
    if below <= above {
        return false;
    }
    same(x, skip(x, a, below - above), y, b)
}

/// Whether the first label of the name at `at` is `*` (RFC 1034 section
/// 4.3.3, RFC 4592 section 2.1.1: a wildcard domain name).
pub fn is_wildcard(x: &[u8], at: usize) -> bool {
    (octet(x, at) == 1) & (octet(x, at + 1) == b'*')
}

/// Copies the octets `x[from..from + len]` to `out[to..]`; false when they
/// do not fit or are not all in `x`.
pub(crate) fn copy(x: &[u8], from: usize, len: usize, out: &mut [u8], to: usize) -> bool {
    if from > x.len() {
        return false;
    }
    if len > x.len() - from {
        return false;
    }
    if to > out.len() {
        return false;
    }
    if len > out.len() - to {
        return false;
    }
    let mut i = 0;
    while i < len {
        out[to + i] = x[from + i];
        i += 1;
    }
    true
}
