//! Domain names in uncompressed wire form (RFC 1035 section 3.1): each
//! label after its length octet, the root octet last. Every name the server
//! keeps or builds has this form, so a name is read in place from any octets
//! at a position. Names are compared without ASCII case (RFC 1035 section
//! 2.3.3, RFC 4343 section 3) and stored as they were given (RFC 4343
//! section 4.1).

use crate::zones;

/// The longest name, root octet included (RFC 1035 section 2.3.4).
pub const NAME_MAX: usize = 255;

/// The octet at `at`, or 0 past the end.
pub(crate) fn octet(x: &[u8], at: usize) -> u8 {
    if at < x.len() { x[at] } else { 0 }
}

/// Whether `x` is exactly one valid name: labels of 1 to 63 octets ending
/// in the root, at most 255 octets in all (RFC 1035 sections 2.3.4 and
/// 3.1; `zones::valid_name`, proved in `DnsEngineNames`).
pub fn valid(x: &[u8]) -> bool {
    if !zones::valid_name(x, 0) {
        return false;
    }
    zones::name_end(x, 0) == x.len()
}

/// Whether the name at `a` in `x` is strictly below the name at `b` in
/// `y`: at or below it (`zones::below`, `Name.AtOrBelow`) with more labels.
pub fn strictly_below(x: &[u8], a: usize, y: &[u8], b: usize) -> bool {
    if zones::labels(x, a) <= zones::labels(y, b) {
        return false;
    }
    zones::below(x, a, y, b)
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
