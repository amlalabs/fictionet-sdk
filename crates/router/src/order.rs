//! In-place stable ordering and prefix-length index for routing tables.

use fictionet_core::Address;
use fictionet_layer_ip::{mask4, mask6};
use fictionet_net::Route;

/// Compact summary of a sorted route slice for longest-prefix lookup.
#[derive(Clone, Copy)]
pub struct RouteIndex {
    /// Number of IPv4 routes, stored in `routes[..v4_end]`; IPv6 routes live in
    /// `routes[v4_end..]`.
    pub v4_end: usize,
    /// Bit `len` (`0..=32`) is set iff an IPv4 route of length `len` is present.
    pub v4_lens: u64,
    /// Bits `0..64` of IPv6 prefix lengths present.
    pub v6_lens_lo: u64,
    /// Bits `64..128` of IPv6 prefix lengths present.
    pub v6_lens_hi: u64,
    /// Whether an IPv6 `/128` route is present.
    pub v6_len_128: bool,
}

impl RouteIndex {
    /// An empty index for a table with no routes.
    pub const EMPTY: Self = Self {
        v4_end: 0,
        v4_lens: 0,
        v6_lens_lo: 0,
        v6_lens_hi: 0,
        v6_len_128: false,
    };
}

/// Whether `a`'s lookup key `(family, prefix length, masked prefix)` precedes
/// `b`'s. IPv4 comes before IPv6.
const fn key_lt(a: &Route, b: &Route) -> bool {
    match (a.cidr.address(), b.cidr.address()) {
        (Address::V4(_), Address::V6(_)) => true,
        (Address::V6(_), Address::V4(_)) => false,
        (Address::V4(aa), Address::V4(bb)) => {
            let la = a.cidr.length();
            let lb = b.cidr.length();
            if la == lb {
                let m = mask4(la);
                (u32::from_be_bytes(aa) & m) < (u32::from_be_bytes(bb) & m)
            } else {
                la < lb
            }
        }
        (Address::V6(aa), Address::V6(bb)) => {
            let la = a.cidr.length();
            let lb = b.cidr.length();
            if la == lb {
                let m = mask6(la);
                (u128::from_be_bytes(aa) & m) < (u128::from_be_bytes(bb) & m)
            } else {
                la < lb
            }
        }
    }
}

/// Reverses `routes[lo..hi]` in place.
const fn reverse(routes: &mut [(usize, Route)], mut lo: usize, mut hi: usize) {
    while lo < hi {
        hi -= 1;
        if lo < hi {
            routes.swap(lo, hi);
            lo += 1;
        }
    }
}

/// Rotates `routes[lo..hi]` left so `routes[mid..hi]` precedes `routes[lo..mid]`.
const fn rotate(routes: &mut [(usize, Route)], lo: usize, mid: usize, hi: usize) {
    if lo < mid && mid < hi {
        reverse(routes, lo, mid);
        reverse(routes, mid, hi);
        reverse(routes, lo, hi);
    }
}

/// First index in `routes[lo..hi]` whose route key is not less than `pivot`.
const fn lower_bound(
    routes: &[(usize, Route)],
    mut lo: usize,
    mut hi: usize,
    pivot: &Route,
) -> usize {
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if key_lt(&routes[mid].1, pivot) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Stably merges two adjacent sorted runs `routes[lo..mid]` and `routes[mid..hi]`
/// in place.
const fn merge(routes: &mut [(usize, Route)], lo: usize, mid: usize, hi: usize) {
    let mut stack: [(usize, usize, usize); 64] = [(0, 0, 0); 64];
    let mut sp = 0usize;
    let mut l = lo;
    let mut m = mid;
    let mut h = hi;
    loop {
        if l < m && m < h {
            let m1 = l + (m - l) / 2;
            let pivot = routes[m1].1;
            let m2 = lower_bound(routes, m, h, &pivot);
            rotate(routes, m1, m, m2);
            let p = m1 + (m2 - m);
            let rl = p + 1;
            if rl < m2 && m2 < h && sp < 64 {
                stack[sp] = (rl, m2, h);
                sp += 1;
            }
            h = p;
            m = m1;
        } else if sp > 0 {
            sp -= 1;
            let top = stack[sp];
            l = top.0;
            m = top.1;
            h = top.2;
        } else {
            break;
        }
    }
}

/// One bottom-up pass merging adjacent sorted runs of length `width`.
const fn merge_pass(routes: &mut [(usize, Route)], width: usize) {
    let len = routes.len();
    let mut lo = 0usize;
    while lo < len {
        let mid = if len - lo > width { lo + width } else { len };
        let hi = if len - mid > width { mid + width } else { len };
        if mid < hi {
            merge(routes, lo, mid, hi);
        }
        lo = hi;
    }
}

/// Stably sorts `routes` in place by `(family, prefix length, masked prefix)`
/// and builds its [`RouteIndex`].
pub const fn prepare(routes: &mut [(usize, Route)]) -> RouteIndex {
    let len = routes.len();
    let mut width = 1usize;
    while width < len {
        merge_pass(routes, width);
        if width > len - width {
            break;
        }
        width += width;
    }
    build_index(routes)
}

/// Builds the prefix-length bitmask and family split point of a sorted slice.
const fn build_index(routes: &[(usize, Route)]) -> RouteIndex {
    let mut v4_end = 0usize;
    let mut v4_lens = 0u64;
    let mut v6_lens_lo = 0u64;
    let mut v6_lens_hi = 0u64;
    let mut v6_len_128 = false;
    let mut at = 0usize;
    while at < routes.len() {
        let cidr = routes[at].1.cidr;
        let len = cidr.length();
        match cidr.address() {
            Address::V4(_) => {
                v4_end = at + 1;
                if len <= 32 {
                    v4_lens |= 1u64 << len;
                }
            }
            Address::V6(_) => {
                if len < 64 {
                    v6_lens_lo |= 1u64 << len;
                } else if len < 128 {
                    v6_lens_hi |= 1u64 << (len - 64);
                } else if len == 128 {
                    v6_len_128 = true;
                }
            }
        }
        at += 1;
    }
    RouteIndex {
        v4_end,
        v4_lens,
        v6_lens_lo,
        v6_lens_hi,
        v6_len_128,
    }
}
