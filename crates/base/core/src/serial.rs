//! Checked serial arithmetic for widths from one through sixty four bits.
//! QUIC packet numbers use a separate bounded space and never wrap.

/// Serial order is undefined for values exactly half a cycle apart.
#[derive(Debug)]
pub enum Comparison {
    /// `first` comes before `last`: `last` is less than half a cycle ahead.
    Less,
    /// The two are the same value.
    Equal,
    /// `first` comes after `last`: `last` is more than half a cycle ahead.
    Greater,
    /// The two are exactly half a cycle apart (RFC 1982 section 3.2).
    Undefined,
}

fn modulus<const BITS: u32>() -> Option<u128> {
    if BITS == 0 {
        return None;
    }
    if BITS > 64 {
        return None;
    }
    Some(1u128 << BITS)
}

/// Adds any increment modulo the selected width, rejecting an invalid value.
#[must_use]
pub fn wrap_add<const BITS: u32>(value: u64, increment: u64) -> Option<u64> {
    let Some(size) = modulus::<BITS>() else {
        return None;
    };
    if u128::from(value) >= size {
        return None;
    }
    Some(((u128::from(value) + u128::from(increment)) % size) as u64)
}

/// RFC 1982 addition rejects increments of at least half a cycle.
#[must_use]
pub fn add<const BITS: u32>(value: u64, increment: u64) -> Option<u64> {
    let Some(size) = modulus::<BITS>() else {
        return None;
    };
    if u128::from(increment) >= size / 2 {
        return None;
    }
    wrap_add::<BITS>(value, increment)
}

/// Returns the forward modular offset from first to last.
#[must_use]
pub fn distance<const BITS: u32>(first: u64, last: u64) -> Option<u64> {
    let Some(size) = modulus::<BITS>() else {
        return None;
    };
    if u128::from(first) >= size {
        return None;
    }
    if u128::from(last) >= size {
        return None;
    }
    Some(((u128::from(last) + size - u128::from(first)) % size) as u64)
}

/// Compares serials without assigning an order to the half-cycle boundary.
#[must_use]
pub fn compare<const BITS: u32>(first: u64, last: u64) -> Option<Comparison> {
    let Some(size) = modulus::<BITS>() else {
        return None;
    };
    if u128::from(first) >= size {
        return None;
    }
    if u128::from(last) >= size {
        return None;
    }
    if first == last {
        return Some(Comparison::Equal);
    }
    let half = size / 2;
    if first < last {
        let gap = u128::from(last - first);
        if gap < half {
            return Some(Comparison::Less);
        }
        if gap > half {
            return Some(Comparison::Greater);
        }
    } else {
        let gap = u128::from(first - last);
        if gap > half {
            return Some(Comparison::Less);
        }
        if gap < half {
            return Some(Comparison::Greater);
        }
    }
    Some(Comparison::Undefined)
}

/// Returns the displacement smaller than half a cycle, or rejects ambiguity.
#[must_use]
pub fn signed_distance<const BITS: u32>(first: u64, last: u64) -> Option<i128> {
    let Some(size) = modulus::<BITS>() else {
        return None;
    };
    let offset = match distance::<BITS>(first, last) {
        Some(n) => u128::from(n),
        None => return None,
    };
    if offset < size / 2 {
        return Some(offset as i128);
    }
    if offset > size / 2 {
        return Some(offset as i128 - size as i128);
    }
    None
}

/// Tests a half-open forward window; a zero or oversized window is empty.
#[must_use]
pub fn in_window<const BITS: u32>(start: u64, length: u64, value: u64) -> bool {
    let Some(size) = modulus::<BITS>() else {
        return false;
    };
    if u128::from(length) > size {
        return false;
    }
    match distance::<BITS>(start, value) {
        Some(n) => n < length,
        None => false,
    }
}

const fn packet_window(octets: u64) -> Option<u64> {
    if octets == 0 {
        return None;
    }
    if octets > 4 {
        return None;
    }
    Some(1u64 << (8 * octets))
}

/// Retains the low one to four octets of an in-range QUIC packet number.
#[must_use]
pub const fn quic_truncate(number: u64, octets: u64) -> Option<u64> {
    if number >= 1 << 62 {
        return None;
    }
    let Some(window) = packet_window(octets) else {
        return None;
    };
    Some(number % window)
}

/// Reconstructs using RFC 9000 Appendix A, rejecting invalid inputs and overflow.
/// `largest` contains only successfully authenticated numbers in this space.
#[must_use]
pub const fn quic_decode(largest: Option<u64>, octets: u64, truncated: u64) -> Option<u64> {
    let next = match largest {
        Some(n) => {
            if n >= 1 << 62 {
                return None;
            }
            n + 1
        }
        None => 0,
    };
    decode_next(next, octets, truncated)
}

const fn decode_next(next: u64, octets: u64, truncated: u64) -> Option<u64> {
    if next > 1 << 62 {
        return None;
    }
    let Some(window) = packet_window(octets) else {
        return None;
    };
    if truncated >= window {
        return None;
    }
    let candidate = next / window * window + truncated;
    let half = window / 2;
    if candidate + half <= next && candidate + window < 1 << 62 {
        return Some(candidate + window);
    }
    if next + half < candidate && window <= candidate {
        return Some(candidate - window);
    }
    if candidate >= 1 << 62 {
        return None;
    }
    Some(candidate)
}
