//! Checked serial arithmetic for widths from one through sixty four bits.
//! QUIC packet numbers use a separate bounded space and never wrap.

/// Serial order is undefined for values exactly half a cycle apart.
pub enum Comparison {
    Less,
    Equal,
    Greater,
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
pub fn wrap_add<const BITS: u32>(value: u64, increment: u64) -> Option<u64> {
    let size = match modulus::<BITS>() {
        Some(n) => n,
        None => return None,
    };
    if value as u128 >= size {
        return None;
    }
    Some(((value as u128 + increment as u128) % size) as u64)
}

/// RFC 1982 addition rejects increments of at least half a cycle.
pub fn add<const BITS: u32>(value: u64, increment: u64) -> Option<u64> {
    let size = match modulus::<BITS>() {
        Some(n) => n,
        None => return None,
    };
    if increment as u128 >= size / 2 {
        return None;
    }
    wrap_add::<BITS>(value, increment)
}

/// Returns the forward modular offset from first to last.
pub fn distance<const BITS: u32>(first: u64, last: u64) -> Option<u64> {
    let size = match modulus::<BITS>() {
        Some(n) => n,
        None => return None,
    };
    if first as u128 >= size {
        return None;
    }
    if last as u128 >= size {
        return None;
    }
    Some(((last as u128 + size - first as u128) % size) as u64)
}

/// Compares serials without assigning an order to the half-cycle boundary.
pub fn compare<const BITS: u32>(first: u64, last: u64) -> Option<Comparison> {
    let size = match modulus::<BITS>() {
        Some(n) => n,
        None => return None,
    };
    if first as u128 >= size {
        return None;
    }
    if last as u128 >= size {
        return None;
    }
    if first == last {
        return Some(Comparison::Equal);
    }
    let half = size / 2;
    if first < last {
        let gap = (last - first) as u128;
        if gap < half {
            return Some(Comparison::Less);
        }
        if gap > half {
            return Some(Comparison::Greater);
        }
    } else {
        let gap = (first - last) as u128;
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
pub fn signed_distance<const BITS: u32>(first: u64, last: u64) -> Option<i128> {
    let size = match modulus::<BITS>() {
        Some(n) => n,
        None => return None,
    };
    let offset = match distance::<BITS>(first, last) {
        Some(n) => n as u128,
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
pub fn in_window<const BITS: u32>(start: u64, length: u64, value: u64) -> bool {
    let size = match modulus::<BITS>() {
        Some(n) => n,
        None => return false,
    };
    if length as u128 > size {
        return false;
    }
    match distance::<BITS>(start, value) {
        Some(n) => n < length,
        None => false,
    }
}

fn packet_window(octets: u64) -> Option<u64> {
    if octets == 0 {
        return None;
    }
    if octets > 4 {
        return None;
    }
    Some(1u64 << (8 * octets))
}

/// Retains the low one to four octets of an in-range QUIC packet number.
pub fn quic_truncate(number: u64, octets: u64) -> Option<u64> {
    if number >= 1 << 62 {
        return None;
    }
    let window = match packet_window(octets) {
        Some(n) => n,
        None => return None,
    };
    Some(number % window)
}

/// Reconstructs using RFC 9000 Appendix A, rejecting invalid inputs and overflow.
/// `largest` contains only successfully authenticated numbers in this space.
pub fn quic_decode(largest: Option<u64>, octets: u64, truncated: u64) -> Option<u64> {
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

fn decode_next(next: u64, octets: u64, truncated: u64) -> Option<u64> {
    if next > 1 << 62 {
        return None;
    }
    let window = match packet_window(octets) {
        Some(n) => n,
        None => return None,
    };
    if truncated >= window {
        return None;
    }
    let candidate = next / window * window + truncated;
    let half = window / 2;
    if candidate + half <= next {
        if candidate + window < 1 << 62 {
            return Some(candidate + window);
        }
    }
    if next + half < candidate {
        if window <= candidate {
            return Some(candidate - window);
        }
    }
    if candidate >= 1 << 62 {
        return None;
    }
    Some(candidate)
}
