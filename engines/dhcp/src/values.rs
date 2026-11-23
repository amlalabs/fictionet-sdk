//! Which received option values are configuration parameters (RFC 2132
//! sections 3 to 8, 9.4, 9.5 and 9.13): a configuration code whose joined
//! value meets its length rule and value rule. The rules are those of
//! `Dhcp.kindOf` and `Dhcp.Kind.decode` in the protocol spec; a value that
//! breaks them is left out of a message's parameters, never read as zero.

/// The rule of a configuration code (RFC 2132 sections 3 to 8). Control
/// codes (section 9) are never configuration parameters and have none.
#[derive(Clone, Copy)]
enum Kind {
    /// No rule: not a configuration parameter.
    Undefined,
    /// Option 1: a non-zero contiguous CIDR subnet mask (four octets).
    SubnetMask,
    /// One address, four octets.
    Addr,
    /// Addresses: a multiple of four octets, at least `min`.
    Addrs(usize),
    /// Section 4.3 policy filter: pairs, a multiple of eight octets, at least eight.
    Pairs,
    /// Section 5.8 static routes: pairs whose destinations are not 0.0.0.0.
    Routes,
    /// A 32-bit number: four octets.
    Word,
    /// A 16-bit number of at least `lo`: two octets.
    U16Min(u16),
    /// An octet of at least `lo`.
    U8Min(u8),
    /// One octet, 0 or 1.
    Flag,
    /// Text of at least one octet; NVT ASCII when `true`.
    Text(bool),
    /// Opaque octets, at least `min`.
    Opaque(usize),
    /// Section 4.7: 16-bit sizes, at least 68, smallest to largest.
    Plateau,
    /// Section 8.7: 1, 2, 4 or 8.
    NodeType,
    /// Section 3.14: RFC 1035 host name characters after trailing NULs.
    HostName,
    /// Section 8.8: a NetBIOS scope name (RFC 1001 sections 9 and 14.1).
    Netbios,
}

/// `Dhcp.kindOf`, for configuration codes.
fn kind(code: u8) -> Kind {
    match code {
        1 => Kind::SubnetMask,
        2 => Kind::Word,
        3..=11 => Kind::Addrs(4),
        12 => Kind::HostName,
        13 => Kind::U16Min(0),
        14 => Kind::Text(true),
        15 => Kind::Text(false),
        16 => Kind::Addr,
        17 => Kind::Text(true),
        18 => Kind::Text(false),
        19 | 20 => Kind::Flag,
        21 => Kind::Pairs,
        22 => Kind::U16Min(576),
        23 => Kind::U8Min(1),
        24 => Kind::Word,
        25 => Kind::Plateau,
        26 => Kind::U16Min(68),
        27 => Kind::Flag,
        28 => Kind::Addr,
        29..=31 => Kind::Flag,
        32 => Kind::Addr,
        33 => Kind::Routes,
        34 => Kind::Flag,
        35 => Kind::Word,
        36 => Kind::Flag,
        37 => Kind::U8Min(1),
        38 => Kind::Word,
        39 => Kind::Flag,
        40 => Kind::Text(true),
        41 | 42 => Kind::Addrs(4),
        43 => Kind::Opaque(1),
        44 | 45 => Kind::Addrs(4),
        46 => Kind::NodeType,
        47 => Kind::Netbios,
        48 | 49 => Kind::Addrs(4),
        64 => Kind::Text(true),
        65 => Kind::Addrs(4),
        66 | 67 => Kind::Text(false),
        68 => Kind::Addrs(0),
        69..=76 => Kind::Addrs(4),
        128..=254 => Kind::Opaque(0),
        _ => Kind::Undefined,
    }
}

/// RFC 2132 sections 3 to 9: whether `code` is a configuration option,
/// not pad, end or a section 9 control option (50 to 61).
pub fn configuration_code(code: u8) -> bool {
    if code == 0 {
        return false;
    }
    if code == 255 {
        return false;
    }
    if code < 50 {
        return true;
    }
    code > 61
}

/// The big-endian 16-bit number at `at`.
fn be16(value: &[u8], at: usize) -> u16 {
    value[at] as u16 * 256 + value[at + 1] as u16
}

/// The big-endian 32-bit number at `at`.
pub fn be32(value: &[u8], at: usize) -> u32 {
    be16(value, at) as u32 * 65536 + be16(value, at + 2) as u32
}

/// The length of `value` without its trailing NUL octets (RFC 2132 section 2).
fn stripped(value: &[u8]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < value.len() {
        if value[i] != 0 {
            n = i + 1;
        }
        i += 1;
    }
    n
}

/// Every octet of `value[..n]` is non-zero and below 128 (NVT ASCII without embedded NULs).
fn ascii(value: &[u8], n: usize) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < n {
        let b = value[i];
        ok &= (b > 0) & (b < 128);
        i += 1;
    }
    ok
}

/// RFC 1035 section 2.3.1 preferred-syntax characters: letters, digits,
/// hyphen and the label separator.
fn host_char(x: u8) -> bool {
    if x == 45 {
        return true;
    }
    if x == 46 {
        return true;
    }
    if x < 48 {
        return false;
    }
    if x <= 57 {
        return true;
    }
    if x < 65 {
        return false;
    }
    if x <= 90 {
        return true;
    }
    if x < 97 {
        return false;
    }
    x <= 122
}

/// Every octet of `value[..n]` is a host name character.
fn host_chars(value: &[u8], n: usize) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < n {
        ok &= host_char(value[i]);
        i += 1;
    }
    ok
}

/// `Dhcp.netbiosScopeOk` on `value[..n]`: host name characters, labels of
/// 1 to 63 octets, and an encoded name of at most 255 octets.
fn netbios(value: &[u8], n: usize) -> bool {
    if !host_chars(value, n) {
        return false;
    }
    let mut label = 0usize;
    let mut ok = true;
    let mut i = 0;
    while i < n {
        if value[i] == 46 {
            ok &= (label > 0) & (label <= 63);
            label = 0;
        } else {
            label += 1;
        }
        i += 1;
    }
    if !ok {
        return false;
    }
    if label > 63 {
        return false;
    }
    if n == 0 {
        return true;
    }
    let dot = if value[n - 1] == 46 { 1 } else { 0 };
    n + 35 - dot <= 255
}

/// Section 5.8: no destination of `value` (pairs of addresses) is 0.0.0.0.
fn routes(value: &[u8]) -> bool {
    let mut ok = true;
    let mut at = 0;
    while at + 8 <= value.len() {
        ok &= be32(value, at) != 0;
        at += 8;
    }
    ok
}

/// Section 4.7: every size is at least 68 and none is smaller than the one
/// before it.
fn plateau(value: &[u8]) -> bool {
    let mut ok = true;
    let mut previous = 0u16;
    let mut at = 0;
    while at + 2 <= value.len() {
        let size = be16(value, at);
        ok &= (size >= 68) & (size >= previous);
        previous = size;
        at += 2;
    }
    ok
}

/// Whether `value`, the joined value of configuration code `code`, meets
/// its length and value rules (`Dhcp.Kind.decode` returns a value).
pub fn valid(code: u8, value: &[u8]) -> bool {
    let n = value.len();
    match kind(code) {
        Kind::Undefined => false,
        Kind::SubnetMask => {
            if n == 4 {
                let w = be32(value, 0);
                let inv = !w;
                (w != 0) & ((inv & inv.wrapping_add(1)) == 0)
            } else {
                false
            }
        }
        Kind::Addr => n == 4,
        Kind::Addrs(min) => (n >= min) & (n % 4 == 0),
        Kind::Pairs => (n >= 8) & (n % 8 == 0),
        Kind::Routes => {
            if (n >= 8) & (n % 8 == 0) {
                routes(value)
            } else {
                false
            }
        }
        Kind::Word => n == 4,
        Kind::U16Min(lo) => {
            if n == 2 {
                be16(value, 0) >= lo
            } else {
                false
            }
        }
        Kind::U8Min(lo) => {
            if n == 1 {
                value[0] >= lo
            } else {
                false
            }
        }
        Kind::Flag => {
            if n == 1 {
                value[0] <= 1
            } else {
                false
            }
        }
        Kind::Text(nvt) => {
            let s = stripped(value);
            if s == 0 {
                false
            } else if nvt {
                ascii(value, s)
            } else {
                true
            }
        }
        Kind::Opaque(min) => n >= min,
        Kind::Plateau => {
            if (n >= 2) & (n % 2 == 0) {
                plateau(value)
            } else {
                false
            }
        }
        Kind::NodeType => {
            if n == 1 {
                let t = value[0];
                (t == 1) | (t == 2) | (t == 4) | (t == 8)
            } else {
                false
            }
        }
        Kind::HostName => {
            let s = stripped(value);
            if s == 0 {
                false
            } else {
                host_chars(value, s)
            }
        }
        Kind::Netbios => {
            if n == 0 {
                false
            } else {
                netbios(value, stripped(value))
            }
        }
    }
}
