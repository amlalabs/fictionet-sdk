//! The IPv4 options of an Echo Reply (RFC 1122 3.2.2.6: "If a Record Route
//! and/or Time Stamp option is received in an ICMP Echo Request, this
//! option (these options) SHOULD be updated to include the current host and
//! included in the IP header of the Echo Reply message, without
//! "truncation". Thus, the recorded route will be for the entire round
//! trip. If a Source Route option is received in an ICMP Echo Request, the
//! return route MUST be reversed and used as a Source Route option for the
//! Echo Reply message").

use fictionet_interface_datagrams::Options4;

/// Octet `at` of `h`, zero past its end.
pub fn byte_at(h: &[u8], at: usize) -> u8 {
    match h.get(at) {
        Some(b) => *b,
        None => 0,
    }
}

/// Octets `at .. at + 4` of `h`, most significant first.
pub fn be32(h: &[u8], at: usize) -> u32 {
    (u32::from(byte_at(h, at)) << 24)
        | (u32::from(byte_at(h, at + 1)) << 16)
        | (u32::from(byte_at(h, at + 2)) << 8)
        | u32::from(byte_at(h, at + 3))
}

/// The four octets of `value`, most significant first.
const fn octets(value: u32) -> [u8; 4] {
    [
        (value >> 24) as u8,
        (value >> 16) as u8,
        (value >> 8) as u8,
        value as u8,
    ]
}

/// A timestamp: the permitted nonstandard value with the high bit set (RFC
/// 791 3.1), milliseconds of the clock.
pub const fn stamp(now: u64) -> u32 {
    0x8000_0000 | (now % 0x8000_0000) as u32
}

/// Where the option after the one at `at` starts in the options `h[..end]`:
/// End of Option List ends the area, No Operation is one octet, any other
/// option its length (at least two).
fn option_end(h: &[u8], end: usize, at: usize) -> usize {
    let kind = byte_at(h, at);
    if kind == 0 {
        return end;
    }
    if kind == 1 {
        return at + 1;
    }
    let len = byte_at(h, at + 1) as usize;
    if (len < 2) | (at + len > end) {
        return end;
    }
    at + len
}

/// The first option of kind `kind` in the options `h`, as its offset and
/// length.
fn find(h: &[u8], kind: u8) -> Option<(usize, usize)> {
    let end = h.len();
    let mut at = 0;
    while at < end {
        if byte_at(h, at) == kind {
            return Some((at, byte_at(h, at + 1) as usize));
        }
        at = option_end(h, end, at);
    }
    None
}

/// The options being built, at most 40 octets.
struct Reflected {
    out: Options4,
}

impl Reflected {
    /// Appends `value`; a full area takes nothing more.
    const fn push(&mut self, value: u8) {
        let len = self.out.len as usize;
        if len < 40 {
            self.out.octets[len] = value;
            self.out.len += 1;
        }
    }

    const fn push32(&mut self, value: u32) {
        let o = octets(value);
        self.push(o[0]);
        self.push(o[1]);
        self.push(o[2]);
        self.push(o[3]);
    }

    fn copy(&mut self, h: &[u8], at: usize, len: usize) {
        let mut k = 0;
        while k < len {
            self.push(byte_at(h, at + k));
            k += 1;
        }
    }

    const fn set(&mut self, at: usize, value: u8) {
        if at < 40 {
            self.out.octets[at] = value;
        }
    }

    const fn set32(&mut self, at: usize, value: u32) {
        let o = octets(value);
        let mut k = 0;
        while k < 4 {
            self.set(at + k, o[k]);
            k += 1;
        }
    }
}

/// The first source route, Loose or Strict, of the options `h`.
fn first_route(h: &[u8]) -> Option<(usize, usize)> {
    let loose = find(h, 131);
    let strict = find(h, 137);
    match (loose, strict) {
        (Some(l), Some(s)) => {
            if l.0 < s.0 {
                Some(l)
            } else {
                Some(s)
            }
        }
        (Some(l), None) => Some(l),
        (None, s) => s,
    }
}

/// The return route of the source route of `len` octets at `at`, from
/// `sender`: the recorded gateways without a leading `sender`, reversed. The
/// first becomes the reply's destination (returned); the option holds the
/// rest and then `sender`. With no gateway the reply goes to `sender` and
/// the option is empty (length 3, pointer 4).
fn return_route(h: &[u8], at: usize, len: usize, sender: u32, out: &mut Reflected) -> u32 {
    let count = if len >= 3 { (len - 3) / 4 } else { 0 };
    #[allow(
        clippy::bool_to_int_with_if,
        reason = "`From<bool>` is not in Aeneas's library: an `if` translates."
    )]
    let skip = if (count > 0) & (be32(h, at + 3) == sender) {
        1
    } else {
        0
    };
    let kind = byte_at(h, at);
    if count == skip {
        out.push(kind);
        out.push(3);
        out.push(4);
        return sender;
    }
    let gateways = count - skip;
    out.push(kind);
    out.push((3 + 4 * gateways) as u8);
    out.push(4);
    let mut k = count - 1;
    while k > skip {
        out.push32(be32(h, at + 3 + 4 * (k - 1)));
        k -= 1;
    }
    out.push32(sender);
    be32(h, at + 3 + 4 * (count - 1))
}

/// The Timestamp option of `len` octets at `at` of `h`, copied into `out`
/// and stamped by this host at `now` with `me` as its address (RFC 791 3.1):
/// a full area counts an overflow; flag 0 records a timestamp, flag 1 the
/// address and a timestamp, flag 3 a timestamp where the area names `me`.
fn stamped_timestamp(h: &[u8], at: usize, len: usize, now: u64, me: u32, out: &mut Reflected) {
    let start = out.out.len as usize;
    out.copy(h, at, len);
    let pointer = byte_at(h, at + 2) as usize;
    let flags = byte_at(h, at + 3);
    let flag = flags % 16;
    if pointer < 5 {
        return;
    }
    if len < pointer {
        let overflow = flags / 16;
        if overflow < 15 {
            out.set(start + 3, (overflow + 1) * 16 + flag);
        }
        return;
    }
    if (flag == 0) & (pointer + 3 <= len) {
        out.set32(start + pointer - 1, stamp(now));
        out.set(start + 2, (pointer + 4) as u8);
        return;
    }
    if (flag == 1) & (pointer + 7 <= len) {
        out.set32(start + pointer - 1, me);
        out.set32(start + pointer + 3, stamp(now));
        out.set(start + 2, (pointer + 8) as u8);
        return;
    }
    if (flag == 3) & (pointer + 7 <= len) & (be32(h, at + pointer - 1) == me) {
        out.set32(start + pointer + 3, stamp(now));
        out.set(start + 2, (pointer + 8) as u8);
    }
}

/// The options of an Echo Reply to the request whose options IP passed up
/// are `h` (every option but No Operation and End of Option List, RFC 1122
/// 3.2.1.8), from `sender`, answered by `me` at `now`, and the reply's
/// destination: the
/// return route of the first source route, the first Record Route with `me`
/// recorded, and the first Timestamp stamped by this host.
pub fn echo_options4(h: &[u8], sender: u32, me: u32, now: u64) -> (Options4, u32) {
    let mut out = Reflected {
        out: Options4::NONE,
    };
    let destination = match first_route(h) {
        Some((at, len)) => return_route(h, at, len, sender, &mut out),
        None => sender,
    };
    if let Some((at, len)) = find(h, 7) {
        let start = out.out.len as usize;
        out.copy(h, at, len);
        let pointer = byte_at(h, at + 2) as usize;
        if (pointer >= 4) & (pointer + 3 <= len) {
            out.set32(start + pointer - 1, me);
            out.set(start + 2, (pointer + 4) as u8);
        }
    }
    if let Some((at, len)) = find(h, 68) {
        stamped_timestamp(h, at, len, now, me, &mut out);
    }
    (out.out, destination)
}
