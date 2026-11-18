//! IPv4 options at a host (RFC 791 3.1; RFC 1122 3.2.1.8, 3.2.2.5, 3.3.5).
//!
//! `h` is a received header of `ihl` octets whose options area is
//! `h[20..ihl]`. The checks read the header in place; stamping writes the
//! changed octets into a draft that already holds the header.

use crate::buffer::Buffer;
use crate::wire::byte_at;

/// The first rule of a Record Route or Source Route option at `at` of
/// length `len` that is broken (`FictionetSpec.Ip.ipv4OptionErrors`), as the
/// offset its Parameter Problem points at; 0 when none is.
fn route_rule(h: &[u8], at: usize, len: usize) -> usize {
    if len < 3 {
        return at + 1;
    }
    if (len - 3) % 4 != 0 {
        return at + 1;
    }
    let pointer = byte_at(h, at + 2) as usize;
    if pointer < 4 {
        return at + 2;
    }
    if pointer > len {
        return 0;
    }
    if pointer % 4 != 0 {
        return at + 2;
    }
    if pointer + 3 > len {
        return at + 2;
    }
    0
}

/// The first rule of a Timestamp option at `at` of length `len` that is
/// broken on arrival, as above.
fn timestamp_rule(h: &[u8], at: usize, len: usize) -> usize {
    if len < 4 {
        return at + 1;
    }
    let pointer = byte_at(h, at + 2) as usize;
    let flags = byte_at(h, at + 3);
    let flag = flags % 16;
    if pointer < 5 {
        return at + 2;
    }
    if (flag != 0) & (flag != 1) & (flag != 3) {
        return at + 3;
    }
    let entry = if flag == 0 { 4 } else { 8 };
    if pointer <= len {
        if (pointer - 5) % entry != 0 {
            return at + 2;
        }
        if pointer + entry - 1 > len {
            return at + 2;
        }
        return 0;
    }
    // The area is full: its overflow count goes up by one, unless it is 15.
    if flags / 16 == 15 {
        return at + 3;
    }
    0
}

/// The first rule the framed option at `at` breaks, or 0.
fn option_rule(h: &[u8], at: usize) -> usize {
    let kind = byte_at(h, at);
    let len = byte_at(h, at + 1) as usize;
    if (kind == 0) | (kind == 1) {
        return 0;
    }
    if kind == 68 {
        return timestamp_rule(h, at, len);
    }
    if (kind == 131) | (kind == 137) | (kind == 7) {
        return route_rule(h, at, len);
    }
    if (kind == 148) & (len != 4) {
        return at + 1;
    }
    0
}

/// The framing fault of the option at `at` (`frameIpv4Options`): a type
/// with no length octet (pointer at the type), or a length below 2 or past
/// the area (pointer at the length); 0 when it is framed.
fn framing_fault(h: &[u8], ihl: usize, at: usize) -> usize {
    let kind = byte_at(h, at);
    if (kind == 0) | (kind == 1) {
        return 0;
    }
    if at + 1 >= ihl {
        return at;
    }
    let len = byte_at(h, at + 1) as usize;
    if len < 2 {
        return at + 1;
    }
    if len > ihl - at {
        return at + 1;
    }
    0
}

/// Where the option after the one at `at` starts: End of Option List ends
/// the options, No Operation is one octet, any other option is its length.
/// Called only on a framed option, whose length is at least 2.
fn option_end(h: &[u8], ihl: usize, at: usize) -> usize {
    let kind = byte_at(h, at);
    if kind == 0 {
        return ihl;
    }
    if kind == 1 {
        return at + 1;
    }
    let len = byte_at(h, at + 1) as usize;
    if len < 2 {
        return ihl;
    }
    at + len
}

/// The earlier of a fault already found and a new one (0 is none).
fn earlier(first: usize, fault: usize) -> usize {
    if first != 0 { first } else { fault }
}

/// `IpSpec.optionsFault4`: the offset a Parameter Problem about the options
/// points at, or none when they are sound. A framing fault anywhere wins;
/// otherwise the first option that breaks a rule gives its first rule.
pub(crate) fn options_fault4(h: &[u8], ihl: usize) -> Option<usize> {
    let mut at = 20;
    let mut first = 0;
    while at < ihl {
        let fault = framing_fault(h, ihl, at);
        if fault != 0 {
            return Some(fault);
        }
        first = earlier(first, option_rule(h, at));
        at = option_end(h, ihl, at);
    }
    if first == 0 { None } else { Some(first) }
}

/// Whether the option at `at` is a source route that is not complete:
/// its pointer is at most its length (RFC 791 3.1, RFC 1122 3.2.1.8(c)).
fn open_route(h: &[u8], at: usize) -> bool {
    let kind = byte_at(h, at);
    let len = byte_at(h, at + 1) as usize;
    let pointer = byte_at(h, at + 2) as usize;
    ((kind == 131) | (kind == 137)) & (pointer <= len)
}

/// `IpSpec.routeOpen4` of options with no fault.
pub(crate) fn route_open4(h: &[u8], ihl: usize) -> bool {
    let mut at = 20;
    let mut open = false;
    while at < ihl {
        open |= open_route(h, at);
        at = option_end(h, ihl, at);
    }
    open
}

/// Whether the option at `at` is a Timestamp this host stamps
/// (`IpSpec.stampArea`): with no address of its own on the interface, only
/// flag 0, which records none.
fn stamped_here(h: &[u8], at: usize, me: bool) -> bool {
    let flag = byte_at(h, at + 3) % 16;
    (byte_at(h, at) == 68) & (me | (flag == 0))
}

/// Whether stamping changes any option: some option is one this host
/// stamps (an unchanged header is handed on as it arrived).
pub(crate) fn stamps4(h: &[u8], ihl: usize, me: bool) -> bool {
    let mut at = 20;
    let mut any = false;
    while at < ihl {
        any |= stamped_here(h, at, me);
        at = option_end(h, ihl, at);
    }
    any
}

/// The four octets of a timestamp: the permitted nonstandard value with the
/// high bit set (RFC 791 3.1), milliseconds of the engine's clock.
fn stamp_octets(now: u64) -> [u8; 4] {
    octets(0x8000_0000 | (now % 0x8000_0000) as u32)
}

/// The four octets of `value`, most significant first.
fn octets(value: u32) -> [u8; 4] {
    [
        (value >> 24) as u8,
        (value >> 16) as u8,
        (value >> 8) as u8,
        value as u8,
    ]
}

/// Writes the one octet `value` into `draft` at `at`.
fn write_octet<B: Buffer>(draft: &mut B::Draft, at: usize, value: u8) {
    let one = [value];
    B::write(draft, at, &one[..1]);
}

/// `IpSpec.reflectOption4` of the Timestamp at `at`, written into `draft`.
fn stamp_one<B: Buffer>(draft: &mut B::Draft, h: &[u8], at: usize, now: u64, me: u32) {
    let len = byte_at(h, at + 1) as usize;
    let pointer = byte_at(h, at + 2) as usize;
    let flags = byte_at(h, at + 3);
    let flag = flags % 16;
    let stamp = stamp_octets(now);
    let source = octets(me);
    if len < pointer {
        let overflow = flags / 16;
        if overflow < 15 {
            write_octet::<B>(draft, at + 3, (overflow + 1) * 16 + flag);
        }
        return;
    }
    if (flag == 0) & (pointer + 3 <= len) {
        B::write(draft, at + pointer - 1, &stamp[..4]);
        write_octet::<B>(draft, at + 2, (pointer + 4) as u8);
        return;
    }
    if (flag == 1) & (pointer + 7 <= len) {
        B::write(draft, at + pointer - 1, &source[..4]);
        B::write(draft, at + pointer + 3, &stamp[..4]);
        write_octet::<B>(draft, at + 2, (pointer + 8) as u8);
        return;
    }
    if (flag == 3) & (pointer + 7 <= len) {
        let named = crate::wire::be32(h, at + pointer - 1);
        if named == me {
            B::write(draft, at + pointer + 3, &stamp[..4]);
            write_octet::<B>(draft, at + 2, (pointer + 8) as u8);
        }
    }
}

/// `IpSpec.stampHeader4`: every Timestamp this host stamps, stamped at
/// `now` with `me` (when it has one) as its address, written into `draft`,
/// which holds the header.
pub(crate) fn stamp4<B: Buffer>(
    draft: &mut B::Draft,
    h: &[u8],
    ihl: usize,
    now: u64,
    me: Option<u32>,
) {
    let mine = me.is_some();
    let address = match me {
        Some(a) => a,
        None => 0,
    };
    let mut at = 20;
    while at < ihl {
        if stamped_here(h, at, mine) {
            stamp_one::<B>(draft, h, at, now, address);
        }
        at = option_end(h, ihl, at);
    }
}
