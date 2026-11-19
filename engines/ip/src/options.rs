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
/// broken, as above. On arrival (`sending` false) a pointer with no room for
/// a whole entry and a full area whose overflow is 15 are faults too; on the
/// wire they are not (`ipv4OptionErrors` with `sending`).
fn timestamp_rule(h: &[u8], at: usize, len: usize, sending: bool) -> usize {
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
        if !sending & (pointer + entry - 1 > len) {
            return at + 2;
        }
        return 0;
    }
    // The area is full: its overflow count goes up by one, unless it is 15.
    if !sending & (flags / 16 == 15) {
        return at + 3;
    }
    0
}

/// The first rule the framed option at `at` breaks, or 0.
fn option_rule(h: &[u8], at: usize, sending: bool) -> usize {
    let kind = byte_at(h, at);
    let len = byte_at(h, at + 1) as usize;
    if (kind == 0) | (kind == 1) {
        return 0;
    }
    if kind == 68 {
        return timestamp_rule(h, at, len, sending);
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
        first = earlier(first, option_rule(h, at, false));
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

/// The kinds that appear at most once (`Ipv4Option.onceKind`), one bit each:
/// Security (130 of length 11), Loose and Strict Source Route, Record Route,
/// Stream Identifier (136 of length 4) and Timestamp.
fn once_bit(h: &[u8], at: usize) -> u8 {
    let kind = byte_at(h, at);
    let len = byte_at(h, at + 1);
    if (kind == 130) & (len == 11) {
        return 1;
    }
    if kind == 131 {
        return 2;
    }
    if kind == 137 {
        return 4;
    }
    if kind == 7 {
        return 8;
    }
    if (kind == 136) & (len == 4) {
        return 16;
    }
    if kind == 68 {
        return 32;
    }
    0
}

/// The Security levels a host may send (`FictionetSpec.Ip.Ipv4SecurityLevel`,
/// RFC 791 3.1).
fn security_level(level: u16) -> bool {
    (level == 0x0000)
        | (level == 0xf135)
        | (level == 0x789a)
        | (level == 0xbc4d)
        | (level == 0x5e26)
        | (level == 0xaf13)
        | (level == 0xd788)
        | (level == 0x6bc5)
        | (level == 0x35e2)
        | (level == 0x9af1)
        | (level == 0x4d78)
        | (level == 0x24bd)
        | (level == 0x135e)
        | (level == 0x89af)
        | (level == 0xc4d6)
        | (level == 0xe26b)
}

/// Whether the option at `at` may not be sent for what it is rather than
/// how it is framed: a Security option that is not of length 11 with an
/// assigned level (`SendOptions4`), or a Stream Identifier, which is
/// obsolete (`Sendable4`, RFC 1122 3.2.1.8(b)).
fn unsendable(h: &[u8], at: usize) -> bool {
    let kind = byte_at(h, at);
    let len = byte_at(h, at + 1);
    if kind == 136 {
        return true;
    }
    if kind == 130 {
        if len != 11 {
            return true;
        }
        return !security_level(crate::wire::be16(h, at + 2));
    }
    false
}

/// Whether some octet of `h[from..end]` is not zero.
fn nonzero(h: &[u8], from: usize, end: usize) -> bool {
    let mut at = from;
    let mut any = false;
    while at < end {
        any |= byte_at(h, at) != 0;
        at += 1;
    }
    any
}

/// Whether the options area `h[20..end]`, as it goes on the wire, may be
/// sent (`IpSpec.SendOptions4` with the option rules of `Sendable4`): it
/// frames, no option breaks a rule in sender mode, no kind that appears at
/// most once appears twice, there is not a second source route (RFC 1122
/// 3.2.1.8(c)), the padding after End of Option List is zero, every
/// Security option carries an assigned level, and there is no Stream
/// Identifier. Each option is checked against the kinds seen before it.
pub(crate) fn sendable_options4(h: &[u8], end: usize) -> bool {
    let mut at = 20;
    let mut seen = 0u8;
    let mut bad = false;
    while at < end {
        if framing_fault(h, end, at) != 0 {
            bad = true;
            at = end;
        } else if byte_at(h, at) == 0 {
            bad |= nonzero(h, at + 1, end);
            at = end;
        } else {
            bad |= option_rule(h, at, true) != 0;
            bad |= unsendable(h, at);
            let bit = once_bit(h, at);
            bad |= seen & bit != 0;
            bad |= (bit & 6 != 0) & (seen & 6 != 0);
            seen |= bit;
            at = option_end(h, end, at);
        }
    }
    !bad
}

/// Whether the options area `h[20..end]` holds a Strict Source Route.
pub(crate) fn strict_route4(h: &[u8], end: usize) -> bool {
    let mut at = 20;
    let mut strict = false;
    while at < end {
        strict |= byte_at(h, at) == 137;
        at = option_end(h, end, at);
    }
    strict
}

/// Whether the option at `at` is a Timestamp the originating host stamps
/// (`IpSpec.stampArea` with `fresh`): nothing recorded yet, pointer 5. It
/// must lie inside the area; one that does not cannot frame, and such an
/// area is never sent.
fn fresh_here(h: &[u8], at: usize, end: usize) -> bool {
    let len = byte_at(h, at + 1) as usize;
    (byte_at(h, at) == 68) & (byte_at(h, at + 2) == 5) & (len >= 4) & (at + len <= end)
}

/// Writes the one octet `value` into `out` at `at`.
fn put8(out: &mut [u8; 72], at: usize, value: u8) {
    out[at] = value;
}

/// Writes the four octets of `value` into `out` at `at`.
fn put_octets(out: &mut [u8; 72], at: usize, value: [u8; 4]) {
    out[at] = value[0];
    out[at + 1] = value[1];
    out[at + 2] = value[2];
    out[at + 3] = value[3];
}

/// `IpSpec.reflectOption4` at `now` of the Timestamp at `at` in the header
/// being written, whose pointer is 5, with `me` as this host's address.
fn stamp_fresh(out: &mut [u8; 72], at: usize, now: u64, me: u32) {
    let len = out[at + 1] as usize;
    let flags = out[at + 3];
    let flag = flags % 16;
    let stamp = stamp_octets(now);
    if len < 5 {
        let overflow = flags / 16;
        if overflow < 15 {
            put8(out, at + 3, (overflow + 1) * 16 + flag);
        }
        return;
    }
    if (flag == 0) & (8 <= len) {
        put_octets(out, at + 4, stamp);
        put8(out, at + 2, 9);
        return;
    }
    if (flag == 1) & (12 <= len) {
        put_octets(out, at + 4, octets(me));
        put_octets(out, at + 8, stamp);
        put8(out, at + 2, 13);
        return;
    }
    if (flag == 3) & (12 <= len) {
        let named = crate::wire::be32(&out[..], at + 4);
        if named == me {
            put_octets(out, at + 8, stamp);
            put8(out, at + 2, 13);
        }
    }
}

/// `IpSpec.paddedOptions4`: writes `asked` into `out` from octet 20, zero
/// padded to a multiple of four octets. Returns where the header ends.
/// `asked` holds at most 40 octets.
pub(crate) fn pad_options4(out: &mut [u8; 72], asked: &[u8]) -> usize {
    let end = 20 + asked.len().div_ceil(4) * 4;
    let mut k = 0;
    while k < end - 20 {
        out[20 + k] = byte_at(asked, k);
        k += 1;
    }
    end
}

/// `IpSpec.wireOptions4`: the padded area (`pad_options4`) with every
/// Timestamp in which nothing is recorded stamped at `now` with `me`. The
/// walk covers the padding too: an option's length octet, not the octets
/// asked, says where it ends on the wire (RFC 791 3.1). Returns where the
/// header ends. `asked` holds at most 40 octets.
pub(crate) fn put_options4(out: &mut [u8; 72], asked: &[u8], now: u64, me: u32) -> usize {
    let end = pad_options4(out, asked);
    let mut at = 20;
    while at < end {
        if fresh_here(&out[..], at, end) {
            stamp_fresh(out, at, now, me);
        }
        at = option_end(&out[..], end, at);
    }
    end
}

/// The first option of kind `kind` in the options area `h[20..end]`, as
/// its offset and length (`(options4 h).find?`), or none.
pub(crate) fn find_option4(h: &[u8], end: usize, kind: u8) -> Option<(usize, usize)> {
    let mut at = 20;
    let mut found = None;
    while at < end {
        if found.is_none() & (byte_at(h, at) == kind) {
            found = Some((at, byte_at(h, at + 1) as usize));
        }
        at = option_end(h, end, at);
    }
    found
}

/// The options of an Echo Reply being built, at most 40 octets.
pub(crate) struct Reflected {
    pub bytes: [u8; 40],
    pub len: usize,
}

impl Reflected {
    /// Appends `value`; an area already full takes nothing more.
    fn push(&mut self, value: u8) {
        if self.len < 40 {
            self.bytes[self.len] = value;
            self.len += 1;
        }
    }

    /// Appends the four octets of `value`.
    fn push32(&mut self, value: u32) {
        let o = octets(value);
        self.push(o[0]);
        self.push(o[1]);
        self.push(o[2]);
        self.push(o[3]);
    }

    /// Appends the `len` octets of `h` from `at`.
    fn copy(&mut self, h: &[u8], at: usize, len: usize) {
        let mut k = 0;
        while k < len {
            self.push(byte_at(h, at + k));
            k += 1;
        }
    }
}

/// The first source route of the options area `h[20..end]`, Loose or
/// Strict, as its offset and length (`(options4 h).find? sourceRoute`).
fn first_route4(h: &[u8], end: usize) -> Option<(usize, usize)> {
    let loose = find_option4(h, end, 131);
    let strict = find_option4(h, end, 137);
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

/// `IpSpec.returnRoute4` and `returnRouteBytes4` of the source route of
/// `len` octets at `at` in `h`, from `sender`: the recorded gateways without
/// a leading `sender`, reversed. The first becomes the reply's destination
/// (returned); the option, written into `out`, holds the rest and then
/// `sender`. With no gateway the reply goes to `sender` and the option is
/// empty (length 3, pointer 4).
fn return_route4(h: &[u8], at: usize, len: usize, sender: u32, out: &mut Reflected) -> u32 {
    let count = if len >= 3 { (len - 3) / 4 } else { 0 };
    let skip = if (count > 0) & (crate::wire::be32(h, at + 3) == sender) {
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
    // Gateways `skip .. count`, reversed; the last recorded is the first hop.
    let mut k = count - 1;
    while k > skip {
        out.push32(crate::wire::be32(h, at + 3 + 4 * (k - 1)));
        k -= 1;
    }
    out.push32(sender);
    crate::wire::be32(h, at + 3 + 4 * (count - 1))
}

/// `IpSpec.echoOptions4` and the destination of `IpSpec.echoReply4`: the
/// options of an Echo Reply to the request whose (stamped) header is `h`,
/// from `sender`, answered by `me`. The return route of the first
/// source route, the first Record Route with `me` recorded
/// (`reflectOption4`), and the first Timestamp as it stands.
pub(crate) fn echo_options4(h: &[u8], sender: u32, me: u32) -> (Reflected, u32) {
    let end = h.len();
    let mut out = Reflected {
        bytes: [0u8; 40],
        len: 0,
    };
    let destination = match first_route4(h, end) {
        Some((at, len)) => return_route4(h, at, len, sender, &mut out),
        None => sender,
    };
    if let Some((at, len)) = find_option4(h, end, 7) {
        let start = out.len;
        out.copy(h, at, len);
        let pointer = byte_at(h, at + 2) as usize;
        if pointer + 3 <= len {
            let o = octets(me);
            let mut k = 0;
            while k < 4 {
                let i = start + pointer - 1 + k;
                if i < 40 {
                    out.bytes[i] = o[k];
                }
                k += 1;
            }
            if start + 2 < 40 {
                out.bytes[start + 2] = (pointer + 4) as u8;
            }
        }
    }
    if let Some((at, len)) = find_option4(h, end, 68) {
        out.copy(h, at, len);
    }
    (out, destination)
}
