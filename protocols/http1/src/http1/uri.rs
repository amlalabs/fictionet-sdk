//! The RFC 3986 grammar the request-target and the Host field use.
//!
//! Each function reads one grammar element at a position of a slice, in one
//! forward pass, and gives where the element ends. A slice is cut at the
//! end of the line it belongs to, so the end of the slice ends every
//! element.

use super::class::{
    PathByte, QueryByte, at, is_alpha, is_digit, is_hex, is_name_byte, lower, scan_listed,
};
use fictionet_codec::ascii::Class;

/// Whether `pct-encoded = "%" HEXDIG HEXDIG` is at `from` (`pctEncoded`).
#[inline]
pub(super) fn pct_encoded(bytes: &[u8], from: usize) -> bool {
    if at(bytes, from) != b'%' as u16 {
        return false;
    }
    let high = at(bytes, from.wrapping_add(1));
    let low = at(bytes, from.wrapping_add(2));
    if (high > 255) | (low > 255) {
        return false;
    }
    is_hex(high as u8) & is_hex(low as u8)
}

/// The end of the longest `*( C / pct-encoded )` at `from`.
#[inline]
fn run<C: Class>(bytes: &[u8], from: usize) -> usize {
    let mut end = from;
    let mut going = true;
    while going {
        end = end.wrapping_add(scan_listed::<C>(bytes, end));
        going = pct_encoded(bytes, end);
        if going {
            end = end.wrapping_add(3);
        }
    }
    end
}

/// The end of the longest `*( "/" / pchar )` at `from`: the octets of
/// `path-abempty`, `path-absolute` and `path-rootless` (`pathAbempty`,
/// `segment`, `pchar`).
#[inline]
pub(super) fn path(bytes: &[u8], from: usize) -> usize {
    run::<PathByte>(bytes, from)
}

/// The end of the longest `query = *( pchar / "/" / "?" )` at `from`
/// (`query`).
#[inline]
pub(super) fn query(bytes: &[u8], from: usize) -> usize {
    run::<QueryByte>(bytes, from)
}

/// The end of `[ "?" query ]` at `from`.
#[inline]
fn query_part(bytes: &[u8], from: usize) -> usize {
    if at(bytes, from) == b'?' as u16 {
        return query(bytes, from.wrapping_add(1));
    }
    from
}

/// `origin-form = absolute-path [ "?" query ]` at `from`, with
/// `absolute-path = 1*( "/" segment )` (RFC 9112 3.2.1; `Target.origin`).
/// Gives the end, or nothing when no origin-form starts here.
pub(super) fn origin_form(bytes: &[u8], from: usize) -> Option<usize> {
    if at(bytes, from) != b'/' as u16 {
        return None;
    }
    Some(query_part(bytes, path(bytes, from)))
}

/// The end of the longest `*DIGIT` at `from` (`port`).
#[inline]
pub(super) fn port(bytes: &[u8], from: usize) -> usize {
    let mut end = from;
    let mut going = true;
    while going {
        let byte = at(bytes, end);
        going = (byte < 256) & is_digit(byte as u8);
        if going {
            end = end.wrapping_add(1);
        }
    }
    end
}

/// The end of the longest run of HEXDIG at `from`.
#[inline]
fn hex_run(bytes: &[u8], from: usize) -> usize {
    let mut end = from;
    let mut going = true;
    while going {
        let byte = at(bytes, end);
        going = (byte < 256) & is_hex(byte as u8);
        if going {
            end = end.wrapping_add(1);
        }
    }
    end
}

/// `dec-octet` at `from`: one to three digits, no leading zero on two or
/// three, at most 255 (`decOctet`). Gives the end.
fn dec_octet(bytes: &[u8], from: usize) -> Option<usize> {
    let end = port(bytes, from);
    let count = end.wrapping_sub(from);
    if (count == 0) | (count > 3) {
        return None;
    }
    let first = at(bytes, from);
    if (count > 1) & (first == b'0' as u16) {
        return None;
    }
    if count == 3 {
        let second = at(bytes, from.wrapping_add(1));
        let third = at(bytes, from.wrapping_add(2));
        let value = (first.wrapping_sub(48))
            .wrapping_mul(100)
            .wrapping_add(second.wrapping_sub(48).wrapping_mul(10))
            .wrapping_add(third.wrapping_sub(48));
        if value > 255 {
            return None;
        }
    }
    Some(end)
}

/// `dec-octet "."` at `from`. Gives the end.
fn dec_octet_dot(bytes: &[u8], from: usize) -> Option<usize> {
    match dec_octet(bytes, from) {
        Some(end) => {
            if at(bytes, end) == b'.' as u16 {
                return Some(end.wrapping_add(1));
            }
            None
        }
        None => None,
    }
}

/// `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet` at
/// `from` (`ipv4address`). Gives the end.
pub(super) fn ipv4_address(bytes: &[u8], from: usize) -> Option<usize> {
    let first = match dec_octet_dot(bytes, from) {
        Some(end) => end,
        None => return None,
    };
    let second = match dec_octet_dot(bytes, first) {
        Some(end) => end,
        None => return None,
    };
    let third = match dec_octet_dot(bytes, second) {
        Some(end) => end,
        None => return None,
    };
    dec_octet(bytes, third)
}

/// Where an IPv6 address stands after one more piece.
#[derive(Clone, Copy)]
struct Pieces {
    /// Where the next piece would start.
    at: usize,
    /// 16-bit pieces read; an IPv4 address is two.
    count: usize,
    /// "::" was read.
    compressed: bool,
    /// The address can end here.
    open: bool,
    /// No further piece can follow, or the address is refused.
    done: bool,
    refused: bool,
}

/// One `h16`, with the ":" or "::" after it, or the closing IPv4 address.
fn piece(bytes: &[u8], state: Pieces) -> Pieces {
    let mut next = state;
    let end = hex_run(bytes, state.at);
    let digits = end.wrapping_sub(state.at);
    let after = at(bytes, end);
    if digits == 0 {
        next.done = true;
        next.refused = !state.open;
        return next;
    }
    if after == b'.' as u16 {
        next.done = true;
        next.count = state.count.wrapping_add(2);
        match ipv4_address(bytes, state.at) {
            Some(end) => next.at = end,
            None => next.refused = true,
        }
        return next;
    }
    next.count = state.count.wrapping_add(1);
    if digits > 4 {
        next.done = true;
        next.refused = true;
        return next;
    }
    if after != b':' as u16 {
        next.at = end;
        next.done = true;
        return next;
    }
    if at(bytes, end.wrapping_add(1)) == b':' as u16 {
        next.at = end.wrapping_add(2);
        next.refused = state.compressed;
        next.done = state.compressed;
        next.compressed = true;
        next.open = true;
        return next;
    }
    next.at = end.wrapping_add(1);
    next.open = false;
    next
}

/// `IPv6address` at `from`, the nine alternatives of RFC 3986 3.2.2
/// (`ipv6address`): eight 16-bit pieces, the last two of which may be an
/// IPv4 address, or at most seven with one "::". Gives the end.
pub(super) fn ipv6_address(bytes: &[u8], from: usize) -> Option<usize> {
    let mut state = Pieces {
        at: from,
        count: 0,
        compressed: false,
        open: false,
        done: false,
        refused: false,
    };
    if at(bytes, from) == b':' as u16 {
        if at(bytes, from.wrapping_add(1)) != b':' as u16 {
            return None;
        }
        state.at = from.wrapping_add(2);
        state.compressed = true;
        state.open = true;
    }
    // Nine pieces are already one too many.
    while !state.done & (state.count < 9) {
        state = piece(bytes, state);
    }
    if state.refused | !state.done {
        return None;
    }
    if state.compressed {
        if state.count > 7 {
            return None;
        }
        return Some(state.at);
    }
    if state.count != 8 {
        return None;
    }
    Some(state.at)
}

/// The end of the longest `*( unreserved / sub-delims / ":" )` at `from`.
#[inline]
fn future_run(bytes: &[u8], from: usize) -> usize {
    let mut end = from;
    let mut going = true;
    while going {
        let byte = at(bytes, end);
        going = (byte < 256) & (is_name_byte(byte as u8) | (byte == b':' as u16));
        if going {
            end = end.wrapping_add(1);
        }
    }
    end
}

/// `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )` at
/// `from` (`ipvFuture`). Gives the end.
pub(super) fn ipv_future(bytes: &[u8], from: usize) -> Option<usize> {
    let first = at(bytes, from);
    if (first != b'v' as u16) & (first != b'V' as u16) {
        return None;
    }
    let digits = from.wrapping_add(1);
    let dot = hex_run(bytes, digits);
    if (dot == digits) | (at(bytes, dot) != b'.' as u16) {
        return None;
    }
    let rest = dot.wrapping_add(1);
    let end = future_run(bytes, rest);
    if end == rest {
        return None;
    }
    Some(end)
}

/// `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` at `from`
/// (`ipLiteral`). Gives the end.
pub(super) fn ip_literal(bytes: &[u8], from: usize) -> Option<usize> {
    if at(bytes, from) != b'[' as u16 {
        return None;
    }
    let inner = from.wrapping_add(1);
    let first = at(bytes, inner);
    let address = if (first == b'v' as u16) | (first == b'V' as u16) {
        ipv_future(bytes, inner)
    } else {
        ipv6_address(bytes, inner)
    };
    match address {
        Some(end) => {
            if at(bytes, end) == b']' as u16 {
                return Some(end.wrapping_add(1));
            }
            None
        }
        None => None,
    }
}

/// unreserved / sub-delims.
struct NameByte;
impl Class for NameByte {
    #[inline]
    fn has(byte: u8) -> bool {
        is_name_byte(byte)
    }
}

/// The end of the longest `reg-name = *( unreserved / pct-encoded /
/// sub-delims )` at `from` (`regName`).
#[inline]
pub(super) fn reg_name(bytes: &[u8], from: usize) -> usize {
    run::<NameByte>(bytes, from)
}

/// `host = IP-literal / IPv4address / reg-name` at `from` (`host`). Every
/// IPv4address is a reg-name, so a host is an IP-literal or the longest
/// reg-name. Gives the end.
pub(super) fn host(bytes: &[u8], from: usize) -> Option<usize> {
    if at(bytes, from) == b'[' as u16 {
        return ip_literal(bytes, from);
    }
    Some(reg_name(bytes, from))
}

/// `host [ ":" port ]` at `from`: where the host ends and where the whole
/// ends.
#[derive(Clone, Copy)]
pub(super) struct HostPort {
    pub(super) host_end: usize,
    /// Where the port's digits start; `end` when there is no ":".
    pub(super) port: usize,
    pub(super) end: usize,
    /// A ":" follows the host.
    pub(super) colon: bool,
}

/// `uri-host [ ":" port ]` at `from` (`hostValue`).
pub(super) fn host_port(bytes: &[u8], from: usize) -> Option<HostPort> {
    let host_end = match host(bytes, from) {
        Some(end) => end,
        None => return None,
    };
    if at(bytes, host_end) != b':' as u16 {
        return Some(HostPort {
            host_end,
            port: host_end,
            end: host_end,
            colon: false,
        });
    }
    let digits = host_end.wrapping_add(1);
    Some(HostPort {
        host_end,
        port: digits,
        end: port(bytes, digits),
        colon: true,
    })
}

/// Whether `bytes[from..to]` is `Host = uri-host [ ":" port ]` (RFC 9110
/// 7.2; `hostValue`).
pub(super) fn host_value(bytes: &[u8], from: usize, to: usize) -> bool {
    let line = super::class::part(bytes, 0, to);
    match host_port(line, from) {
        Some(found) => found.end == to,
        None => false,
    }
}

/// Whether the digits `bytes[from..to]` are a valid CONNECT port: not
/// empty, and at most 65535 (`connectPortValid`).
pub(super) fn connect_port(bytes: &[u8], from: usize, to: usize) -> bool {
    if to <= from {
        return false;
    }
    let mut value = 0u32;
    let mut i = from;
    while i < to {
        if value <= 65535 {
            value = value
                .wrapping_mul(10)
                .wrapping_add((at(bytes, i) as u32).wrapping_sub(48));
        }
        i = i.wrapping_add(1);
    }
    value <= 65535
}

/// An `authority = [ userinfo "@" ] host [ ":" port ]` (`Authority`).
#[derive(Clone, Copy)]
pub(super) struct Authority {
    /// A userinfo and its "@" come first.
    pub(super) userinfo: bool,
    pub(super) host_start: usize,
    pub(super) host_end: usize,
    pub(super) end: usize,
}

/// What the octets before an "@", or before the end of a host and port
/// with no "@", came to.
#[derive(Clone, Copy)]
struct Lead {
    end: usize,
    /// Where the first ":" is; `end` when there is none.
    colon: usize,
    /// Every octet after the first ":" is a digit.
    digits: bool,
}

/// The longest `*( unreserved / pct-encoded / sub-delims / ":" )` at
/// `from`: a userinfo, or a reg-name and port (`userinfo`, `regName`,
/// `port`).
fn lead(bytes: &[u8], from: usize) -> Lead {
    let mut end = from;
    let mut colon = from;
    let mut seen = false;
    let mut digits = true;
    let mut going = true;
    while going {
        let byte = at(bytes, end);
        going = false;
        if byte == b':' as u16 {
            if !seen {
                colon = end;
            } else {
                digits = false;
            }
            seen = true;
            end = end.wrapping_add(1);
            going = true;
        } else if byte < 256 {
            if is_name_byte(byte as u8) {
                digits &= !seen | is_digit(byte as u8);
                end = end.wrapping_add(1);
                going = true;
            } else if pct_encoded(bytes, end) {
                digits &= !seen;
                end = end.wrapping_add(3);
                going = true;
            }
        }
    }
    if !seen {
        colon = end;
    }
    Lead { end, colon, digits }
}

/// `authority` at `from` (RFC 3986 3.2; `Authority.Valid`).
pub(super) fn authority(bytes: &[u8], from: usize) -> Option<Authority> {
    let mut userinfo = false;
    let mut start = from;
    if at(bytes, from) != b'[' as u16 {
        let first = lead(bytes, from);
        if at(bytes, first.end) != b'@' as u16 {
            if !first.digits {
                return None;
            }
            return Some(Authority {
                userinfo: false,
                host_start: from,
                host_end: first.colon,
                end: first.end,
            });
        }
        userinfo = true;
        start = first.end.wrapping_add(1);
    }
    match host_port(bytes, start) {
        Some(found) => Some(Authority {
            userinfo,
            host_start: start,
            host_end: found.host_end,
            end: found.end,
        }),
        None => None,
    }
}

/// An `absolute-URI` (`AbsUri`).
#[derive(Clone, Copy)]
pub(super) struct Absolute {
    /// One past the scheme; the ":" is here.
    pub(super) scheme_end: usize,
    /// The URI has "//" and an authority.
    pub(super) has_authority: bool,
    pub(super) authority: Authority,
    pub(super) end: usize,
}

/// The end of `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` at
/// `from` (`scheme`); `from` when there is none.
fn scheme(bytes: &[u8], from: usize) -> usize {
    let first = at(bytes, from);
    if first > 255 {
        return from;
    }
    if !is_alpha(first as u8) {
        return from;
    }
    let mut end = from.wrapping_add(1);
    let mut going = true;
    while going {
        let byte = at(bytes, end);
        going = false;
        if byte < 256 {
            let byte = byte as u8;
            going =
                is_alpha(byte) | is_digit(byte) | (byte == b'+') | (byte == b'-') | (byte == b'.');
        }
        if going {
            end = end.wrapping_add(1);
        }
    }
    end
}

/// `absolute-form = absolute-URI = scheme ":" hier-part [ "?" query ]` at
/// `from`, with `hier-part = "//" authority path-abempty / path-absolute /
/// path-rootless / path-empty` (RFC 9112 3.2.2, RFC 3986 4.3;
/// `AbsUri.Valid`).
pub(super) fn absolute_form(bytes: &[u8], from: usize) -> Option<Absolute> {
    let scheme_end = scheme(bytes, from);
    if (scheme_end == from) | (at(bytes, scheme_end) != b':' as u16) {
        return None;
    }
    let hier = scheme_end.wrapping_add(1);
    let none = Authority {
        userinfo: false,
        host_start: hier,
        host_end: hier,
        end: hier,
    };
    let slashes =
        (at(bytes, hier) == b'/' as u16) & (at(bytes, hier.wrapping_add(1)) == b'/' as u16);
    if !slashes {
        // path-absolute, path-rootless or path-empty: any path that does
        // not start with "//".
        return Some(Absolute {
            scheme_end,
            has_authority: false,
            authority: none,
            end: query_part(bytes, path(bytes, hier)),
        });
    }
    let found = match authority(bytes, hier.wrapping_add(2)) {
        Some(found) => found,
        None => return None,
    };
    // path-abempty is empty or starts with "/".
    let mut end = found.end;
    if at(bytes, end) == b'/' as u16 {
        end = path(bytes, end);
    }
    Some(Absolute {
        scheme_end,
        has_authority: true,
        authority: found,
        end: query_part(bytes, end),
    })
}

/// Whether the scheme `bytes[from..to]` is "http" or "https", in any case
/// (`AbsUri.isHttpOrHttps`).
pub(super) fn http_scheme(bytes: &[u8], from: usize, to: usize) -> bool {
    let length = to.wrapping_sub(from);
    if (length != 4) & (length != 5) {
        return false;
    }
    let word = (lower(at(bytes, from) as u8) == b'h')
        & (lower(at(bytes, from.wrapping_add(1)) as u8) == b't')
        & (lower(at(bytes, from.wrapping_add(2)) as u8) == b't')
        & (lower(at(bytes, from.wrapping_add(3)) as u8) == b'p');
    if length == 4 {
        return word;
    }
    word & (lower(at(bytes, from.wrapping_add(4)) as u8) == b's')
}
