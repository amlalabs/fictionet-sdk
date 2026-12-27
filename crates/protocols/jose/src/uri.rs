//! The `URI` production of RFC 3986 §3 (the collected grammar of Appendix A),
//! which RFC 7519 §2 requires of a `StringOrURI` value that contains `:`.
//!
//! The recognizer reads the octets of a string value after JSON escape
//! processing. Every production is split at a delimiter that the part
//! before it cannot contain, so each part is a run of one character class.

/// The character classes of the productions that are runs of characters.
#[derive(Clone, Copy)]
enum Class {
    /// `ALPHA / DIGIT / "+" / "-" / "."`, after the first scheme letter.
    Scheme,
    /// `unreserved / pct-encoded / sub-delims / ":"`.
    Userinfo,
    /// `unreserved / pct-encoded / sub-delims`.
    RegName,
    /// `pchar / "/"`: path segments and the slashes between them.
    Path,
    /// `pchar / "/" / "?"`: a query or a fragment.
    Query,
    /// `DIGIT`: a port.
    Digit,
    /// `HEXDIG`: the version of an `IPvFuture`.
    Hex,
    /// `unreserved / sub-delims / ":"`: the body of an `IPvFuture`.
    Future,
}

const fn is_alpha(octet: u8) -> bool {
    (octet >= b'A') & (octet <= b'Z') | (octet >= b'a') & (octet <= b'z')
}

const fn is_digit(octet: u8) -> bool {
    (octet >= b'0') & (octet <= b'9')
}

const fn is_hex(octet: u8) -> bool {
    is_digit(octet) | (octet >= b'A') & (octet <= b'F') | (octet >= b'a') & (octet <= b'f')
}

const fn is_unreserved(octet: u8) -> bool {
    is_alpha(octet)
        | is_digit(octet)
        | (octet == b'-')
        | (octet == b'.')
        | (octet == b'_')
        | (octet == b'~')
}

const fn is_sub_delim(octet: u8) -> bool {
    (octet == b'!')
        | (octet == b'$')
        | (octet == b'&')
        | (octet == b'\'')
        | (octet == b'(')
        | (octet == b')')
        | (octet == b'*')
        | (octet == b'+')
        | (octet == b',')
        | (octet == b';')
        | (octet == b'=')
}

const fn is_pchar(octet: u8) -> bool {
    is_unreserved(octet) | is_sub_delim(octet) | (octet == b':') | (octet == b'@')
}

/// Whether the octet is a plain (not percent-encoded) character of the class.
const fn plain(class: Class, octet: u8) -> bool {
    match class {
        Class::Scheme => {
            is_alpha(octet) | is_digit(octet) | (octet == b'+') | (octet == b'-') | (octet == b'.')
        }
        Class::Userinfo | Class::Future => {
            is_unreserved(octet) | is_sub_delim(octet) | (octet == b':')
        }
        Class::RegName => is_unreserved(octet) | is_sub_delim(octet),
        Class::Path => is_pchar(octet) | (octet == b'/'),
        Class::Query => is_pchar(octet) | (octet == b'/') | (octet == b'?'),
        Class::Digit => is_digit(octet),
        Class::Hex => is_hex(octet),
    }
}

/// Whether the class admits `pct-encoded`.
const fn escapes(class: Class) -> bool {
    matches!(
        class,
        Class::Userinfo | Class::RegName | Class::Path | Class::Query
    )
}

/// The first position in `start..end` that holds `octet`, or `end`.
const fn find(text: &[u8], start: usize, end: usize, octet: u8) -> usize {
    let mut at = start;
    while at < end {
        if text[at] == octet {
            return at;
        }
        at += 1;
    }
    end
}

/// Whether `text[start..end]` is `*( plain / pct-encoded )` for the class,
/// with `pct-encoded = "%" HEXDIG HEXDIG` where the class admits it.
const fn run(text: &[u8], start: usize, end: usize, class: Class) -> bool {
    let mut at = start;
    while at < end {
        let octet = text[at];
        if octet == b'%' {
            if !escapes(class) {
                return false;
            }
            if end - at < 3 {
                return false;
            }
            if !is_hex(text[at + 1]) {
                return false;
            }
            if !is_hex(text[at + 2]) {
                return false;
            }
            at += 3;
        } else {
            if !plain(class, octet) {
                return false;
            }
            at += 1;
        }
    }
    true
}

/// `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` over `text[..end]`.
const fn scheme(text: &[u8], end: usize) -> bool {
    if end == 0 {
        return false;
    }
    if !is_alpha(text[0]) {
        return false;
    }
    run(text, 1, end, Class::Scheme)
}

/// `dec-octet` over `text[start..end]`.
const fn dec_octet(text: &[u8], start: usize, end: usize) -> bool {
    if !run(text, start, end, Class::Digit) {
        return false;
    }
    let size = end - start;
    if size == 1 {
        return true;
    }
    if size == 2 {
        return text[start] != b'0';
    }
    if size != 3 {
        return false;
    }
    let first = text[start];
    if first == b'1' {
        return true;
    }
    if first != b'2' {
        return false;
    }
    let second = text[start + 1];
    if second < b'5' {
        return true;
    }
    if second != b'5' {
        return false;
    }
    text[start + 2] <= b'5'
}

/// `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet`.
const fn ipv4(text: &[u8], start: usize, end: usize) -> bool {
    let first = find(text, start, end, b'.');
    if first == end {
        return false;
    }
    let second = find(text, first + 1, end, b'.');
    if second == end {
        return false;
    }
    let third = find(text, second + 1, end, b'.');
    if third == end {
        return false;
    }
    if !dec_octet(text, start, first) {
        return false;
    }
    if !dec_octet(text, first + 1, second) {
        return false;
    }
    if !dec_octet(text, second + 1, third) {
        return false;
    }
    dec_octet(text, third + 1, end)
}

/// `h16 = 1*4HEXDIG`.
const fn h16(text: &[u8], start: usize, end: usize) -> bool {
    if end <= start {
        return false;
    }
    if end - start > 4 {
        return false;
    }
    run(text, start, end, Class::Hex)
}

/// What may end a colon-separated list of pieces.
#[derive(Clone, Copy)]
enum Last {
    /// Only an `h16`.
    H16,
    /// An `h16` or an `IPv4address`, which counts as two pieces.
    Ls32,
}

/// The count after the last piece `text[start..end]` of a list that has
/// `count` pieces before it.
const fn last_piece(
    text: &[u8],
    start: usize,
    end: usize,
    last: Last,
    count: usize,
) -> Option<usize> {
    if h16(text, start, end) {
        return Some(count + 1);
    }
    if !matches!(last, Last::Ls32) {
        return None;
    }
    if ipv4(text, start, end) {
        return Some(count + 2);
    }
    None
}

/// The number of pieces of `text[start..end]` read as `h16` separated by
/// single colons, the last of which may be an `IPv4address` as `last`
/// allows. An empty range has none. `None` when it is not such a list.
const fn pieces(text: &[u8], start: usize, end: usize, last: Last) -> Option<usize> {
    if start == end {
        return Some(0);
    }
    let mut at = start;
    let mut count = 0;
    while at < end {
        let stop = find(text, at, end, b':');
        if stop == end {
            return last_piece(text, at, end, last, count);
        }
        if !h16(text, at, stop) {
            return None;
        }
        count += 1;
        at = stop + 1;
    }
    None
}

/// The first position in `start..end` that starts `"::"`, or `end`.
const fn find_double_colon(text: &[u8], start: usize, end: usize) -> usize {
    let mut at = start;
    while at + 1 < end {
        if (text[at] == b':') & (text[at + 1] == b':') {
            return at;
        }
        at += 1;
    }
    end
}

/// `IPv6address`: eight pieces, or fewer around one `"::"`.
const fn ipv6(text: &[u8], start: usize, end: usize) -> bool {
    let double = find_double_colon(text, start, end);
    if double == end {
        return matches!(pieces(text, start, end, Last::Ls32), Some(8));
    }
    let Some(left) = pieces(text, start, double, Last::H16) else {
        return false;
    };
    let Some(right) = pieces(text, double + 2, end, Last::Ls32) else {
        return false;
    };
    left + right <= 7
}

/// `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`.
const fn ip_future(text: &[u8], start: usize, end: usize) -> bool {
    if end <= start {
        return false;
    }
    let v = text[start];
    if (v != b'v') & (v != b'V') {
        return false;
    }
    let dot = find(text, start + 1, end, b'.');
    if dot == start + 1 {
        return false;
    }
    if end - dot < 2 {
        return false;
    }
    if !run(text, start + 1, dot, Class::Hex) {
        return false;
    }
    run(text, dot + 1, end, Class::Future)
}

/// `IPv6address / IPvFuture`, inside the brackets of an `IP-literal`.
const fn ip_inner(text: &[u8], start: usize, end: usize) -> bool {
    if ipv6(text, start, end) {
        return true;
    }
    ip_future(text, start, end)
}

/// `host [ ":" port ]` after any `userinfo "@"`.
const fn host_port(text: &[u8], start: usize, end: usize) -> bool {
    if start == end {
        return true;
    }
    if text[start] == b'[' {
        let close = find(text, start, end, b']');
        if close == end {
            return false;
        }
        if !ip_inner(text, start + 1, close) {
            return false;
        }
        if close + 1 == end {
            return true;
        }
        if text[close + 1] != b':' {
            return false;
        }
        return run(text, close + 2, end, Class::Digit);
    }
    let colon = find(text, start, end, b':');
    if !run(text, start, colon, Class::RegName) {
        return false;
    }
    if colon == end {
        return true;
    }
    run(text, colon + 1, end, Class::Digit)
}

/// `authority = [ userinfo "@" ] host [ ":" port ]`.
const fn authority(text: &[u8], start: usize, end: usize) -> bool {
    let at_sign = find(text, start, end, b'@');
    if at_sign == end {
        return host_port(text, start, end);
    }
    if !run(text, start, at_sign, Class::Userinfo) {
        return false;
    }
    host_port(text, at_sign + 1, end)
}

/// `hier-part = "//" authority path-abempty / path-absolute / path-rootless
/// / path-empty`.
const fn hier_part(text: &[u8], start: usize, end: usize) -> bool {
    if start == end {
        return true;
    }
    if text[start] != b'/' {
        return run(text, start, end, Class::Path);
    }
    if start + 1 == end {
        return true;
    }
    if text[start + 1] != b'/' {
        return run(text, start + 1, end, Class::Path);
    }
    let slash = find(text, start + 2, end, b'/');
    if !authority(text, start + 2, slash) {
        return false;
    }
    run(text, slash, end, Class::Path)
}

/// Whether the octets are a `URI` of RFC 3986 §3:
/// `scheme ":" hier-part [ "?" query ] [ "#" fragment ]`.
#[must_use]
pub const fn is_uri(text: &[u8]) -> bool {
    let end = text.len();
    let colon = find(text, 0, end, b':');
    if colon == end {
        return false;
    }
    if !scheme(text, colon) {
        return false;
    }
    let hash = find(text, colon + 1, end, b'#');
    let question = find(text, colon + 1, hash, b'?');
    if !hier_part(text, colon + 1, question) {
        return false;
    }
    if !optional_query(text, question, hash) {
        return false;
    }
    optional_query(text, hash, end)
}

/// `[ delimiter query ]` over `text[start..end]`, where `start == end` when
/// the delimiter is absent; a fragment has the same form.
const fn optional_query(text: &[u8], start: usize, end: usize) -> bool {
    if start == end {
        return true;
    }
    run(text, start + 1, end, Class::Query)
}

/// RFC 7519 §2 `StringOrURI`: a value that contains `:` is a URI.
#[must_use]
pub const fn string_or_uri(text: &[u8]) -> bool {
    if find(text, 0, text.len(), b':') == text.len() {
        return true;
    }
    is_uri(text)
}

#[cfg(test)]
mod tests {
    use super::{is_uri, string_or_uri};

    #[test]
    fn uris() {
        for uri in [
            "https://example.com/a/b?c=d#e",
            "urn:example:a",
            "mailto:a@example.com",
            "s:",
            "s:/",
            "s:/a//b",
            "s://",
            "s://u:p@[::1]:80/x",
            "s://[1:2:3:4:5:6:7:8]",
            "s://[::]",
            "s://[1::]",
            "s://[1:2:3:4:5:6:7::]",
            "s://[::1.2.3.4]",
            "s://[1:2:3:4:5:6:1.2.3.4]",
            "s://[v1.x:y]",
            "s://255.255.255.255:65536",
            "s:%41?%42#%43",
            "a+b-c.d:x",
        ] {
            assert!(is_uri(uri.as_bytes()), "{uri}");
        }
    }

    #[test]
    fn not_uris() {
        for text in [
            ":",
            "1a:b",
            "a b:c",
            "s:a b",
            "s:%4",
            "s:%zz",
            "s://[1:2:3:4:5:6:7:8:9]",
            "s://[1::2::3]",
            "s://[1:2:3:4:5:6:7:8::]",
            "s://[:1]",
            "s://[12345::]",
            "s://[::256.1.1.1]",
            "s://[v.x]",
            "s://[vx.y]",
            "s://a:b:c",
            "s://[::1]x",
            "s:#a#b",
            "s:\u{e9}",
        ] {
            assert!(!is_uri(text.as_bytes()), "{text}");
        }
    }

    #[test]
    fn strings() {
        assert!(string_or_uri(b"plain string"));
        assert!(string_or_uri("caf\u{e9}".as_bytes()));
        assert!(string_or_uri(b"https://example.com"));
        assert!(!string_or_uri(b"1:2"));
    }
}
