//! The syntax of one line of an HTTP/1 message (RFC 9112), and of the
//! field values that frame a body (RFC 9110). Each function reads a whole
//! line, without its CRLF, and says where its parts are.

use fictionet_codec::ascii::{hex_value, is_tchar, is_uri_reg_name_char};
use fictionet_codec::parse::Span;

use super::{Error, Version};

/// Whether the bytes are a token (RFC 9110 section 5.6.2): one or more
/// token characters.
pub fn token(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.iter().all(|&byte| is_tchar(byte))
}

/// Whether a byte may be in a field value or a reason phrase: a tab, a
/// space, a visible character, or a byte above ASCII.
pub fn field_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 127)
}

/// The span of `bytes` without the spaces and tabs at its two ends.
fn trimmed(bytes: &[u8], within: Span) -> Span {
    let Span { mut start, mut end } = within;
    while start < end && matches!(bytes.get(start), Some(b' ' | b'\t')) {
        start = start.saturating_add(1);
    }
    while start < end && matches!(bytes.get(end.wrapping_sub(1)), Some(b' ' | b'\t')) {
        end = end.saturating_sub(1);
    }
    Span { start, end }
}

/// The position of the first `byte` in `bytes` at or after `from`, or the
/// length of `bytes` if there is none.
fn find(bytes: &[u8], from: usize, byte: u8) -> usize {
    let mut at = from;
    while let Some(&here) = bytes.get(at) {
        if here == byte {
            return at;
        }
        at = at.saturating_add(1);
    }
    bytes.len().max(from)
}

/// The bytes of `bytes` at `span`, or none if the span is outside them.
fn at(bytes: &[u8], span: Span) -> &[u8] {
    match span.of(bytes) {
        Some(part) => part,
        None => &[],
    }
}

/// The version an HTTP-version names (RFC 9112 section 2.3). Only
/// HTTP/1.0 and HTTP/1.1 are read.
fn version(bytes: &[u8]) -> Result<Version, Error> {
    match bytes {
        b"HTTP/1.0" => Ok(Version::Http10),
        b"HTTP/1.1" => Ok(Version::Http11),
        _ => Err(Error::Version),
    }
}

/// The parts of a request line (RFC 9112 section 3): the method, the
/// target and the version, each after one space. Gives the spans of the
/// method and the target.
pub fn request_line(line: &[u8]) -> Result<(Span, Span, Version), Error> {
    let method = Span {
        start: 0,
        end: find(line, 0, b' '),
    };
    let target_start = method.end.saturating_add(1);
    let target = Span {
        start: target_start,
        end: find(line, target_start, b' '),
    };
    let rest = Span {
        start: target.end.saturating_add(1),
        end: line.len(),
    };
    if target.end >= line.len()
        || at(line, rest).contains(&b' ')
        || !token(at(line, method))
        || !valid_target(at(line, method), at(line, target))
    {
        return Err(Error::StartLine);
    }
    Ok((method, target, version(at(line, rest))?))
}

/// The parts of a status line (RFC 9112 section 4): the version, a status
/// code of three digits from 100 to 599, and a reason phrase, which may be
/// empty or left out with its space. Gives the span of the reason phrase.
pub fn status_line(line: &[u8]) -> Result<(Version, u16, Span), Error> {
    let version_end = find(line, 0, b' ');
    let version = version(at(
        line,
        Span {
            start: 0,
            end: version_end,
        },
    ))?;
    let code = Span {
        start: version_end.saturating_add(1),
        end: version_end.saturating_add(4),
    };
    let mut status = 0u16;
    let digits = at(line, code);
    if digits.len() != 3 {
        return Err(Error::StartLine);
    }
    for &digit in digits {
        if !digit.is_ascii_digit() {
            return Err(Error::StartLine);
        }
        status = status
            .saturating_mul(10)
            .saturating_add(u16::from(digit.wrapping_sub(b'0')));
    }
    let reason = match line.get(code.end) {
        None => Span {
            start: line.len(),
            end: line.len(),
        },
        Some(b' ') => Span {
            start: code.end.saturating_add(1),
            end: line.len(),
        },
        Some(_) => return Err(Error::StartLine),
    };
    if !(100..=599).contains(&status) || !at(line, reason).iter().all(|&byte| field_byte(byte)) {
        return Err(Error::StartLine);
    }
    Ok((version, status, reason))
}

/// The parts of a field line (RFC 9112 section 5): a name that is a token,
/// a colon straight after it, and a value without the spaces and tabs
/// around it. A line that starts with a space or a tab (a folded line) has
/// no name and is refused. Gives the spans of the name and the value.
pub fn field_line(line: &[u8]) -> Result<(Span, Span), Error> {
    let name = Span {
        start: 0,
        end: find(line, 0, b':'),
    };
    if name.end >= line.len() || !token(at(line, name)) {
        return Err(Error::Field);
    }
    let value = trimmed(
        line,
        Span {
            start: name.end.saturating_add(1),
            end: line.len(),
        },
    );
    if !at(line, value).iter().all(|&byte| field_byte(byte)) {
        return Err(Error::Field);
    }
    Ok((name, value))
}

/// The size a chunk-size line names (RFC 9112 section 7.1): hex digits,
/// then any chunk extensions, each after a semicolon. The extensions are
/// checked to be field bytes and are otherwise ignored, as section 7.1.1
/// requires. A size that does not fit 64 bits is refused.
pub fn chunk_size(line: &[u8]) -> Result<u64, Error> {
    let semicolon = find(line, 0, b';');
    let mut digits = Span {
        start: 0,
        end: semicolon,
    };
    if semicolon < line.len() {
        // Whitespace may come between the size and a semicolon.
        digits.end = trimmed(line, digits).end;
        let extensions = Span {
            start: semicolon,
            end: line.len(),
        };
        if !at(line, extensions).iter().all(|&byte| field_byte(byte)) {
            return Err(Error::ChunkExtension);
        }
    }
    let digits = at(line, digits);
    if digits.is_empty() {
        return Err(Error::ChunkSize);
    }
    let mut size = 0u64;
    for &digit in digits {
        let digit = hex_value(digit).ok_or(Error::ChunkSize)?;
        size = size
            .checked_mul(16)
            .and_then(|size| size.checked_add(u64::from(digit)))
            .ok_or(Error::ChunkSize)?;
    }
    Ok(size)
}

/// The number a run of decimal digits names, if it is one or more digits
/// and fits 64 bits.
fn decimal(digits: &[u8]) -> Option<u64> {
    if digits.is_empty() {
        return None;
    }
    let mut number = 0u64;
    for &digit in digits {
        if !digit.is_ascii_digit() {
            return None;
        }
        number = number
            .checked_mul(10)?
            .checked_add(u64::from(digit.wrapping_sub(b'0')))?;
    }
    Some(number)
}

/// Each member of a comma-separated field value, without the spaces and
/// tabs around it, handed to `each` in order.
fn members(value: &[u8], mut each: impl FnMut(&[u8]) -> Result<(), Error>) -> Result<(), Error> {
    // One pass: `member` is the member being read, from its first byte
    // that is not a space or a tab to its last.
    let mut member = Span::EMPTY;
    let mut next = 0usize;
    for &byte in value {
        next = next.saturating_add(1);
        match byte {
            b',' => {
                each(at(value, member))?;
                member = Span {
                    start: next,
                    end: next,
                };
            }
            b' ' | b'\t' if member.is_empty() => {
                member = Span {
                    start: next,
                    end: next,
                };
            }
            b' ' | b'\t' => {}
            _ => member.end = next,
        }
    }
    each(at(value, member))
}

/// Reads a Content-Length value (RFC 9110 section 8.6) into `length`: one
/// decimal number, or the same number repeated in a list. A number that
/// differs from one already in `length` is refused (RFC 9112 section 6.3).
pub fn content_length(value: &[u8], length: &mut Option<u64>) -> Result<(), Error> {
    members(value, |member| {
        let number = decimal(member).ok_or(Error::ContentLength)?;
        if length.is_some_and(|earlier| earlier != number) {
            return Err(Error::ConflictingContentLength);
        }
        *length = Some(number);
        Ok(())
    })
}

/// What the Transfer-Encoding fields of one head have said so far.
#[derive(Clone, Copy, Debug, Default)]
pub struct Codings {
    /// A coding has been named.
    pub named: bool,
    /// The last coding named is chunked.
    pub chunked: bool,
    /// A coding other than chunked has been named.
    pub other: bool,
}

/// Reads a Transfer-Encoding value (RFC 9112 section 6.1) into `codings`:
/// a list of codings, each a token, with chunked at most once and last.
/// Empty members are skipped. Parameters on a coding are refused.
pub fn transfer_encoding(value: &[u8], codings: &mut Codings) -> Result<(), Error> {
    members(value, |member| {
        if member.is_empty() {
            return Ok(());
        }
        if codings.chunked {
            return Err(Error::ChunkedNotLast);
        }
        if !token(member) {
            return Err(Error::TransferEncoding);
        }
        codings.named = true;
        codings.chunked = member.eq_ignore_ascii_case(b"chunked");
        codings.other |= !codings.chunked;
        Ok(())
    })
}

/// What the Connection fields of one head have said so far.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    /// The `close` option was given.
    pub close: bool,
    /// The `keep-alive` option was given.
    pub keep_alive: bool,
}

/// Reads a Connection value (RFC 9110 section 7.6.1) into `options`: a
/// list of tokens. Empty members are skipped.
pub fn connection(value: &[u8], options: &mut Options) -> Result<(), Error> {
    members(value, |member| {
        if member.is_empty() {
            return Ok(());
        }
        if !token(member) {
            return Err(Error::Field);
        }
        options.close |= member.eq_ignore_ascii_case(b"close");
        options.keep_alive |= member.eq_ignore_ascii_case(b"keep-alive");
        Ok(())
    })
}

/// Whether the bytes are a port: nothing at all if `may_be_empty`, or
/// decimal digits that name a number up to 65535.
fn port(digits: &[u8], may_be_empty: bool) -> bool {
    if digits.is_empty() {
        return may_be_empty;
    }
    decimal(digits).is_some_and(|port| port <= 65535)
}

/// Whether the bytes are an authority (RFC 3986 section 3.2) without user
/// information: a registered name or an IPv6 address in brackets, then
/// optionally a colon and a port. With `require_port` the port must be
/// there and have digits, as the target of CONNECT needs.
pub fn valid_authority(value: &[u8], require_port: bool) -> bool {
    if value.is_empty()
        || !value.iter().all(u8::is_ascii_graphic)
        || value
            .iter()
            .any(|byte| matches!(byte, b'/' | b'@' | b'?' | b'#' | b','))
    {
        return false;
    }
    let host_end = if value.first() == Some(&b'[') {
        let close = find(value, 0, b']');
        let inside = Span {
            start: 1,
            end: close,
        };
        if close >= value.len() || !ipv6(at(value, inside)) {
            return false;
        }
        close.saturating_add(1)
    } else {
        let colon = find(value, 0, b':');
        let host = Span {
            start: 0,
            end: colon,
        };
        let name = at(value, host);
        if name.is_empty()
            || !name
                .iter()
                .all(|&byte| is_uri_reg_name_char(byte) || byte == b'%')
        {
            return false;
        }
        colon
    };
    match value.get(host_end) {
        None => !require_port,
        Some(b':') => port(
            at(
                value,
                Span {
                    start: host_end.saturating_add(1),
                    end: value.len(),
                },
            ),
            !require_port,
        ),
        Some(_) => false,
    }
}

/// Whether the bytes are an IPv6 address in text (RFC 4291 section 2.2):
/// eight groups of one to four hex digits between colons, where one run of
/// zero groups may be written `::`, and the last two groups may be an IPv4
/// address in dotted decimal.
pub fn ipv6(text: &[u8]) -> bool {
    // The address is read in one pass, a byte at a time.
    let mut groups = 0u32; // The groups that have ended.
    let mut elided = false; // A `::` has been read.
    let mut colons = 0u32; // The colons in a row just before this byte.
    let mut dots = 0u32; // The dots read: past the first, a dotted decimal.
    let mut group = Group::default();
    for &byte in text {
        match byte {
            b':' if dots != 0 => return false,
            b':' if group.digits != 0 => {
                groups = groups.saturating_add(1);
                group = Group::default();
                colons = 1;
            }
            // A second colon elides groups, once. A third is too many.
            b':' if colons == 1 && !elided => {
                elided = true;
                colons = 2;
            }
            // A colon that starts the address must be followed by another.
            b':' if colons == 0 && groups == 0 => colons = 1,
            b'.' if group.is_octet() && dots < 3 => {
                dots = dots.saturating_add(1);
                group = Group::default();
            }
            _ if byte.is_ascii_hexdigit() => {
                // One colon may come between groups, not before the first.
                if (colons == 1 && groups == 0) || !group.push(byte) {
                    return false;
                }
                colons = 0;
            }
            _ => return false,
        }
    }
    if dots != 0 {
        // The dotted decimal stands for the last two groups.
        if dots != 3 || !group.is_octet() {
            return false;
        }
        groups = groups.saturating_add(2);
    } else if group.digits != 0 {
        groups = groups.saturating_add(1);
    } else if colons != 2 {
        // The address is empty or ends in a single colon.
        return false;
    }
    if elided { groups < 8 } else { groups == 8 }
}

/// The digits of one group of an IPv6 address read so far.
#[derive(Clone, Copy, Default)]
struct Group {
    /// How many digits.
    digits: u32,
    /// Their value if they are read as a decimal number.
    decimal: u32,
    /// Every digit is a decimal digit, and the first is 0 only if it is
    /// the only one.
    plain: bool,
}

impl Group {
    /// Adds a hex digit. A group has at most four.
    fn push(&mut self, digit: u8) -> bool {
        self.plain = match self.digits {
            0 => digit.is_ascii_digit(),
            _ => self.plain && self.decimal != 0 && digit.is_ascii_digit(),
        };
        self.decimal = self
            .decimal
            .saturating_mul(10)
            .saturating_add(u32::from(digit.wrapping_sub(b'0')));
        self.digits = self.digits.saturating_add(1);
        self.digits <= 4
    }

    /// Whether the group is a part of a dotted decimal address: one to
    /// three decimal digits without a leading zero, up to 255.
    fn is_octet(&self) -> bool {
        matches!(self.digits, 1..=3) && self.plain && self.decimal <= 255
    }
}

/// Whether `target` is a request target `method` may have (RFC 9112
/// section 3.2): an authority with a port for CONNECT, `*` for OPTIONS, a
/// path that starts with a slash, or an absolute `http` or `https` URI
/// with an authority. A target has no fragment.
pub fn valid_target(method: &[u8], target: &[u8]) -> bool {
    if target.is_empty()
        || !target
            .iter()
            .all(|&byte| byte.is_ascii_graphic() && byte != b'#')
    {
        return false;
    }
    if method == b"CONNECT" {
        return valid_authority(target, true);
    }
    if target == b"*" {
        return method == b"OPTIONS";
    }
    if target.first() == Some(&b'/') {
        return true;
    }
    let scheme_end = find(target, 0, b':');
    let scheme = at(
        target,
        Span {
            start: 0,
            end: scheme_end,
        },
    );
    let slashes = Span {
        start: scheme_end,
        end: scheme_end.saturating_add(3),
    };
    if at(target, slashes) != b"://"
        || !(scheme.eq_ignore_ascii_case(b"http") || scheme.eq_ignore_ascii_case(b"https"))
    {
        return false;
    }
    let start = slashes.end;
    let end = find(target, start, b'/').min(find(target, start, b'?'));
    valid_authority(at(target, Span { start, end }), false)
}
