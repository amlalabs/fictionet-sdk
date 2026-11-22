//! The SSH identification exchange (RFC 4253 sections 4.2 and 5.1).
//!
//! Read a client's identification line or a server's initial lines, and
//! write a local identification line.
//!
//! An identification is `SSH-protoversion-softwareversion SP comments CR
//! LF`, at most 255 bytes with the CR LF. Readers return spans into the
//! input; nothing is copied.

use fictionet_codec::ascii::{Class, leading, leading_short};
use fictionet_codec::parse::Span;

/// "The maximum length of the string is 255 characters, including the
/// Carriage Return and Line Feed" (RFC 4253 section 4.2).
pub const MAX_LINE: usize = 255;

/// Bytes other than LF: a line runs up to its LF.
struct NotLf;
impl Class for NotLf {
    #[inline]
    fn has(byte: u8) -> bool {
        byte != b'\n'
    }
}

/// Bytes other than the null character.
struct NotNul;
impl Class for NotNul {
    #[inline]
    fn has(byte: u8) -> bool {
        byte != 0
    }
}

/// Bytes a sender may put in the comments: anything but the null character
/// ("The null character MUST NOT be sent") and LF, which ends the line.
struct CommentByte;
impl Class for CommentByte {
    #[inline]
    fn has(byte: u8) -> bool {
        byte != 0 && byte != b'\n'
    }
}

/// Bytes other than the minus sign, which ends the protoversion.
struct NotMinus;
impl Class for NotMinus {
    #[inline]
    fn has(byte: u8) -> bool {
        byte != b'-'
    }
}

/// Bytes other than the space, which ends the softwareversion.
struct NotSpace;
impl Class for NotSpace {
    #[inline]
    fn has(byte: u8) -> bool {
        byte != b' '
    }
}

/// "printable US-ASCII characters, with the exception of whitespace
/// characters and the minus sign (-)" (RFC 4253 section 4.2).
struct VersionChar;
impl Class for VersionChar {
    #[inline]
    fn has(byte: u8) -> bool {
        version_character(byte)
    }
}

pub(super) const fn version_character(byte: u8) -> bool {
    matches!(byte, b'!'..=b',' | b'.'..=b'~')
}

/// The count of leading bytes of `bytes` in `C`: looked at one at a time
/// when there are fewer than 64, else in wide steps.
#[inline]
fn run<C: Class>(bytes: &[u8]) -> usize {
    if bytes.len() < 64 {
        leading_short::<C>(bytes)
    } else {
        leading::<C>(bytes)
    }
}

/// Whether a receiver requires CR before LF.
///
/// The line MUST end in CR LF,
/// and implementers "may want to process the identification string without
/// expecting the presence of the carriage return character" (RFC 4253
/// section 4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdentMode {
    /// Requires a CR before the LF.
    Strict,
    /// Accepts LF alone as well as CR LF.
    Lenient,
}

/// Why an identification exchange fails.
#[derive(Clone, Copy, Debug)]
pub enum IdentError {
    /// No LF yet: more input is needed.
    Incomplete,
    /// The line is longer than 255 bytes with its CR LF.
    TooLong,
    /// The line ends in LF without CR and the receiver requires CR LF.
    MissingCr,
    /// The client's line does not begin with "SSH-".
    NotIdent,
    /// No "-" after the protoversion.
    Malformed,
    /// A version string holds a byte that is not a version character.
    BadChar,
    /// The line holds a null character.
    NullChar,
    /// The protoversion, which this side does not accept.
    VersionNotSupported(Span),
}

/// An identification: the spans of its protoversion, softwareversion and
/// comments in the input.
#[derive(Clone, Copy, Debug)]
pub struct Ident {
    /// Span of the protocol version number.
    pub proto: Span,
    /// Span of the implementation's software version string.
    pub software: Span,
    /// Optional text after the software version and separating space.
    pub comments: Option<Span>,
}

/// Whether `bytes` from `at` start with "SSH-".
pub(super) const fn starts_ssh(bytes: &[u8], at: usize, end: usize) -> bool {
    if end - at < 4 {
        return false;
    }
    bytes[at] == b'S' && bytes[at + 1] == b'S' && bytes[at + 2] == b'H' && bytes[at + 3] == b'-'
}

/// Whether `bytes[span]` is "2.0".
pub(super) const fn is_two(bytes: &[u8], at: usize, end: usize) -> bool {
    end - at == 3 && bytes[at] == b'2' && bytes[at + 1] == b'.' && bytes[at + 2] == b'0'
}

/// Whether `bytes[span]` is "1.99", which "Clients using protocol 2.0 MUST
/// be able to identify ... as identical to '2.0'" (RFC 4253 section 5.1).
pub(super) const fn is_one_99(bytes: &[u8], at: usize, end: usize) -> bool {
    end - at == 4
        && bytes[at] == b'1'
        && bytes[at + 1] == b'.'
        && bytes[at + 2] == b'9'
        && bytes[at + 3] == b'9'
}

/// Whether the protoversion `bytes[span]` is one this side accepts: "2.0",
/// and for a client (`client`) also "1.99".
const fn accepts(bytes: &[u8], at: usize, end: usize, client: bool) -> bool {
    if is_two(bytes, at, end) {
        return true;
    }
    client && is_one_99(bytes, at, end)
}

/// The line's body: where the line before its LF at `lf` ends once the CR
/// before the LF is stripped. Without that CR, a strict receiver refuses
/// the line and a lenient one keeps all of it.
const fn strip_cr(mode: IdentMode, bytes: &[u8], lf: usize) -> Result<usize, IdentError> {
    if lf > 0 && bytes[lf - 1] == b'\r' {
        return Ok(lf - 1);
    }
    match mode {
        IdentMode::Lenient => Ok(lf),
        IdentMode::Strict => Err(IdentError::MissingCr),
    }
}

/// Parse the body `bytes[..end]` of a line that starts with "SSH-". A
/// server accepts protoversion "2.0" only; a client (`client`) also accepts
/// "1.99". Any body that breaks a rule gets its error here.
fn parse_body(bytes: &[u8], end: usize, client: bool) -> Result<Ident, IdentError> {
    let body = &bytes[..end];
    if leading::<NotNul>(body) != end {
        return Err(IdentError::NullChar);
    }
    let rest = &bytes[4..end];
    let proto_len = leading::<NotMinus>(rest);
    if proto_len == rest.len() {
        return Err(IdentError::Malformed);
    }
    let proto_end = 4 + proto_len;
    let after = proto_end + 1;
    let software_len = leading::<NotSpace>(&bytes[after..end]);
    let software_end = after + software_len;
    let comments = if software_end == end {
        None
    } else {
        Some(Span {
            start: software_end + 1,
            end,
        })
    };
    if leading::<VersionChar>(&bytes[4..proto_end]) != proto_len {
        return Err(IdentError::BadChar);
    }
    if leading::<VersionChar>(&bytes[after..software_end]) != software_len {
        return Err(IdentError::BadChar);
    }
    if !accepts(bytes, 4, proto_end, client) {
        return Err(IdentError::VersionNotSupported(Span {
            start: 4,
            end: proto_end,
        }));
    }
    Ok(Ident {
        proto: Span {
            start: 4,
            end: proto_end,
        },
        software: Span {
            start: after,
            end: software_end,
        },
        comments,
    })
}

/// The body `bytes[..end]` of a line that starts with "SSH-2.0-", read in
/// one pass: the softwareversion is a run of version characters ending at
/// the end or at a space, and the comments after that space hold no null
/// character. Any other body is `None`, and `parse_body` reads it.
fn quick_body(bytes: &[u8], end: usize) -> Option<Ident> {
    if end < 8 {
        return None;
    }
    if !(bytes[4] == b'2' && bytes[5] == b'.' && bytes[6] == b'0' && bytes[7] == b'-') {
        return None;
    }
    let software_end = 8 + run::<VersionChar>(&bytes[8..end]);
    let proto = Span { start: 4, end: 7 };
    let software = Span {
        start: 8,
        end: software_end,
    };
    if software_end == end {
        return Some(Ident {
            proto,
            software,
            comments: None,
        });
    }
    if bytes[software_end] != b' ' {
        return None;
    }
    let start = software_end + 1;
    if run::<NotNul>(&bytes[start..end]) != end - start {
        return None;
    }
    Some(Ident {
        proto,
        software,
        comments: Some(Span { start, end }),
    })
}

/// The identification line that ends in the LF at `lf`.
#[inline(never)]
fn read_line(
    mode: IdentMode,
    bytes: &[u8],
    lf: usize,
    client: bool,
) -> Result<(Ident, usize), IdentError> {
    let end = strip_cr(mode, bytes, lf)?;
    if !starts_ssh(bytes, 0, end) {
        return Err(IdentError::NotIdent);
    }
    if let Some(found) = quick_body(bytes, end) {
        return Ok((found, lf + 1));
    }
    match parse_body(bytes, end, client) {
        Ok(found) => Ok((found, lf + 1)),
        Err(error) => Err(error),
    }
}

/// Where the first LF in `bytes[from..end]` is, or `end` when there is none.
/// One new byte that is not LF, as when bytes arrive one at a time, needs no
/// scan.
#[inline]
fn find_lf(bytes: &[u8], from: usize, end: usize) -> usize {
    if end - from == 1 && bytes[from] != b'\n' {
        end
    } else {
        from + run::<NotLf>(&bytes[from..end])
    }
}

/// An identification line from the front of `bytes`: the identification
/// and where the bytes after its LF start. Only the first 255 bytes are
/// looked at, and of those only the ones from `scanned` on, which the
/// caller knows hold no LF.
#[inline]
fn recv_line(
    mode: IdentMode,
    bytes: &[u8],
    scanned: usize,
    client: bool,
) -> Result<(Ident, usize), IdentError> {
    let window = if bytes.len() < MAX_LINE {
        bytes.len()
    } else {
        MAX_LINE
    };
    let from = if scanned < window { scanned } else { window };
    let lf = find_lf(bytes, from, window);
    if lf == window {
        if window == MAX_LINE {
            return Err(IdentError::TooLong);
        }
        return Err(IdentError::Incomplete);
    }
    read_line(mode, bytes, lf, client)
}

/// Reads the client's identification and the offset after its line.
///
/// Checks at most the first 255 bytes. After `Incomplete`, resume scanning
/// by passing the previous input length as `scanned`.
///
/// # Errors
///
/// Returns an error if the line is incomplete, malformed, too long,
/// incompatible, or terminated incorrectly for `mode`.
#[inline]
pub fn recv_client_ident(
    mode: IdentMode,
    bytes: &[u8],
    scanned: usize,
) -> Result<(Ident, usize), IdentError> {
    recv_line(mode, bytes, scanned, false)
}

/// One line of what a server sends before its binary packets.
#[derive(Clone, Copy, Debug)]
pub enum ServerLine {
    /// A line that does not begin with "SSH-", which a client skips; the
    /// next line starts at the given offset.
    Other(usize),
    /// The identification line, and where the bytes after it start.
    Ident(Ident, usize),
}

/// Reads the next server identification or banner line.
///
/// "The server MAY
/// send other lines of data before sending the version string ... Clients
/// MUST be able to process such lines" (RFC 4253 section 4.2): they end at
/// their LF and have no length limit, so a client that drops each one as it
/// ends keeps no more of it than the bytes not yet ended. `scanned` is as
/// for `recv_client_ident`.
///
/// # Errors
///
/// Returns [`IdentError::Incomplete`] until a line ends. Identification
/// lines can also fail the length, syntax, version, or line-ending checks.
#[inline]
pub fn recv_server_line(
    mode: IdentMode,
    bytes: &[u8],
    scanned: usize,
) -> Result<ServerLine, IdentError> {
    let len = bytes.len();
    if starts_ssh(bytes, 0, len) {
        return match recv_line(mode, bytes, scanned, true) {
            Ok((found, next)) => Ok(ServerLine::Ident(found, next)),
            Err(error) => Err(error),
        };
    }
    let from = if scanned < len { scanned } else { len };
    let lf = find_lf(bytes, from, len);
    if lf == len {
        return Err(IdentError::Incomplete);
    }
    Ok(ServerLine::Other(lf + 1))
}

/// A span `at` bytes further on.
const fn shift(span: Span, at: usize) -> Span {
    Span {
        start: span.start + at,
        end: span.end + at,
    }
}

/// Client side: read the server's other lines and its identification from
/// the front of `bytes`: where the other lines end, the identification and
/// where the bytes after its line start.
///
/// # Errors
///
/// Returns an error if the identification is incomplete or fails
/// the line, syntax, or version checks.
pub fn recv_server_ident(
    mode: IdentMode,
    bytes: &[u8],
) -> Result<(usize, Ident, usize), IdentError> {
    let mut at = 0;
    while at < bytes.len() {
        match recv_server_line(mode, &bytes[at..], 0) {
            Ok(ServerLine::Other(next)) => at += next,
            Ok(ServerLine::Ident(found, next)) => {
                let comments = found.comments.map(|span| shift(span, at));
                let found = Ident {
                    proto: shift(found.proto, at),
                    software: shift(found.software, at),
                    comments,
                };
                return Ok((at, found, at + next));
            }
            Err(IdentError::VersionNotSupported(span)) => {
                return Err(IdentError::VersionNotSupported(shift(span, at)));
            }
            Err(error) => return Err(error),
        }
    }
    Err(IdentError::Incomplete)
}

/// The bytes the comments add to a line, their space included: `None` when
/// they hold a null character or LF, or are too long for any line.
fn comments_len(comments: Option<&[u8]>) -> Option<usize> {
    match comments {
        None => Some(0),
        Some(text) => {
            if text.len() >= MAX_LINE || run::<CommentByte>(text) != text.len() {
                None
            } else {
                Some(text.len() + 1)
            }
        }
    }
}

/// Writes an identification line into `out` and returns its length.
///
/// Returns `None` if the inputs break a sender rule (RFC 4253 section 4.2): protoversion "2.0", a softwareversion of version characters, no
/// null character or LF in the comments, at most 255 bytes with CR LF; or
/// when `out` is shorter than the line, which a room of 255 bytes never is.
pub fn ident_line(
    proto: &[u8],
    software: &[u8],
    comments: Option<&[u8]>,
    out: &mut [u8],
) -> Option<usize> {
    if !is_two(proto, 0, proto.len()) {
        return None;
    }
    if software.len() >= MAX_LINE || run::<VersionChar>(software) != software.len() {
        return None;
    }
    let Some(tail) = comments_len(comments) else {
        return None;
    };
    let total = 10 + software.len() + tail;
    if total > MAX_LINE || out.len() < total {
        return None;
    }
    out[0] = b'S';
    out[1] = b'S';
    out[2] = b'H';
    out[3] = b'-';
    out[4] = b'2';
    out[5] = b'.';
    out[6] = b'0';
    out[7] = b'-';
    let software_end = 8 + software.len();
    out[8..software_end].copy_from_slice(software);
    if let Some(text) = comments {
        out[software_end] = b' ';
        out[software_end + 1..software_end + 1 + text.len()].copy_from_slice(text);
    }
    out[total - 2] = b'\r';
    out[total - 1] = b'\n';
    Some(total)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(mode: IdentMode, line: &[u8]) -> Result<(Ident, usize), IdentError> {
        let whole = recv_client_ident(mode, line, 0);
        for cut in 0..line.len() {
            let mut scanned = 0;
            for end in [cut, line.len()] {
                let got = recv_client_ident(mode, &line[..end], scanned);
                if end == line.len() {
                    assert_eq!(format!("{got:?}"), format!("{whole:?}"));
                } else if matches!(got, Err(IdentError::Incomplete)) {
                    scanned = end;
                }
            }
        }
        whole
    }

    fn text(line: &[u8], span: Span) -> &[u8] {
        &line[span.start..span.end]
    }

    #[test]
    fn reads_identifications() {
        let line = b"SSH-2.0-OpenSSH_9.6 Ubuntu-3\r\n\x00\x00\x00\x0c";
        let (ident, rest) = read(IdentMode::Strict, line).expect("an identification");
        assert_eq!(text(line, ident.proto), b"2.0");
        assert_eq!(text(line, ident.software), b"OpenSSH_9.6");
        assert_eq!(text(line, ident.comments.expect("comments")), b"Ubuntu-3");
        assert_eq!(rest, 30);
        let line = b"SSH-2.0-x\n";
        assert!(matches!(
            read(IdentMode::Strict, line),
            Err(IdentError::MissingCr)
        ));
        let (ident, rest) = read(IdentMode::Lenient, line).expect("lenient");
        assert!(ident.comments.is_none());
        assert_eq!(rest, 10);
        let line = b"SSH-2.0-x \r\n";
        let (ident, _) = read(IdentMode::Strict, line).expect("empty comments");
        assert_eq!(ident.comments.map(|c| c.end - c.start), Some(0));
    }

    #[test]
    fn refuses_what_the_rules_refuse() {
        let cases: [(&[u8], &str); 9] = [
            (b"SSH-2.0-x", "Incomplete"),
            (b"HTTP/1.1 200\r\n", "NotIdent"),
            (b"SSH\r\n", "NotIdent"),
            (b"SSH-2.0\r\n", "Malformed"),
            (b"SSH-2.0-a\x00b\r\n", "NullChar"),
            (b"SSH-2.0-a b\x00\r\n", "NullChar"),
            (b"SSH-2.0-a\tb\r\n", "BadChar"),
            (b"SSH-1.99-x\r\n", "VersionNotSupported"),
            (b"SSH-2.0-x\r\r\n", "BadChar"),
        ];
        for (line, want) in cases {
            let got = format!("{:?}", read(IdentMode::Strict, line));
            assert!(got.contains(want), "{line:?}: {got}");
        }
        let mut long = b"SSH-2.0-".to_vec();
        long.resize(253, b'a');
        long.extend_from_slice(b"\r\n");
        assert!(read(IdentMode::Strict, &long).is_ok());
        long.insert(9, b'a');
        assert!(matches!(
            read(IdentMode::Strict, &long),
            Err(IdentError::TooLong)
        ));
        assert!(matches!(
            recv_client_ident(IdentMode::Strict, &long[..255], 0),
            Err(IdentError::TooLong)
        ));
    }

    #[test]
    fn a_client_skips_other_lines() {
        let wire = b"hello\r\nno SSH- here\nSSH-1.99-srv c\r\nrest";
        let (pre, ident, rest) =
            recv_server_ident(IdentMode::Strict, wire).expect("an identification");
        assert_eq!(pre, 20);
        assert_eq!(text(wire, ident.proto), b"1.99");
        assert_eq!(text(wire, ident.software), b"srv");
        assert_eq!(text(wire, ident.comments.expect("comments")), b"c");
        assert_eq!(&wire[rest..], b"rest");
        assert!(matches!(
            recv_server_ident(IdentMode::Strict, b"hello\r\nSSH-1.5-x\r\n"),
            Err(IdentError::VersionNotSupported(span)) if span.start == 11 && span.end == 14
        ));
        assert!(matches!(
            recv_server_ident(IdentMode::Strict, b"hello\r\nSS"),
            Err(IdentError::Incomplete)
        ));
        let mut long = vec![b'x'; 4000];
        long.extend_from_slice(b"\nSSH-2.0-x\r\n");
        assert!(recv_server_ident(IdentMode::Strict, &long).is_ok());
    }

    #[test]
    fn writes_lines_that_read_back() {
        let mut out = [0u8; MAX_LINE];
        let n = ident_line(b"2.0", b"Fictionet_1", Some(b"hi there"), &mut out).expect("valid");
        assert_eq!(&out[..n], b"SSH-2.0-Fictionet_1 hi there\r\n");
        let (ident, rest) = recv_client_ident(IdentMode::Strict, &out[..n], 0).expect("reads");
        assert_eq!(rest, n);
        assert_eq!(text(&out, ident.software), b"Fictionet_1");
        let n = ident_line(b"2.0", b"x", None, &mut out).expect("valid");
        assert_eq!(&out[..n], b"SSH-2.0-x\r\n");
        assert!(ident_line(b"1.99", b"x", None, &mut out).is_none());
        assert!(ident_line(b"2.0", b"a-b", None, &mut out).is_none());
        assert!(ident_line(b"2.0", b"x", Some(b"a\nb"), &mut out).is_none());
        assert!(ident_line(b"2.0", b"x", Some(b"a\x00b"), &mut out).is_none());
        let long = [b'a'; 245];
        assert!(ident_line(b"2.0", &long, None, &mut out).is_some());
        assert!(ident_line(b"2.0", &long, Some(b""), &mut out).is_none());
    }
}
