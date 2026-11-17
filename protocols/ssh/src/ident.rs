//! The identification exchange (RFC 4253 sections 4.2 and 5.1): reading the
//! client's identification line on the server side, and writing one.
//!
//! An identification is `SSH-protoversion-softwareversion SP comments CR
//! LF`, at most 255 bytes with the CR LF. Readers return spans into the
//! input; nothing is copied.

use fictionet_codec::ascii::{Class, leading};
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
        (byte >= 33) & (byte <= 126) & (byte != b'-')
    }
}

/// Whether a receiver requires CR before LF. The line MUST end in CR LF,
/// and implementers "may want to process the identification string without
/// expecting the presence of the carriage return character" (RFC 4253
/// section 4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdentMode {
    Strict,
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
    pub proto: Span,
    pub software: Span,
    pub comments: Option<Span>,
}

/// Whether `bytes` from `at` start with "SSH-".
fn starts_ssh(bytes: &[u8], at: usize, end: usize) -> bool {
    if end - at < 4 {
        return false;
    }
    bytes[at] == b'S' && bytes[at + 1] == b'S' && bytes[at + 2] == b'H' && bytes[at + 3] == b'-'
}

/// Whether `bytes[span]` is "2.0".
fn is_two(bytes: &[u8], at: usize, end: usize) -> bool {
    end - at == 3 && bytes[at] == b'2' && bytes[at + 1] == b'.' && bytes[at + 2] == b'0'
}

/// The line's body: where the line before its LF at `lf` ends once the CR
/// before the LF is stripped. Without that CR, a strict receiver refuses
/// the line and a lenient one keeps all of it.
fn strip_cr(mode: IdentMode, bytes: &[u8], lf: usize) -> Result<usize, IdentError> {
    if lf > 0 && bytes[lf - 1] == b'\r' {
        return Ok(lf - 1);
    }
    match mode {
        IdentMode::Lenient => Ok(lf),
        IdentMode::Strict => Err(IdentError::MissingCr),
    }
}

/// Parse the body `bytes[..end]` of a line that starts with "SSH-", for a
/// server, which accepts protoversion "2.0" only.
fn parse_body(bytes: &[u8], end: usize) -> Result<Ident, IdentError> {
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
    if !is_two(bytes, 4, proto_end) {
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

/// Server side: read the client's identification line from the front of
/// `bytes`, giving the identification and where the bytes after its LF
/// start. Only the first 255 bytes are looked at, and of those only the
/// ones from `scanned` on: a caller that got `Incomplete` passes the length
/// it had then, since those bytes hold no LF.
pub fn recv_client_ident(
    mode: IdentMode,
    bytes: &[u8],
    scanned: usize,
) -> Result<(Ident, usize), IdentError> {
    let window = if bytes.len() < MAX_LINE {
        bytes.len()
    } else {
        MAX_LINE
    };
    let from = if scanned < window { scanned } else { window };
    let lf = from + leading::<NotLf>(&bytes[from..window]);
    if lf == window {
        if window == MAX_LINE {
            return Err(IdentError::TooLong);
        }
        return Err(IdentError::Incomplete);
    }
    let end = match strip_cr(mode, bytes, lf) {
        Ok(end) => end,
        Err(error) => return Err(error),
    };
    if !starts_ssh(bytes, 0, end) {
        return Err(IdentError::NotIdent);
    }
    match parse_body(bytes, end) {
        Ok(ident) => Ok((ident, lf + 1)),
        Err(error) => Err(error),
    }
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
                } else if let Err(IdentError::Incomplete) = got {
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
        let cases: [(&[u8], &str); 8] = [
            (b"SSH-2.0-x", "Incomplete"),
            (b"HTTP/1.1 200\r\n", "NotIdent"),
            (b"SSH\r\n", "NotIdent"),
            (b"SSH-2.0\r\n", "Malformed"),
            (b"SSH-2.0-a\x00b\r\n", "NullChar"),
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
}
