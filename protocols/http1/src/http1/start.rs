//! The start-line: a request-line (RFC 9112 3) or a status-line (RFC 9112
//! 4), read strictly (`lenientStartLine = false`, a bare CR refused).

use super::class::{NotSp, at, exact, is_digit, part, scan, tail};
use super::uri::{absolute_form, connect_port, host_port, http_scheme, origin_form};
use fictionet_codec::ascii::{Token, leading_short};

/// `HTTP-version = "HTTP/" DIGIT "." DIGIT` (RFC 9112 2.3; `Version`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Version {
    pub major: u8,
    pub minor: u8,
}

impl Version {
    pub const HTTP_10: Self = Self { major: 1, minor: 0 };
    pub const HTTP_11: Self = Self { major: 1, minor: 1 };

    /// Major 1 and minor at least 1 (`Version.atLeast11`).
    pub fn at_least_11(self) -> bool {
        (self.major == 1) & (self.minor >= 1)
    }

    /// HTTP/1.0 exactly (`http10`).
    pub fn is_10(self) -> bool {
        (self.major == 1) & (self.minor == 0)
    }
}

/// `HTTP-version` at `from` (`Version.render`). The version is eight
/// octets.
pub(super) fn http_version(bytes: &[u8], from: usize) -> Option<Version> {
    if !exact(part(bytes, from, from.wrapping_add(5)), b"HTTP/") {
        return None;
    }
    let major = at(bytes, from.wrapping_add(5));
    let dot = at(bytes, from.wrapping_add(6));
    let minor = at(bytes, from.wrapping_add(7));
    if (major > 255) | (minor > 255) | (dot != b'.' as u16) {
        return None;
    }
    if !(is_digit(major as u8) & is_digit(minor as u8)) {
        return None;
    }
    Some(Version {
        major: (major as u8).wrapping_sub(b'0'),
        minor: (minor as u8).wrapping_sub(b'0'),
    })
}

/// `SP HTTP-version` at `from`, ending the line.
fn version_tail(line: &[u8], from: usize) -> Option<Version> {
    if at(line, from) != b' ' as u16 {
        return None;
    }
    if from.wrapping_add(9) != line.len() {
        return None;
    }
    http_version(line, from.wrapping_add(1))
}

/// The form of a request-target (RFC 9112 3.2; `Target`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// `origin-form = absolute-path [ "?" query ]`.
    Origin,
    /// `absolute-form = absolute-URI`.
    Absolute,
    /// `authority-form = uri-host ":" port`, for CONNECT.
    Authority,
    /// `asterisk-form = "*"`, for OPTIONS.
    Asterisk,
}

/// A request-target that matches its form's grammar (`Target.Valid`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Target {
    pub(super) form: Form,
    pub(super) end: usize,
    /// absolute-form: the scheme is "http" or "https".
    pub(super) http: bool,
    /// absolute-form: the URI has an authority.
    pub(super) has_authority: bool,
    /// absolute-form: the authority has a userinfo.
    pub(super) userinfo: bool,
    /// absolute-form and authority-form: the host.
    pub(super) host_start: usize,
    pub(super) host_end: usize,
    /// absolute-form: one past the authority, which without its userinfo
    /// is `host_start..info_end` (`AbsUri.hostInfo`). authority-form: one
    /// past the port.
    pub(super) info_end: usize,
    /// authority-form: the port is not empty and at most 65535
    /// (`connectPortValid`).
    pub(super) port_ok: bool,
}

fn plain(form: Form, end: usize) -> Target {
    Target {
        form,
        end,
        http: false,
        has_authority: false,
        userinfo: false,
        host_start: end,
        host_end: end,
        info_end: end,
        port_ok: true,
    }
}

/// `authority-form = uri-host ":" port` at `from` (RFC 9112 3.2.3;
/// `Target.authority`).
pub(super) fn authority_form(bytes: &[u8], from: usize) -> Option<Target> {
    let found = match host_port(bytes, from) {
        Some(found) => found,
        None => return None,
    };
    if !found.colon {
        return None;
    }
    let mut target = plain(Form::Authority, found.end);
    target.host_start = from;
    target.host_end = found.host_end;
    target.port_ok = connect_port(bytes, found.port, found.end);
    Some(target)
}

/// The request-target at `from`, in the one form the method allows
/// (`Target.Valid` and `Target.fitsMethod`): authority-form for CONNECT and
/// only for it; asterisk-form only for OPTIONS; origin-form when the target
/// starts with "/"; otherwise absolute-form.
pub(super) fn request_target(
    bytes: &[u8],
    from: usize,
    connect: bool,
    options: bool,
) -> Option<Target> {
    if connect {
        return authority_form(bytes, from);
    }
    let first = at(bytes, from);
    if first == b'/' as u16 {
        return match origin_form(bytes, from) {
            Some(end) => Some(plain(Form::Origin, end)),
            None => None,
        };
    }
    if first == b'*' as u16 {
        if !options {
            return None;
        }
        return Some(plain(Form::Asterisk, from.wrapping_add(1)));
    }
    match absolute_form(bytes, from) {
        Some(uri) => {
            let mut target = plain(Form::Absolute, uri.end);
            target.http = http_scheme(bytes, from, uri.scheme_end);
            target.has_authority = uri.has_authority;
            target.userinfo = uri.authority.userinfo;
            target.host_start = uri.authority.host_start;
            target.host_end = uri.authority.host_end;
            target.info_end = uri.authority.end;
            Some(target)
        }
        None => None,
    }
}

/// A request-line as far as it reads.
#[derive(Clone, Copy, Debug)]
pub(super) struct RequestLine {
    /// The line is `method SP request-target SP HTTP-version` with a token
    /// method and a target without SP, valid or not (`RecvRequestWords`).
    pub(super) words: bool,
    /// The line is a valid request-line (`RecvRequestLine`).
    pub(super) valid: bool,
    /// The method ends here; it starts the line.
    pub(super) method_end: usize,
    pub(super) target_start: usize,
    pub(super) target_end: usize,
    pub(super) version: Version,
    pub(super) target: Target,
}

/// The request-line `line` (RFC 9112 3; `RecvRequestLine`,
/// `RecvRequestWords`). `no_cr` says the line holds no CR.
pub(super) fn request_line(line: &[u8], no_cr: bool) -> RequestLine {
    let method_end = leading_short::<Token>(line);
    let target_start = method_end.wrapping_add(1);
    let mut out = RequestLine {
        words: false,
        valid: false,
        method_end,
        target_start,
        target_end: target_start,
        version: Version::HTTP_11,
        target: plain(Form::Origin, target_start),
    };
    if (method_end == 0) | (at(line, method_end) != b' ' as u16) {
        return out;
    }
    let method = part(line, 0, method_end);
    let mut stop = target_start;
    if let Some(target) = request_target(
        line,
        target_start,
        exact(method, b"CONNECT"),
        exact(method, b"OPTIONS"),
    ) {
        stop = target.end;
        if let Some(version) = version_tail(line, target.end) {
            out.words = true;
            out.valid = true;
            out.target_end = target.end;
            out.version = version;
            out.target = target;
            return out;
        }
    }
    // Not a valid request-line. The words still bound the target for the
    // length checks: it runs to the next SP.
    let end = stop.wrapping_add(scan::<NotSp>(line, stop));
    out.target_end = end;
    if end == target_start {
        return out;
    }
    if let Some(version) = version_tail(line, end) {
        out.words = no_cr;
        out.version = version;
    }
    out
}

/// What the start of a request-line that is longer than any the reader
/// takes, and not yet ended, already settles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Overlong {
    /// Every request-line it can become has a target over the limit
    /// (`RequestError.targetTooLong`).
    Target,
    /// Every one has a method over the limit, and some has a target within
    /// it (`RequestError.methodTooLong`).
    Method,
    /// It can become no request-line (`RequestError.badRequestLine`).
    Bad,
}

/// Whether `bytes` can start an HTTP-version that ends the line.
fn version_start(bytes: &[u8]) -> bool {
    let word = b"HTTP/";
    let mut i = 0usize;
    let mut fits = bytes.len() <= 8;
    while fits & (i < bytes.len()) {
        let byte = at(bytes, i);
        fits = if i < 5 {
            byte == at(word, i)
        } else if i == 6 {
            byte == b'.' as u16
        } else {
            is_digit(byte as u8)
        };
        i = i.wrapping_add(1);
    }
    fits
}

/// The unfinished request-line `line`, longer than `max_method +
/// max_target + 10` octets (`RequestErrorAt` for `targetTooLong`,
/// `methodTooLong` and `badRequestLine` on a line with no end yet).
pub(super) fn overlong_request_line(
    line: &[u8],
    has_cr: bool,
    max_method: usize,
    max_target: usize,
) -> Overlong {
    if has_cr {
        return Overlong::Bad;
    }
    let method_end = leading_short::<Token>(line);
    if method_end == 0 {
        return Overlong::Bad;
    }
    if method_end == line.len() {
        return Overlong::Method;
    }
    if at(line, method_end) != b' ' as u16 {
        return Overlong::Bad;
    }
    let target_start = method_end.wrapping_add(1);
    let target_end = target_start.wrapping_add(scan::<NotSp>(line, target_start));
    let target = target_end.wrapping_sub(target_start);
    if target_end != line.len() {
        // The target is over; an HTTP-version must be what is left.
        if (target == 0) | !version_start(tail(line, target_end.wrapping_add(1))) {
            return Overlong::Bad;
        }
    }
    if target > max_target {
        return Overlong::Target;
    }
    if method_end > max_method {
        return Overlong::Method;
    }
    // Not reached for a line over the bound: the method or the target is
    // over its limit.
    Overlong::Bad
}

/// A status-line (`StatusLine`).
#[derive(Clone, Copy, Debug)]
pub(super) struct StatusLine {
    pub(super) version: Version,
    /// `status-code = 3DIGIT`.
    pub(super) code: u16,
    /// Where the reason-phrase starts; it runs to the end of the line.
    pub(super) reason: usize,
}

/// The status-line `line`: `HTTP-version SP status-code SP [
/// reason-phrase ]` (RFC 9112 4; `RecvStatusLine`). `clean` says every
/// octet of the line is HTAB, SP, VCHAR or obs-text, which is all a
/// reason-phrase asks.
pub(super) fn status_line(line: &[u8], clean: bool) -> Option<StatusLine> {
    if !clean {
        return None;
    }
    let version = match http_version(line, 0) {
        Some(version) => version,
        None => return None,
    };
    let hundreds = at(line, 9);
    let tens = at(line, 10);
    let ones = at(line, 11);
    if (at(line, 8) != b' ' as u16) | (at(line, 12) != b' ' as u16) {
        return None;
    }
    if (hundreds > 255) | (tens > 255) | (ones > 255) {
        return None;
    }
    if !(is_digit(hundreds as u8) & is_digit(tens as u8) & is_digit(ones as u8)) {
        return None;
    }
    let code = hundreds
        .wrapping_sub(48)
        .wrapping_mul(100)
        .wrapping_add(tens.wrapping_sub(48).wrapping_mul(10))
        .wrapping_add(ones.wrapping_sub(48));
    Some(StatusLine {
        version,
        code,
        reason: 13,
    })
}
