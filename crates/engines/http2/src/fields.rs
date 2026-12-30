//! What a field list says (RFC 9113 sections 8.1.1, 8.2 and 8.3, with
//! RFC 9110 sections 5, 7.6.1 and 9, and RFC 3986 section 3): the spec's
//! `Interface.classify`, with the shared section checks of
//! `HttpSemantics.sectionValid` for HTTP/2.
//!
//! A field list is octets and lengths: field `i` is `lengths[i].name`
//! octets of name, then `lengths[i].value` octets of value, read in order
//! from `octets`. A length that runs past the end of `octets` stops there,
//! so every pair of slices is a field list.
//!
//! Comparing `:authority` with Host needs both origin keys (RFC 3986
//! section 6.2): they are written to scratch storage the engine allocates
//! at setup, three octets per field list octet plus 128.

use crate::FieldLengths;

/// RFC 9113 section 8.3: the section a field list is.
#[derive(Clone, Copy)]
pub enum Site {
    Request,
    Response,
    Trailers,
}

/// RFC 9113 section 8.1.1: the content-length a field list declares.
#[derive(Clone, Copy)]
pub enum Declared {
    Absent,
    Exactly(u64),
    /// At least 2^64.
    Beyond,
}

impl Declared {
    /// Whether a content-length is declared.
    pub fn present(self) -> bool {
        !matches!(self, Declared::Absent)
    }
}

/// What a field list says (the spec's `Fields`, as `classify` makes it).
#[derive(Clone, Copy)]
pub enum Classified {
    Malformed,
    /// Trailers carry no pseudo-header (`.trailers false`).
    Trailers,
    Request {
        head: bool,
        connect: bool,
        length: Declared,
    },
    Response {
        status: u32,
        length: Declared,
    },
}

/// Where a field starts, where its name ends and where its value ends.
#[derive(Clone, Copy)]
struct Bounds {
    start: usize,
    name_end: usize,
    value_end: usize,
}

/// The values of one name: none, exactly one (its octets), or more.
#[derive(Clone, Copy)]
enum Found {
    Absent,
    One(usize, usize),
    Many,
}

/// The ASCII words the checks compare with, concatenated (`Word::row`).
const WORDS: [u8; 151] = *b":method:scheme:authority:path:statusteconnectionproxy-connectionkeep-alivetransfer-encodingupgradecontent-lengthhosthttphttpsCONNECTHEADOPTIONStrailers";

#[derive(Clone, Copy)]
enum Word {
    Method,
    Scheme,
    Authority,
    Path,
    Status,
    Te,
    Connection,
    ProxyConnection,
    KeepAlive,
    TransferEncoding,
    Upgrade,
    ContentLength,
    Host,
    Http,
    Https,
    Connect,
    Head,
    Options,
    Trailers,
}

impl Word {
    /// Where the word is in `WORDS`, and its length.
    fn row(self) -> (usize, usize) {
        match self {
            Word::Method => (0, 7),
            Word::Scheme => (7, 7),
            Word::Authority => (14, 10),
            Word::Path => (24, 5),
            Word::Status => (29, 7),
            Word::Te => (36, 2),
            Word::Connection => (38, 10),
            Word::ProxyConnection => (48, 16),
            Word::KeepAlive => (64, 10),
            Word::TransferEncoding => (74, 17),
            Word::Upgrade => (91, 7),
            Word::ContentLength => (98, 14),
            Word::Host => (112, 4),
            Word::Http => (116, 4),
            Word::Https => (120, 5),
            Word::Connect => (125, 7),
            Word::Head => (132, 4),
            Word::Options => (136, 7),
            Word::Trailers => (143, 8),
        }
    }
}

/// RFC 5234 appendix B.1: DIGIT.
fn digit(b: u8) -> bool {
    (48 <= b) & (b <= 57)
}

fn upper(b: u8) -> bool {
    (65 <= b) & (b <= 90)
}

/// RFC 5234 appendix B.1: ALPHA.
fn alpha(b: u8) -> bool {
    upper(b) | ((97 <= b) & (b <= 122))
}

/// RFC 3986 section 2.1: HEXDIG, either case.
fn hexdig(b: u8) -> bool {
    digit(b) | ((65 <= b) & (b <= 70)) | ((97 <= b) & (b <= 102))
}

/// RFC 9110 section 5.1: ASCII case folding.
fn lower(b: u8) -> u8 {
    if upper(b) { b + 32 } else { b }
}

/// RFC 9110 section 5.6.2: tchar.
fn tchar(b: u8) -> bool {
    let mark = match b {
        33 | 35 | 36 | 37 | 38 | 39 | 42 | 43 | 45 | 46 | 94 | 95 | 96 | 124 | 126 => true,
        _ => false,
    };
    digit(b) | alpha(b) | mark
}

/// RFC 3986 section 2.3: unreserved.
fn unreserved(b: u8) -> bool {
    let mark = match b {
        45 | 46 | 95 | 126 => true,
        _ => false,
    };
    alpha(b) | digit(b) | mark
}

/// RFC 3986 section 2.2: sub-delims.
fn subdelim(b: u8) -> bool {
    match b {
        33 | 36 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 59 | 61 => true,
        _ => false,
    }
}

/// RFC 3986 section 3.3: pchar, less pct-encoded.
fn pchar(b: u8) -> bool {
    unreserved(b) | subdelim(b) | (b == 58) | (b == 64)
}

/// SP or HTAB (RFC 9110 section 5.6.3).
fn wsp(b: u8) -> bool {
    (b == 32) | (b == 9)
}

/// The octet classes `uriChars` admits besides pct-encoded octets.
#[derive(Clone, Copy)]
enum Class {
    /// reg-name: unreserved and sub-delims.
    Name,
    /// userinfo and IPvFuture: those and ":".
    User,
    /// path: pchar and "/".
    Path,
    /// query: pchar, "/" and "?".
    Query,
}

fn allowed(class: Class, b: u8) -> bool {
    match class {
        Class::Name => unreserved(b) | subdelim(b),
        Class::User => unreserved(b) | subdelim(b) | (b == 58),
        Class::Path => pchar(b) | (b == 47),
        Class::Query => pchar(b) | (b == 47) | (b == 63),
    }
}

/// `octets[start..end]` is `word`, exactly.
fn is(octets: &[u8], start: usize, end: usize, word: Word) -> bool {
    let (at, len) = word.row();
    if end - start != len {
        return false;
    }
    let mut k = 0;
    while k < len {
        if octets[start + k] != WORDS[at + k] {
            return false;
        }
        k += 1;
    }
    true
}

/// `octets[start..end]` is `word` after ASCII case folding (`sameName`).
fn same(octets: &[u8], start: usize, end: usize, word: Word) -> bool {
    let (at, len) = word.row();
    if end - start != len {
        return false;
    }
    let mut k = 0;
    while k < len {
        if lower(octets[start + k]) != lower(WORDS[at + k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// The first `sep` in `octets[start..end]`, or `end`.
fn find(octets: &[u8], start: usize, end: usize, sep: u8) -> usize {
    let mut at = start;
    while at < end {
        if octets[at] == sep {
            return at;
        }
        at += 1;
    }
    end
}

/// Every octet of `octets[start..end]` is a DIGIT.
fn digits(octets: &[u8], start: usize, end: usize) -> bool {
    let mut at = start;
    while at < end {
        if !digit(octets[at]) {
            return false;
        }
        at += 1;
    }
    true
}

/// RFC 3986 sections 2.1 and 3 (`uriChars`): each octet is in `class`, or
/// starts a "%" and two HEXDIG.
fn uri_chars(octets: &[u8], start: usize, end: usize, class: Class) -> bool {
    let mut at = start;
    while at < end {
        let b = octets[at];
        if b == 37 {
            if end - at < 3 {
                return false;
            }
            if !(hexdig(octets[at + 1]) & hexdig(octets[at + 2])) {
                return false;
            }
            at += 3;
        } else {
            if !allowed(class, b) {
                return false;
            }
            at += 1;
        }
    }
    true
}

/// The value of the decimal `octets[start..end]`, all DIGIT; `None` from
/// `limit` on.
fn decimal_below(octets: &[u8], start: usize, end: usize, limit: u64) -> Option<u64> {
    let mut value: u64 = 0;
    let mut at = start;
    while at < end {
        let d = (octets[at] - 48) as u64;
        if value > (limit - d) / 10 {
            return None;
        }
        value = value * 10 + d;
        if value >= limit {
            return None;
        }
        at += 1;
    }
    Some(value)
}

/// RFC 3986 section 3.2.2: dec-octet.
fn dec_octet(octets: &[u8], start: usize, end: usize) -> bool {
    let len = end - start;
    if (len == 0) | (3 < len) {
        return false;
    }
    if (1 < len) & (octets[start] == 48) {
        return false;
    }
    if !digits(octets, start, end) {
        return false;
    }
    match decimal_below(octets, start, end, 256) {
        Some(_) => true,
        None => false,
    }
}

/// RFC 3986 section 3.2.2: IPv4address, four dec-octets split at ".".
fn ipv4(octets: &[u8], start: usize, end: usize) -> bool {
    let mut parts = 0;
    let mut at = start;
    while at <= end {
        let stop = find(octets, at, end, 46);
        if !dec_octet(octets, at, stop) {
            return false;
        }
        parts += 1;
        if stop == end {
            return parts == 4;
        }
        if parts == 4 {
            return false;
        }
        at = stop + 1;
    }
    false
}

/// RFC 3986 section 3.2.2: h16.
fn h16(octets: &[u8], start: usize, end: usize) -> bool {
    let len = end - start;
    if (len == 0) | (4 < len) {
        return false;
    }
    all_hex(octets, start, end)
}

/// RFC 3986 section 3.2.2 (`ipv6Pieces`): the pieces on one side of "::",
/// a final IPv4address counting two when `last`. `None` when not pieces.
fn ipv6_pieces(octets: &[u8], start: usize, end: usize, last: bool) -> Option<usize> {
    if start == end {
        return Some(0);
    }
    let mut count = 0;
    let mut at = start;
    while at <= end {
        let stop = find(octets, at, end, 58);
        if stop == end {
            if h16(octets, at, stop) {
                return Some(count + 1);
            }
            if last & ipv4(octets, at, stop) {
                return Some(count + 2);
            }
            return None;
        }
        if !h16(octets, at, stop) {
            return None;
        }
        count += 1;
        at = stop + 1;
    }
    None
}

/// RFC 3986 section 3.2.2: IPv6address, all nine forms.
fn ipv6(octets: &[u8], start: usize, end: usize) -> bool {
    let mut at = start;
    while at + 1 < end {
        if (octets[at] == 58) & (octets[at + 1] == 58) {
            let left = ipv6_pieces(octets, start, at, false);
            let right = ipv6_pieces(octets, at + 2, end, true);
            return match left {
                Some(n) => match right {
                    Some(m) => n + m <= 7,
                    None => false,
                },
                None => false,
            };
        }
        at += 1;
    }
    match ipv6_pieces(octets, start, end, true) {
        Some(n) => n == 8,
        None => false,
    }
}

/// RFC 3986 section 3.2.2: IPvFuture.
fn ipv_future(octets: &[u8], start: usize, end: usize) -> bool {
    if start == end {
        return false;
    }
    let v = octets[start];
    if (v != 118) & (v != 86) {
        return false;
    }
    let dot = find(octets, start + 1, end, 46);
    if (dot == end) | (dot == start + 1) | (dot + 1 == end) {
        return false;
    }
    all_hex(octets, start + 1, dot) & all_in(octets, dot + 1, end, Class::User)
}

/// Every octet of `octets[start..end]` is a HEXDIG.
fn all_hex(octets: &[u8], start: usize, end: usize) -> bool {
    let mut at = start;
    while at < end {
        if !hexdig(octets[at]) {
            return false;
        }
        at += 1;
    }
    true
}

/// Every octet of `octets[start..end]` is in `class`.
fn all_in(octets: &[u8], start: usize, end: usize, class: Class) -> bool {
    let mut at = start;
    while at < end {
        if !allowed(class, octets[at]) {
            return false;
        }
        at += 1;
    }
    true
}

/// RFC 3986 section 3.2.2: host.
fn host(octets: &[u8], start: usize, end: usize) -> bool {
    if start == end {
        return true;
    }
    if octets[start] == 91 {
        if end - start < 2 {
            return false;
        }
        if octets[end - 1] != 93 {
            return false;
        }
        return ipv6(octets, start + 1, end - 1) | ipv_future(octets, start + 1, end - 1);
    }
    uri_chars(octets, start, end, Class::Name)
}

/// RFC 3986 section 3.2 (`hostPort`): where the host ends and the port
/// starts in `octets[start..end]`: the port is `octets[port..end]` when
/// `port <= end`, absent when `port` is `end + 1`. `None` when a bracketed
/// host is not closed, or is followed by anything but ":".
fn host_port(octets: &[u8], start: usize, end: usize) -> Option<(usize, usize)> {
    if start == end {
        return Some((end, end + 1));
    }
    if octets[start] == 91 {
        let close = find(octets, start + 1, end, 93);
        if close == end {
            return None;
        }
        if close + 1 == end {
            return Some((end, end + 1));
        }
        if octets[close + 1] == 58 {
            return Some((close + 1, close + 2));
        }
        return None;
    }
    let colon = find(octets, start, end, 58);
    if colon == end {
        Some((end, end + 1))
    } else {
        Some((colon, colon + 1))
    }
}

/// RFC 3986 section 3.2 (`authority`).
fn authority(octets: &[u8], start: usize, end: usize) -> bool {
    let at = find(octets, start, end, 64);
    let from = if at == end {
        start
    } else {
        if !uri_chars(octets, start, at, Class::User) {
            return false;
        }
        at + 1
    };
    match host_port(octets, from, end) {
        Some((host_end, port)) => {
            let port_ok = if port <= end {
                digits(octets, port, end)
            } else {
                true
            };
            host(octets, from, host_end) & port_ok
        }
        None => false,
    }
}

/// RFC 9110 section 9.3.6 (`connectAuthority`): a nonempty host and an
/// explicit decimal port below 65536.
fn connect_authority(octets: &[u8], start: usize, end: usize) -> bool {
    match host_port(octets, start, end) {
        Some((host_end, port)) => {
            if (port > end) | (host_end == start) {
                return false;
            }
            if (port == end) | !digits(octets, port, end) {
                return false;
            }
            let below = match decimal_below(octets, port, end, 65536) {
                Some(_) => true,
                None => false,
            };
            below & host(octets, start, host_end)
        }
        None => false,
    }
}

/// RFC 3986 section 3.1: scheme.
fn scheme(octets: &[u8], start: usize, end: usize) -> bool {
    if start == end {
        return false;
    }
    if !alpha(octets[start]) {
        return false;
    }
    let mut at = start + 1;
    while at < end {
        let b = octets[at];
        let ok = alpha(b) | digit(b) | (b == 43) | (b == 45) | (b == 46);
        if !ok {
            return false;
        }
        at += 1;
    }
    true
}

/// RFC 9113 section 8.3.1 (`requestPath`, HTTP/2): ":path" is "*" for
/// OPTIONS, empty only for a scheme other than http and https, or an
/// absolute path with an optional query.
fn request_path(octets: &[u8], path: (usize, usize), method: (usize, usize), http: bool) -> bool {
    let (start, end) = path;
    if start == end {
        return !http;
    }
    if (end - start == 1) & (octets[start] == 42) {
        return is(octets, method.0, method.1, Word::Options);
    }
    let question = find(octets, start, end, 63);
    if octets[start] != 47 {
        return false;
    }
    if !uri_chars(octets, start, question, Class::Path) {
        return false;
    }
    if question == end {
        return true;
    }
    uri_chars(octets, question + 1, end, Class::Query)
}

/// RFC 9113 section 8.3.1: an http or https ":authority" has no userinfo
/// and a nonempty host.
fn http_authority(octets: &[u8], start: usize, end: usize) -> bool {
    if find(octets, start, end, 64) != end {
        return false;
    }
    match host_port(octets, start, end) {
        Some((host_end, _)) => host_end != start,
        None => false,
    }
}

/// Field `i`, which starts at `start`.
fn bounds(octets: &[u8], lengths: &[FieldLengths], start: usize, i: usize) -> Bounds {
    let len = octets.len();
    let name = lengths[i].name as usize;
    let name_end = if name <= len - start {
        start + name
    } else {
        len
    };
    let value = lengths[i].value as usize;
    let value_end = if value <= len - name_end {
        name_end + value
    } else {
        len
    };
    Bounds {
        start,
        name_end,
        value_end,
    }
}

/// Field `i` of a list as stored: its name and value lengths as cut, and
/// where the next field starts.
#[derive(Clone, Copy)]
pub(crate) struct Cut {
    pub(crate) lengths: FieldLengths,
    pub(crate) end: usize,
}

/// Field `i`, which starts at `start`, as stored.
pub(crate) fn cut(octets: &[u8], lengths: &[FieldLengths], start: usize, i: usize) -> Cut {
    let f = bounds(octets, lengths, start, i);
    Cut {
        lengths: FieldLengths {
            name: (f.name_end - f.start) as u32,
            value: (f.value_end - f.name_end) as u32,
        },
        end: f.value_end,
    }
}

/// The octets the field list takes: where its last field ends.
pub(crate) fn end(octets: &[u8], lengths: &[FieldLengths]) -> usize {
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        start = bounds(octets, lengths, start, i).value_end;
        i += 1;
    }
    start
}

/// RFC 9113 section 8.3: the name starts with ":".
fn pseudo(octets: &[u8], f: Bounds) -> bool {
    if f.start == f.name_end {
        return false;
    }
    octets[f.start] == 58
}

/// The value octets as `HttpSemantics.evaluated` reads them: a
/// pseudo-header's whole value, any other field's value less SP and
/// HTAB at either end.
fn evaluated(octets: &[u8], f: Bounds) -> (usize, usize) {
    if pseudo(octets, f) {
        return (f.name_end, f.value_end);
    }
    trim(octets, f.name_end, f.value_end)
}

/// RFC 9113 section 8.2.1 (`fieldValid`): a lowercase token name (less
/// a pseudo-header's ":"), and a value of HTAB, SP, VCHAR and obs-text
/// that neither starts nor ends with SP or HTAB.
fn field_valid(octets: &[u8], f: Bounds) -> bool {
    let first = if pseudo(octets, f) {
        f.start + 1
    } else {
        f.start
    };
    if first == f.name_end {
        return false;
    }
    if !lower_token(octets, first, f.name_end) {
        return false;
    }
    if !value_octets(octets, f.name_end, f.value_end) {
        return false;
    }
    if f.name_end == f.value_end {
        return true;
    }
    !wsp(octets[f.name_end]) & !wsp(octets[f.value_end - 1])
}

fn all_valid(octets: &[u8], lengths: &[FieldLengths]) -> bool {
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if !field_valid(octets, f) {
            return false;
        }
        start = f.value_end;
        i += 1;
    }
    true
}

/// RFC 9113 section 8.3: pseudo-header fields come first
/// (`pseudoOrder`).
fn pseudo_first(octets: &[u8], lengths: &[FieldLengths]) -> bool {
    let mut regular = false;
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if pseudo(octets, f) {
            if regular {
                return false;
            }
        } else {
            regular = true;
        }
        start = f.value_end;
        i += 1;
    }
    true
}

/// Fields named exactly `octets[start..end]`.
fn named(octets: &[u8], lengths: &[FieldLengths], start: usize, end: usize) -> usize {
    let mut count = 0;
    let mut from = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, from, i);
        if same_octets(octets, f.start, f.name_end, start, end) {
            count += 1;
        }
        from = f.value_end;
        i += 1;
    }
    count
}

/// RFC 9113 section 8.3: no pseudo-header name repeats
/// (`pseudoUnique`).
fn pseudo_unique(octets: &[u8], lengths: &[FieldLengths]) -> bool {
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if pseudo(octets, f) {
            if named(octets, lengths, f.start, f.name_end) != 1 {
                return false;
            }
        }
        start = f.value_end;
        i += 1;
    }
    true
}

/// RFC 9113 sections 8.2.2 and 8.3 (`sectionFields`, less the checks
/// `fieldValid` already makes): no connection-specific field, and only
/// the pseudo-header fields of `site`.
fn names_allowed(octets: &[u8], lengths: &[FieldLengths], site: Site) -> bool {
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if connection_specific(octets, f.start, f.name_end) {
            return false;
        }
        if pseudo(octets, f) & !pseudo_allowed(octets, f.start, f.name_end, site) {
            return false;
        }
        start = f.value_end;
        i += 1;
    }
    true
}

/// RFC 9113 section 8.2.2 (`teValid`): TE only in a request, and each
/// nonempty member is "trailers".
fn te_valid(octets: &[u8], lengths: &[FieldLengths], site: Site) -> bool {
    let request = match site {
        Site::Request => true,
        _ => false,
    };
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if same(octets, f.start, f.name_end, Word::Te) {
            if !request {
                return false;
            }
            let (from, to) = evaluated(octets, f);
            if !te_members(octets, from, to) {
                return false;
            }
        }
        start = f.value_end;
        i += 1;
    }
    true
}

/// `evaluatedValues fs word`: whether there is no value, exactly one
/// (its octets), or more.
fn evaluated_one(octets: &[u8], lengths: &[FieldLengths], word: Word) -> Found {
    let mut found = Found::Absent;
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if same(octets, f.start, f.name_end, word) {
            let (from, to) = evaluated(octets, f);
            found = match found {
                Found::Absent => Found::One(from, to),
                _ => Found::Many,
            };
        }
        start = f.value_end;
        i += 1;
    }
    found
}

/// Whether `evaluatedValues fs word` is empty.
fn absent(octets: &[u8], lengths: &[FieldLengths], word: Word) -> bool {
    match evaluated_one(octets, lengths, word) {
        Found::Absent => true,
        _ => false,
    }
}

/// `values fs word` of the H2 spec (exact names, whole values): whether
/// there is none, exactly one (its octets), or more.
fn one(octets: &[u8], lengths: &[FieldLengths], word: Word) -> Found {
    let mut found = Found::Absent;
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if is(octets, f.start, f.name_end, word) {
            found = match found {
                Found::Absent => Found::One(f.name_end, f.value_end),
                _ => Found::Many,
            };
        }
        start = f.value_end;
        i += 1;
    }
    found
}

/// RFC 9113 section 8.3.1 (`requestPseudo`, HTTP/2).
fn request_pseudo(octets: &[u8], lengths: &[FieldLengths]) -> bool {
    let (m0, m1) = match evaluated_one(octets, lengths, Word::Method) {
        Found::One(m0, m1) => (m0, m1),
        _ => return false,
    };
    if is(octets, m0, m1, Word::Connect) {
        let bare = absent(octets, lengths, Word::Scheme) & absent(octets, lengths, Word::Path);
        return bare
            & !absent(octets, lengths, Word::Authority)
            & authorities_connect(octets, lengths);
    }
    let (s0, s1) = match evaluated_one(octets, lengths, Word::Scheme) {
        Found::One(s0, s1) => (s0, s1),
        _ => return false,
    };
    let (p0, p1) = match evaluated_one(octets, lengths, Word::Path) {
        Found::One(p0, p1) => (p0, p1),
        _ => return false,
    };
    let http = same(octets, s0, s1, Word::Http) | same(octets, s0, s1, Word::Https);
    if !(token(octets, m0, m1) & scheme(octets, s0, s1)) {
        return false;
    }
    if !request_path(octets, (p0, p1), (m0, m1), http) {
        return false;
    }
    if !authorities_valid(octets, lengths, http) {
        return false;
    }
    // http and https have a mandatory authority: an ":authority" or a Host,
    // and neither of them empty.
    !http
        | ((!absent(octets, lengths, Word::Authority) | !absent(octets, lengths, Word::Host))
            & nonempty_values(octets, lengths, Word::Authority)
            & nonempty_values(octets, lengths, Word::Host))
}

/// Every evaluated value of `word` is nonempty.
fn nonempty_values(octets: &[u8], lengths: &[FieldLengths], word: Word) -> bool {
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if same(octets, f.start, f.name_end, word) {
            let (from, to) = evaluated(octets, f);
            if from == to {
                return false;
            }
        }
        start = f.value_end;
        i += 1;
    }
    true
}

/// Every ":authority" value is a CONNECT authority.
fn authorities_connect(octets: &[u8], lengths: &[FieldLengths]) -> bool {
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if same(octets, f.start, f.name_end, Word::Authority) {
            let (from, to) = evaluated(octets, f);
            if !connect_authority(octets, from, to) {
                return false;
            }
        }
        start = f.value_end;
        i += 1;
    }
    true
}

/// Every ":authority" value is an authority, and for http and https
/// one with no userinfo and a nonempty host.
fn authorities_valid(octets: &[u8], lengths: &[FieldLengths], http: bool) -> bool {
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if same(octets, f.start, f.name_end, Word::Authority) {
            let (from, to) = evaluated(octets, f);
            if !authority(octets, from, to) {
                return false;
            }
            if http & !http_authority(octets, from, to) {
                return false;
            }
        }
        start = f.value_end;
        i += 1;
    }
    true
}

/// RFC 9113 section 8.3.2 (`responsePseudo`): one ":status" of three
/// digits, 100 to 599, not 101.
fn response_pseudo(octets: &[u8], lengths: &[FieldLengths]) -> bool {
    match evaluated_one(octets, lengths, Word::Status) {
        Found::One(from, to) => status(octets, from, to) != 0,
        _ => false,
    }
}

/// `HttpSemantics.sectionValid .http2 site`, with no extension fields.
fn section_valid(octets: &[u8], lengths: &[FieldLengths], site: Site) -> bool {
    let fields = pseudo_first(octets, lengths) & pseudo_unique(octets, lengths);
    if !(fields & te_valid(octets, lengths, site) & names_allowed(octets, lengths, site)) {
        return false;
    }
    match site {
        Site::Request => request_pseudo(octets, lengths),
        Site::Response => response_pseudo(octets, lengths),
        Site::Trailers => true,
    }
}

/// RFC 9113 section 8.1.1 (`contentLength`): every content-length value
/// is the same decimal number. `None` when one is not. The first value is
/// kept past its leading zeros, so each later value is scanned once.
fn content_length(octets: &[u8], lengths: &[FieldLengths]) -> Option<Declared> {
    let mut first = (0, 0);
    let mut seen = false;
    let mut start = 0;
    let mut i = 0;
    while i < lengths.len() {
        let f = bounds(octets, lengths, start, i);
        if is(octets, f.start, f.name_end, Word::ContentLength) {
            let (from, to) = (f.name_end, f.value_end);
            if (from == to) | !digits(octets, from, to) {
                return None;
            }
            if seen {
                if !same_number(octets, first, (from, to)) {
                    return None;
                }
            } else {
                first = (significant(octets, from, to), to);
                seen = true;
            }
        }
        start = f.value_end;
        i += 1;
    }
    if !seen {
        return Some(Declared::Absent);
    }
    Some(declared(octets, first.0, first.1))
}

/// RFC 9113 section 8.3.1: some Host value names another origin than
/// ":authority" (`originKey` of each, RFC 3986 section 6.2), or there
/// is too little room to compare the two keys.
fn authority_differs(
    octets: &[u8],
    lengths: &[FieldLengths],
    scheme: (usize, usize),
    scratch: &mut [u8],
) -> bool {
    let (a0, a1) = match one(octets, lengths, Word::Authority) {
        Found::One(a0, a1) => (a0, a1),
        _ => return false,
    };
    let Some(key) = origin_key(octets, scheme, (a0, a1), scratch, 0) else {
        return true;
    };
    let mut start = 0;
    let mut i = 0;
    let mut differs = false;
    while (i < lengths.len()) & !differs {
        let f = bounds(octets, lengths, start, i);
        if is(octets, f.start, f.name_end, Word::Host) {
            differs = match origin_key(octets, scheme, (f.name_end, f.value_end), scratch, key.1) {
                Some(other) => !same_key(scratch, key, other),
                None => true,
            };
        }
        start = f.value_end;
        i += 1;
    }
    differs
}

/// Every octet of `octets[start..end]` is a tchar and not uppercase.
fn lower_token(octets: &[u8], start: usize, end: usize) -> bool {
    let mut at = start;
    while at < end {
        let b = octets[at];
        if !tchar(b) | upper(b) {
            return false;
        }
        at += 1;
    }
    true
}

/// Every octet of `octets[start..end]` is HTAB, SP, VCHAR or obs-text.
fn value_octets(octets: &[u8], start: usize, end: usize) -> bool {
    let mut at = start;
    while at < end {
        let b = octets[at];
        if !((b == 9) | ((32 <= b) & (b != 127))) {
            return false;
        }
        at += 1;
    }
    true
}

/// The octets of two ranges are equal.
fn same_octets(octets: &[u8], a0: usize, a1: usize, b0: usize, b1: usize) -> bool {
    if a1 - a0 != b1 - b0 {
        return false;
    }
    let mut k = 0;
    while k < a1 - a0 {
        if octets[a0 + k] != octets[b0 + k] {
            return false;
        }
        k += 1;
    }
    true
}

/// Two origin keys in `scratch` are equal.
fn same_key(scratch: &[u8], a: (usize, usize), b: (usize, usize)) -> bool {
    if (a.0 > a.1) | (a.1 > scratch.len()) | (b.0 > b.1) | (b.1 > scratch.len()) {
        return false;
    }
    same_octets(scratch, a.0, a.1, b.0, b.1)
}

/// `octets[start..end]` less SP and HTAB at either end (RFC 9110
/// section 5.5).
fn trim(octets: &[u8], start: usize, end: usize) -> (usize, usize) {
    let from = trim_front(octets, start, end);
    (from, trim_back(octets, from, end))
}

/// Where `octets[start..end]` stops starting with SP or HTAB.
fn trim_front(octets: &[u8], start: usize, end: usize) -> usize {
    let mut at = start;
    while at < end {
        if !wsp(octets[at]) {
            return at;
        }
        at += 1;
    }
    end
}

/// Where `octets[start..end]` stops ending with SP or HTAB.
fn trim_back(octets: &[u8], start: usize, end: usize) -> usize {
    let mut to = end;
    while start < to {
        if !wsp(octets[to - 1]) {
            return to;
        }
        to -= 1;
    }
    start
}

/// Each member of the comma-separated `octets[start..end]`, trimmed, is
/// empty or "trailers" (any case).
fn te_members(octets: &[u8], start: usize, end: usize) -> bool {
    let mut at = start;
    while at <= end {
        let stop = find(octets, at, end, 44);
        let (from, to) = trim(octets, at, stop);
        if (from != to) & !same(octets, from, to, Word::Trailers) {
            return false;
        }
        at = stop + 1;
    }
    true
}

/// RFC 9110 section 7.6.1: a connection-specific field name, any case.
fn connection_specific(octets: &[u8], start: usize, end: usize) -> bool {
    same(octets, start, end, Word::Connection)
        | same(octets, start, end, Word::ProxyConnection)
        | same(octets, start, end, Word::KeepAlive)
        | same(octets, start, end, Word::TransferEncoding)
        | same(octets, start, end, Word::Upgrade)
}

/// RFC 9113 sections 8.3.1 and 8.3.2: the pseudo-header fields of `site`.
fn pseudo_allowed(octets: &[u8], start: usize, end: usize, site: Site) -> bool {
    match site {
        Site::Request => {
            is(octets, start, end, Word::Method)
                | is(octets, start, end, Word::Scheme)
                | is(octets, start, end, Word::Authority)
                | is(octets, start, end, Word::Path)
        }
        Site::Response => is(octets, start, end, Word::Status),
        Site::Trailers => false,
    }
}

/// RFC 9110 section 5.6.2: token, `1*tchar`.
fn token(octets: &[u8], start: usize, end: usize) -> bool {
    if start == end {
        return false;
    }
    let mut at = start;
    while at < end {
        if !tchar(octets[at]) {
            return false;
        }
        at += 1;
    }
    true
}

/// RFC 9110 section 15: a status code of three digits, 100 to 599 and not
/// 101 (`parseStatus`, RFC 9113 section 8.6); 0 when it is not one.
fn status(octets: &[u8], start: usize, end: usize) -> u32 {
    if (end - start != 3) | !digits(octets, start, end) {
        return 0;
    }
    let value = (octets[start] - 48) as u32 * 100
        + (octets[start + 1] - 48) as u32 * 10
        + (octets[start + 2] - 48) as u32;
    if (value < 100) | (599 < value) | (value == 101) {
        0
    } else {
        value
    }
}

/// Where the first digit other than a leading zero is, or `end`.
fn significant(octets: &[u8], start: usize, end: usize) -> usize {
    let mut at = start;
    while at < end {
        if octets[at] != 48 {
            return at;
        }
        at += 1;
    }
    end
}

/// Two decimal numbers, all DIGIT, are equal, where `a` has no leading
/// zero.
fn same_number(octets: &[u8], a: (usize, usize), b: (usize, usize)) -> bool {
    let b0 = significant(octets, b.0, b.1);
    same_octets(octets, a.0, a.1, b0, b.1)
}

/// The decimal number `octets[start..end]`, all DIGIT.
fn declared(octets: &[u8], start: usize, end: usize) -> Declared {
    let from = significant(octets, start, end);
    if end - from > 20 {
        return Declared::Beyond;
    }
    let mut value: u64 = 0;
    let mut at = from;
    while at < end {
        let d = (octets[at] - 48) as u64;
        if value > (u64::MAX - d) / 10 {
            return Declared::Beyond;
        }
        value = value * 10 + d;
        at += 1;
    }
    Declared::Exactly(value)
}

/// A write position of `None` means a previous octet did not fit. Only
/// advance the position after writing the octet.
fn put(scratch: &mut [u8], at: Option<usize>, b: u8) -> Option<usize> {
    if let Some(i) = at {
        if i < scratch.len() {
            scratch[i] = b;
            return Some(i + 1);
        }
    }
    None
}

/// Copy the normalized octets to the key. For a host, encode each
/// character as UTF-8 (`ascii` of the `uriString`).
fn put_copy(
    scratch: &mut [u8],
    from: usize,
    to: usize,
    at: Option<usize>,
    utf8: bool,
) -> Option<usize> {
    let Some(start) = at else {
        return None;
    };
    if (from > to) | (to > start) | (start > scratch.len()) {
        return None;
    }
    let mut out = at;
    let mut k = from;
    while (k < to) & out.is_some() {
        let b = scratch[k];
        if utf8 & (b >= 128) {
            out = put(scratch, out, 0xc0 | (b >> 6));
            out = put(scratch, out, 0x80 | (b & 0x3f));
        } else {
            out = put(scratch, out, b);
        }
        k += 1;
    }
    out
}

/// The lowercase hexadecimal digit for `d`, below 16.
fn hex_char(d: u8) -> u8 {
    if d < 10 { d + 48 } else { d + 87 }
}

/// RFC 4291 section 2.2 (`hexText`): writes `value` in lowercase
/// hexadecimal, no leading zero.
fn put_hex(scratch: &mut [u8], at: Option<usize>, value: u32) -> Option<usize> {
    let value = value as u64;
    let mut place: u64 = 1;
    while place * 16 <= value {
        place *= 16;
    }
    let mut out = at;
    while place > 0 {
        out = put(scratch, out, hex_char(((value / place) % 16) as u8));
        place /= 16;
    }
    out
}

/// The value of one hexadecimal digit.
fn hex_value(b: u8) -> u32 {
    if digit(b) {
        (b - 48) as u32
    } else if (97 <= b) & (b <= 102) {
        (b - 87) as u32
    } else {
        (b - 55) as u32
    }
}

/// RFC 3986 section 6.2.2 (`percentNormalize`, then `lower`): writes
/// `octets[start..end]` to `scratch` from `at`, a pct-encoded unreserved
/// octet decoded, the rest folded to lower case. Returns where it ends
/// or `None` if it does not fit.
fn normalize(
    octets: &[u8],
    start: usize,
    end: usize,
    scratch: &mut [u8],
    at: usize,
) -> Option<usize> {
    if at > scratch.len() {
        return None;
    }
    let mut out = Some(at);
    let mut k = start;
    while (k < end) & out.is_some() {
        let b = octets[k];
        if (b == 37) & (end - k >= 3) {
            let x = octets[k + 1];
            let y = octets[k + 2];
            k += 3;
            if hexdig(x) & hexdig(y) {
                let decoded = (hex_value(x) * 16 + hex_value(y)) as u8;
                if unreserved(decoded) {
                    out = put(scratch, out, lower(decoded));
                    continue;
                }
            }
            out = put(scratch, out, 37);
            out = put(scratch, out, lower(x));
            out = put(scratch, out, lower(y));
        } else {
            out = put(scratch, out, lower(b));
            k += 1;
        }
    }
    out
}

/// Up to eight 16-bit words of an IPv6 address.
#[derive(Clone, Copy)]
struct Words {
    words: [u32; 8],
    count: usize,
}

/// `ipv4Words` of `scratch[start..end]`: four decimal parts of digits,
/// each below 256, as two words.
fn ipv4_words(scratch: &[u8], start: usize, end: usize, into: Words) -> Option<Words> {
    let mut parts = [0u32; 4];
    let mut count = 0;
    let mut at = start;
    while at <= end {
        let stop = find(scratch, at, end, 46);
        if (stop == at) | !digits(scratch, at, stop) | (count == 4) {
            return None;
        }
        match decimal_below(scratch, at, stop, 256) {
            Some(value) => parts[count] = value as u32,
            None => return None,
        }
        count += 1;
        at = stop + 1;
    }
    if (count != 4) | (into.count + 2 > 8) {
        return None;
    }
    let mut words = into;
    words.words[words.count] = parts[0] * 256 + parts[1];
    words.words[words.count + 1] = parts[2] * 256 + parts[3];
    words.count += 2;
    Some(words)
}

/// `hexWord` of `scratch[start..end]`: one to four hexadecimal digits.
fn hex_word(scratch: &[u8], start: usize, end: usize) -> Option<u32> {
    if (start == end) | (end - start > 4) {
        return None;
    }
    let mut value = 0;
    let mut at = start;
    while at < end {
        let b = scratch[at];
        if !hexdig(b) {
            return None;
        }
        value = value * 16 + hex_value(b);
        at += 1;
    }
    Some(value)
}

/// `ipv6Side` of `scratch[start..end]`: its ":"-separated groups as words,
/// the last one an IPv4 address when `ipv4` allows it. `None` past eight
/// words, where no address can be.
fn ipv6_side(scratch: &[u8], start: usize, end: usize, ipv4: bool) -> Option<Words> {
    let empty = Words {
        words: [0; 8],
        count: 0,
    };
    if start == end {
        return Some(empty);
    }
    let tail = last_group(scratch, start, end);
    let words = match hex_groups(scratch, start, tail, empty) {
        Some(words) => words,
        None => return None,
    };
    if find(scratch, tail, end, 46) != end {
        if ipv4 {
            ipv4_words(scratch, tail, end, words)
        } else {
            None
        }
    } else {
        match hex_word(scratch, tail, end) {
            Some(word) => push_word(words, word),
            None => None,
        }
    }
}

/// Where the last ":"-separated group of `scratch[start..end]` starts.
fn last_group(scratch: &[u8], start: usize, end: usize) -> usize {
    let mut at = end;
    while start < at {
        if scratch[at - 1] == 58 {
            return at;
        }
        at -= 1;
    }
    start
}

/// The groups of `scratch[start..tail]`, each ended by ":", as words after
/// `into`; none may hold ".".
fn hex_groups(scratch: &[u8], start: usize, tail: usize, into: Words) -> Option<Words> {
    let mut words = into;
    let mut at = start;
    while at < tail {
        let stop = find(scratch, at, tail, 58);
        if find(scratch, at, stop, 46) != stop {
            return None;
        }
        match hex_word(scratch, at, stop) {
            Some(word) => match push_word(words, word) {
                Some(more) => words = more,
                None => return None,
            },
            None => return None,
        }
        at = stop + 1;
    }
    Some(words)
}

/// `words` with `word` after them; `None` past eight.
fn push_word(words: Words, word: u32) -> Option<Words> {
    if words.count == 8 {
        return None;
    }
    let mut more = words;
    more.words[more.count] = word;
    more.count += 1;
    Some(more)
}

/// Where the first "::" in `scratch[start..end]` starts, or `end`.
fn double_colon(scratch: &[u8], start: usize, end: usize) -> usize {
    let mut at = start;
    while at + 1 < end {
        if (scratch[at] == 58) & (scratch[at + 1] == 58) {
            return at;
        }
        at += 1;
    }
    end
}

/// `ipv6Words` of `scratch[start..end]`: the eight words of an IPv6
/// address, at most one "::" standing for the missing ones.
fn ipv6_words(scratch: &[u8], start: usize, end: usize) -> Option<[u32; 8]> {
    let at = double_colon(scratch, start, end);
    if at == end {
        return match ipv6_side(scratch, start, end, true) {
            Some(words) => {
                if words.count == 8 {
                    Some(words.words)
                } else {
                    None
                }
            }
            None => None,
        };
    }
    if double_colon(scratch, at + 2, end) != end {
        return None;
    }
    let left = match ipv6_side(scratch, start, at, false) {
        Some(words) => words,
        None => return None,
    };
    let right = match ipv6_side(scratch, at + 2, end, true) {
        Some(words) => words,
        None => return None,
    };
    if left.count + right.count >= 8 {
        return None;
    }
    let mut out = [0u32; 8];
    let mut k = 0;
    while k < left.count {
        out[k] = left.words[k];
        k += 1;
    }
    k = 0;
    while k < right.count {
        out[8 - right.count + k] = right.words[k];
        k += 1;
    }
    Some(out)
}

/// `canonicalHost` of the host `scratch[start..end]`, followed by "]" when
/// `bracket`, written as UTF-8 from `at`; returns where it ends.
fn put_host(
    scratch: &mut [u8],
    start: usize,
    end: usize,
    bracket: bool,
    at: usize,
) -> Option<usize> {
    if (start > end) | (end > at) | (at > scratch.len()) {
        return None;
    }
    let (opened, closed) = if start < end {
        (scratch[start] == 91, bracket | (scratch[end - 1] == 93))
    } else {
        (false, bracket)
    };
    if opened & closed {
        let inner_end = if bracket { end } else { end - 1 };
        match ipv6_words(scratch, start + 1, inner_end) {
            Some(words) => {
                let mut out = put(scratch, Some(at), 91);
                let mut k = 0;
                while k < 8 {
                    if k > 0 {
                        out = put(scratch, out, 58);
                    }
                    out = put_hex(scratch, out, words[k]);
                    k += 1;
                }
                return put(scratch, out, 93);
            }
            None => {}
        }
    }
    let out = put_copy(scratch, start, end, Some(at), true);
    if bracket { put(scratch, out, 93) } else { out }
}

/// The separator the authority splits at (`originKey`): "]:" after a
/// bracketed host, ":" otherwise. Where the only one starts, `end` when
/// there is none, and `end + 1` when there are more.
fn split_at(scratch: &[u8], start: usize, end: usize, bracket: bool) -> usize {
    let width = if bracket { 2 } else { 1 };
    let mut found = end;
    let mut at = start;
    while at + width <= end {
        let hit = separator_at(scratch, at, bracket);
        if hit {
            if found != end {
                return end + 1;
            }
            found = at;
            at += width;
        } else {
            at += 1;
        }
    }
    found
}

/// The separator starts at `scratch[at]`: "]:" when `bracket`, else ":".
/// When `bracket`, `at + 1` is in range.
fn separator_at(scratch: &[u8], at: usize, bracket: bool) -> bool {
    if bracket {
        if scratch[at] != 93 {
            return false;
        }
        return scratch[at + 1] == 58;
    }
    scratch[at] == 58
}

/// RFC 3986 sections 3.2 and 6.2.3. Write the normalized authority,
/// then its origin key. Only return a range for a complete key. The
/// scheme is the same for both keys compared.
fn origin_key(
    octets: &[u8],
    scheme: (usize, usize),
    value: (usize, usize),
    scratch: &mut [u8],
    at: usize,
) -> Option<(usize, usize)> {
    let Some(end) = normalize(octets, value.0, value.1, scratch, at) else {
        return None;
    };
    let bracket = if at < end { scratch[at] == 91 } else { false };
    let split = split_at(scratch, at, end, bracket);
    let key_end = if split >= end {
        put_host(scratch, at, end, false, end)
    } else {
        let port = if bracket { split + 2 } else { split + 1 };
        let http = same(octets, scheme.0, scheme.1, Word::Http);
        let https = same(octets, scheme.0, scheme.1, Word::Https);
        match port_kind(scratch, port, end, http, https) {
            Port::Default => put_host(scratch, at, split, bracket, end),
            Port::Number(from) => {
                let host_end = put_host(scratch, at, split, bracket, end);
                let mut out = put(scratch, host_end, 58);
                if from == end {
                    out = put(scratch, out, 48);
                }
                put_copy(scratch, from, end, out, false)
            }
            Port::Other => put_copy(scratch, at, end, Some(end), false),
        }
    };
    match key_end {
        Some(stop) => Some((end, stop)),
        None => None,
    }
}

/// What the port of an authority is to its origin key.
#[derive(Clone, Copy)]
enum Port {
    /// Empty, or the scheme's default port (`defaultPort`).
    Default,
    /// Another decimal port; its significant digits start at the position.
    Number(usize),
    /// Not a number (`portNumber` is `none`): the key is the whole
    /// normalized authority.
    Other,
}

/// RFC 3986 section 6.2.3: the port `scratch[port..end]` under an http
/// (`http`) or https (`https`) scheme.
fn port_kind(scratch: &[u8], port: usize, end: usize, http: bool, https: bool) -> Port {
    if port == end {
        return Port::Default;
    }
    if !digits(scratch, port, end) {
        return Port::Other;
    }
    let from = significant(scratch, port, end);
    if end - from <= 3 {
        let mut value = 0;
        let mut k = from;
        while k < end {
            value = value * 10 + (scratch[k] - 48) as u32;
            k += 1;
        }
        if (http & (value == 80)) | (https & (value == 443)) {
            return Port::Default;
        }
    }
    Port::Number(from)
}

/// The spec's `classify` of the field list `octets`, `lengths` as `site` (`sectionSite`).
pub fn classify(
    octets: &[u8],
    lengths: &[FieldLengths],
    site: Site,
    scratch: &mut [u8],
) -> Classified {
    if !all_valid(octets, lengths) {
        return Classified::Malformed;
    }
    if !section_valid(octets, lengths, site) {
        return Classified::Malformed;
    }
    let length = match site {
        Site::Trailers => return Classified::Trailers,
        _ => match content_length(octets, lengths) {
            Some(length) => length,
            None => return Classified::Malformed,
        },
    };
    match site {
        Site::Request => request(octets, lengths, length, scratch),
        _ => response(octets, lengths, length),
    }
}

/// A request's `classify`, past the section checks.
fn request(
    octets: &[u8],
    lengths: &[FieldLengths],
    length: Declared,
    scratch: &mut [u8],
) -> Classified {
    let (m0, m1) = match one(octets, lengths, Word::Method) {
        Found::One(m0, m1) => (m0, m1),
        _ => return Classified::Malformed,
    };
    let connect = is(octets, m0, m1, Word::Connect);
    if !connect {
        let scheme = match one(octets, lengths, Word::Scheme) {
            Found::One(s0, s1) => (s0, s1),
            _ => return Classified::Malformed,
        };
        if authority_differs(octets, lengths, scheme, scratch) {
            return Classified::Malformed;
        }
    }
    Classified::Request {
        head: is(octets, m0, m1, Word::Head),
        connect,
        length,
    }
}

/// A response's `classify`, past the section checks.
fn response(octets: &[u8], lengths: &[FieldLengths], length: Declared) -> Classified {
    let (from, to) = match one(octets, lengths, Word::Status) {
        Found::One(from, to) => (from, to),
        _ => return Classified::Malformed,
    };
    let value = status(octets, from, to);
    if value == 0 {
        return Classified::Malformed;
    }
    Classified::Response {
        status: value,
        length,
    }
}
