//! A complete head, read from one contiguous slice and the lines the
//! scanner found in it: the start-line, the field lines, then the facts the
//! framing and the connection need (RFC 9112 3 to 6 and 9.3), and last the
//! one outcome reported for it.

use super::class::{at, exact, part, put, set_word, spaces, trimmed, word};
use super::field::{
    CONNECTION, CONTENT_LENGTH, Connection, ContentLength, EXPECT, HOST, KNOWN, Shape,
    TRANSFER_ENCODING, UPGRADE, connection, content_length, expect, field_line, transfer_encoding,
    upgrade,
};
use super::lines::{Row, Scanner, row, set_row};
use super::start::{Form, RequestLine, Version, request_line, status_line};
use super::uri::host_value;
use fictionet_codec::parse::Span;

/// Size limits of a server (`Limits`), in octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The longest request-target read; a longer one is answered 414 (RFC
    /// 9112 3).
    pub max_target: usize,
    /// The largest header section, its closing empty line included, the
    /// request-line excluded (RFC 9110 5.4).
    pub max_header: usize,
    /// The longest method implemented (RFC 9112 3).
    pub max_method: usize,
    /// The largest trailer section (RFC 9110 5.4).
    pub max_trailer: usize,
    /// The longest field line (RFC 9110 5.4).
    pub max_field_line: usize,
    /// The longest status-line a client reads, its CRLF excluded. A
    /// recipient expects an element to "fit within a reasonable buffer
    /// size" (RFC 9110 2.3); a client generates no status-line, so the
    /// MUST of 2.3 asks nothing longer of it.
    pub max_status_line: usize,
}

/// What a decoder is set up with, fixed for the connection
/// (`DecoderConfig`). The recipient choices are the strict ones: CRLF line
/// ends only; a bare CR, NUL and other control characters refused; both
/// Content-Length and Transfer-Encoding refused; a repeated Content-Length
/// refused. A server ignores one empty line before a request-line and
/// refuses an obs-fold. A client replaces an obs-fold with SP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    pub limits: Limits,
    /// The largest content a server takes for one request
    /// (`Choices.maxContent`).
    pub max_content: u64,
}

/// How a message body is delimited (RFC 9112 6.3; `BodyKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyKind {
    /// No body.
    None,
    /// A 2xx response to CONNECT: the connection becomes a tunnel.
    Tunnel,
    /// A 101 response: the connection switches protocol.
    Switched,
    /// Chunked is the final coding.
    Chunked,
    /// The body runs until the server closes the connection.
    UntilClose,
    /// Content-Length gives the length.
    Length(u64),
}

/// What follows a message on the stream (`After`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum After {
    /// The next message.
    Next,
    /// Tunnel octets, after a 2xx response to CONNECT.
    Tunnel,
    /// The octets of another protocol, after a 101 response.
    Switched,
    /// Nothing that is read: the connection closes.
    Close,
}

/// A framing error (RFC 9112 6.3; `FramingError`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FramingError {
    /// A request's Transfer-Encoding does not end in chunked.
    TeNotChunkedFinal,
    /// Content-Length is invalid, and there is no Transfer-Encoding.
    InvalidContentLength,
    /// Both Transfer-Encoding and Content-Length.
    BothClTe,
    /// Content-Length is a list of one repeated value.
    RepeatedCl,
    /// The Transfer-Encoding value is no list of transfer codings.
    InvalidTransferEncoding,
}

/// An error in a request (`RequestError`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequestError {
    /// Whitespace between a field name and the colon (RFC 9112 5.1).
    WsBeforeColon,
    /// An obs-fold (RFC 9112 5.2).
    ObsFold,
    /// No Host in HTTP/1.1, several Host lines, or an invalid Host value
    /// (RFC 9112 3.2).
    Host,
    /// The request-target is longer than the limit (RFC 9112 3).
    TargetTooLong,
    /// The header section or one of its lines is over its limit (RFC 9110
    /// 5.4).
    HeaderTooLarge,
    /// The trailer section or one of its lines is over its limit (RFC 9110
    /// 5.4).
    TrailerTooLarge,
    /// The method is longer than the limit (RFC 9112 3).
    MethodTooLong,
    /// CONNECT with an empty or invalid port (RFC 9110 9.3.6).
    ConnectPort,
    /// An http or https target with an empty host (RFC 9110 4.2.1, 4.2.2).
    HttpEmptyHost,
    /// An http or https target with userinfo (RFC 9110 4.2.4).
    Userinfo,
    /// A framing error (RFC 9112 6.3).
    Framing(FramingError),
    /// A transfer coding other than chunked (RFC 9112 6.1).
    UnknownCoding,
    /// The chunked coding has parameters (RFC 9112 7.1).
    ChunkedParams,
    /// A compression coding has parameters (RFC 9112 7.2).
    CompressionParams,
    /// The chunked body is malformed (RFC 9112 7.1).
    BadChunked,
    /// The request-line is invalid (RFC 9112 3).
    BadRequestLine,
    /// The major version is not 1 (RFC 9110 15.6.6).
    VersionNotSupported,
    /// The content is larger than the reader takes (RFC 9110 15.5.14).
    ContentTooLarge,
    /// The head matches no HTTP-message (RFC 9112 2.2).
    Malformed,
}

/// What the lines of a field section came to.
#[derive(Clone, Copy, Debug)]
pub(super) struct Section {
    /// A line is no field line and none of the shapes below.
    pub(super) bad: bool,
    /// A line has whitespace between its name and the colon
    /// (`hasWsBeforeColon`).
    pub(super) ws_colon: bool,
    /// A line starts with whitespace.
    pub(super) continuation: bool,
    /// The first line starts with whitespace (`DropLeadingWs`).
    pub(super) leading: bool,
    /// A line that starts with whitespace follows one that does not
    /// (`hasObsFold`, before its bare-CR condition).
    pub(super) fold: bool,
    /// A line holds a bare CR.
    pub(super) bare_cr: bool,
    /// The first line of each known field, plus one; zero for none.
    pub(super) first: [u32; KNOWN],
    /// The last line of each known field, plus one.
    last: [u32; KNOWN],
    /// How many lines each known field has (`countOf`).
    pub(super) lines: [u32; KNOWN],
}

impl Section {
    /// A section with no lines.
    pub(super) const EMPTY: Section = Section {
        bad: false,
        ws_colon: false,
        continuation: false,
        leading: false,
        fold: false,
        bare_cr: false,
        first: [0; KNOWN],
        last: [0; KNOWN],
        lines: [0; KNOWN],
    };
}

/// The first `count` rows, each a line of `section`: every line through
/// `field_line`, and the lines of each known field chained in order
/// (`RecvFieldSection`, `valuesOf`).
pub(super) fn field_section(section: &[u8], rows: &mut [Row], count: usize) -> Section {
    let mut out = Section {
        bad: false,
        ws_colon: false,
        continuation: false,
        leading: false,
        fold: false,
        bare_cr: false,
        first: [0; KNOWN],
        last: [0; KNOWN],
        lines: [0; KNOWN],
    };
    let mut after_field = false;
    let mut i = 0usize;
    while i < count {
        let mut shape = Shape::Bad;
        let mut known = 0u8;
        if let Some(line) = rows.get_mut(i) {
            shape = field_line(section, line);
            out.bare_cr |= line.bare_cr;
            known = line.known;
        }
        let number = i.wrapping_add(1) as u32;
        match shape {
            Shape::Field => link(&mut out, rows, known as usize, number),
            Shape::WsBeforeColon => out.ws_colon = true,
            Shape::Continuation => {
                out.continuation = true;
                out.fold |= after_field;
                out.leading |= i == 0;
            }
            Shape::Bad => out.bad = true,
        }
        after_field = !matches!(shape, Shape::Continuation);
        i = number as usize;
    }
    out
}

/// The first `count` rows, each a field line whose name, value and known
/// field are already in its row (as the encoder writes them): the lines of
/// each known field chained in order, as `field_section` chains them.
pub(super) fn written_section(rows: &mut [Row], count: usize) -> Section {
    let mut out = Section::EMPTY;
    let mut i = 0usize;
    while i < count {
        let number = i.wrapping_add(1) as u32;
        let known = row(rows, i).known as usize;
        link(&mut out, rows, known, number);
        i = number as usize;
    }
    out
}

/// Row `number` (plus one) is the next line of known field `known`.
fn link(out: &mut Section, rows: &mut [Row], known: usize, number: u32) {
    if known == 0 {
        return;
    }
    let last = word(&out.last, known);
    if last == 0 {
        set_word(&mut out.first, known, number);
    } else {
        let before = (last as usize).wrapping_sub(1);
        let mut earlier = row(rows, before);
        earlier.next = number;
        set_row(rows, before, earlier);
    }
    set_word(&mut out.last, known, number);
    let lines = word(&out.lines, known).wrapping_add(1);
    set_word(&mut out.lines, known, lines);
}

pub(super) fn first_of(section: &Section, known: u8) -> usize {
    word(&section.first, known as usize) as usize
}

pub(super) fn lines_of(section: &Section, known: u8) -> usize {
    word(&section.lines, known as usize) as usize
}

/// The Host rules a server enforces (RFC 9112 3.2; `HostOk`): an HTTP/1.1
/// request has a Host line, no request has two, and the value is `uri-host
/// [ ":" port ]`.
pub(super) fn host_ok(bytes: &[u8], rows: &[Row], section: &Section, version: Version) -> bool {
    let lines = lines_of(section, HOST);
    if lines == 0 {
        return !version.at_least_11();
    }
    if lines != 1 {
        return false;
    }
    let line = row(rows, first_of(section, HOST).wrapping_sub(1));
    host_value(bytes, line.value_start as usize, line.value_end as usize)
}

/// Whether the connection persists after a message of `version` whose
/// Connection field has these options (RFC 9112 9.3; `persists` with
/// `honorKeepAlive`).
pub(super) fn persists(options: &Connection, version: Version) -> bool {
    if options.close {
        return false;
    }
    if version.at_least_11() {
        return true;
    }
    version.is_10() & options.keep_alive
}

/// The body length of a message with these fields, by Transfer-Encoding
/// and Content-Length (RFC 9112 6.3 items 3 to 8; `Framing` after its items
/// 1 and 2). `most` is the largest length kept; a larger one is `Err(None)`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Framed {
    pub(super) kind: Result<BodyKind, FramingError>,
    /// The content is longer than `most`.
    pub(super) exceeds: bool,
    /// Transfer codings before the final chunked.
    pub(super) codings: usize,
    /// One of those is not chunked, so it is not understood
    /// (`RequestError.unknownCoding`).
    pub(super) unknown: bool,
    /// A coding named chunked has parameters (`chunkedHasParams`).
    pub(super) chunked_params: bool,
    /// Codings named chunked.
    pub(super) chunked: usize,
    /// A compression coding has parameters (`compressionHasParams`).
    pub(super) compression_params: bool,
}

pub(super) fn framing(
    bytes: &[u8],
    rows: &[Row],
    section: &Section,
    request: bool,
    sender: bool,
    most: u64,
) -> Framed {
    let mut out = Framed {
        kind: Ok(BodyKind::None),
        exceeds: false,
        codings: 0,
        unknown: false,
        chunked_params: false,
        chunked: 0,
        compression_params: false,
    };
    let lengths = first_of(section, CONTENT_LENGTH);
    let codings = first_of(section, TRANSFER_ENCODING);
    if codings != 0 {
        if lengths != 0 {
            out.kind = Err(FramingError::BothClTe);
            return out;
        }
        let found = transfer_encoding(bytes, rows, codings, sender);
        if !found.valid {
            out.kind = Err(FramingError::InvalidTransferEncoding);
            return out;
        }
        out.chunked_params = found.chunked_params;
        out.chunked = found.chunked;
        out.compression_params = found.compression_params;
        if found.chunked_final {
            out.kind = Ok(BodyKind::Chunked);
            out.codings = found.count.wrapping_sub(1);
            out.unknown = found.chunked != found.count;
            return out;
        }
        out.codings = found.count;
        out.unknown = found.chunked != found.count;
        if request {
            out.kind = Err(FramingError::TeNotChunkedFinal);
        } else {
            out.kind = Ok(BodyKind::UntilClose);
        }
        return out;
    }
    match content_length(bytes, rows, lengths, most) {
        ContentLength::Invalid => out.kind = Err(FramingError::InvalidContentLength),
        ContentLength::Repeated => out.kind = Err(FramingError::RepeatedCl),
        ContentLength::Value(n) => out.kind = Ok(BodyKind::Length(n)),
        ContentLength::Exceeds => {
            out.kind = Ok(BodyKind::Length(most));
            out.exceeds = true;
        }
        ContentLength::Absent => {
            if !request {
                out.kind = Ok(BodyKind::UntilClose);
            }
        }
    }
    out
}

/// A request head as delivered (`Event.requestHead`). Spans are positions
/// in the octets `Decoder::octets` gives.
#[derive(Clone, Copy, Debug)]
pub struct RequestHead {
    /// The method; empty when the request-line did not read as three words
    /// (`MethodRead`).
    pub method: Span,
    /// The request-target as received.
    pub target: Span,
    pub form: Form,
    pub version: Version,
    /// The host information the server uses (`hostInfoOf`): for an
    /// absolute-form target its authority without userinfo, otherwise the
    /// Host field value.
    pub host_info: Option<Span>,
    pub kind: BodyKind,
    /// Chunked codings still on the content after the final one is removed
    /// (`codingsOf`); zero unless the peer applied chunked more than once.
    pub codings: usize,
    /// The server closes the connection after its response: exactly the
    /// spec's `closeRequired`. That is: both Content-Length and
    /// Transfer-Encoding (RFC 9112 6.1), or HTTP/1.0 with Transfer-Encoding
    /// (RFC 9112 6.1), or the connection does not persist (`persists` is
    /// false: the option "close", or a version below 1.1 without the
    /// option "keep-alive"; RFC 9112 9.3).
    pub close: bool,
    /// The Connection field has the option "close" (`hasConnectionOption`).
    pub connection_close: bool,
    /// The Connection field has the option "upgrade".
    pub connection_upgrade: bool,
    /// The Upgrade field names a protocol (`upgradeList` with a member).
    pub upgrade: bool,
    /// The head has a Transfer-Encoding field line (`countOf` above zero).
    pub transfer_encoding: bool,
    /// The Expect field has the member "100-continue" (`hasExpect100`).
    pub expect_continue: bool,
    /// The Expect field has another member (`hasOtherExpectation`).
    pub expect_other: bool,
}

impl RequestHead {
    pub(super) const EMPTY: Self = Self {
        method: Span::EMPTY,
        target: Span::EMPTY,
        form: Form::Origin,
        version: Version::HTTP_11,
        host_info: None,
        kind: BodyKind::None,
        codings: 0,
        close: true,
        connection_close: false,
        connection_upgrade: false,
        upgrade: false,
        transfer_encoding: false,
        expect_continue: false,
        expect_other: false,
    };
}

/// How much of the head the parser was given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Extent {
    /// All of it, within the limits.
    Whole,
    /// All of it, and its field section is over the header limit
    /// (`headerTooLargeAt` on a complete head).
    WholeOver,
    /// Its start, up to the octet that passed the header limits
    /// (`headerTooLargeAt`).
    Over,
    /// Its start, up to the end of the stream.
    Cut,
    /// Its start, up to an LF with no CR before it: no extension of it
    /// splits into lines.
    Unsplittable,
    /// The same, and the LF passed a header limit.
    UnsplittableOver,
}

/// The one outcome of a request head (`Event.requestHead`,
/// `Event.rejectedHead`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Verdict {
    /// The head is delivered.
    Head,
    /// The head is refused for this error.
    Rejected(RequestError),
    /// The stream ended in a head that no error applies to yet.
    Unfinished,
}

fn span(from: usize, to: usize) -> Span {
    Span {
        start: from,
        end: to,
    }
}

/// The value of the Host line, row `first` plus one; nothing when `first`
/// is zero (`hostInfoOf`).
fn host_field(rows: &[Row], first: usize) -> Option<Span> {
    if first == 0 {
        return None;
    }
    let line = row(rows, first.wrapping_sub(1));
    Some(span(line.value_start as usize, line.value_end as usize))
}

/// The request-line, moved from positions in its line to positions in the
/// head.
fn request_words(read: &mut RequestHead, line: &RequestLine, base: usize) {
    if line.words {
        read.method = span(base, base.wrapping_add(line.method_end));
        read.target = span(
            base.wrapping_add(line.target_start),
            base.wrapping_add(line.target_end),
        );
    }
    read.form = line.target.form;
    read.version = line.version;
}

/// The errors with an exactly required status (`ErrorExactStatus`) that the
/// lines read so far already settle: an overlong target (414), whitespace
/// before a colon and a rejected obs-fold (400). The obs-fold needs the
/// whole head: an unfinished one can still get a bare CR, which takes the
/// head out of `hasObsFold`.
fn settled(
    line: &RequestLine,
    section: &Section,
    limits: &Limits,
    started: bool,
    whole: bool,
) -> Option<RequestError> {
    if line.words & (line.target_end.wrapping_sub(line.target_start) > limits.max_target) {
        return Some(RequestError::TargetTooLong);
    }
    if section.ws_colon & started {
        return Some(RequestError::WsBeforeColon);
    }
    if whole & started & section.fold & !section.bare_cr {
        return Some(RequestError::ObsFold);
    }
    None
}

/// The errors with an exactly required status (`ErrorExactStatus`) of a
/// head that decodes: the Host rules (RFC 9112 3.2), then the framing errors
/// of RFC 9112 6.3 items 4 and 5.
fn exact_error(framed: &Framed, host: bool) -> Option<RequestError> {
    if !host {
        return Some(RequestError::Host);
    }
    match framed.kind {
        Err(FramingError::BothClTe) => None,
        Err(error) => Some(RequestError::Framing(error)),
        Ok(_) => None,
    }
}

/// The other errors of a head that decodes, in the order reported: the
/// mandatory ones (`ErrorOptional` false), then the optional ones this
/// reader answers. An Expect member it does not know and a chunked body
/// without Content-Length are not refused.
fn other_error(
    read: &RequestHead,
    line: &RequestLine,
    framed: &Framed,
    limits: &Limits,
) -> Option<RequestError> {
    if let Err(error) = framed.kind {
        return Some(RequestError::Framing(error));
    }
    let target = &line.target;
    if matches!(target.form, Form::Authority) & !target.port_ok {
        return Some(RequestError::ConnectPort);
    }
    let named = target.has_authority & (target.host_end != target.host_start);
    if target.http & !named {
        return Some(RequestError::HttpEmptyHost);
    }
    if read.version.major != 1 {
        return Some(RequestError::VersionNotSupported);
    }
    if line.method_end > limits.max_method {
        return Some(RequestError::MethodTooLong);
    }
    if target.http & target.userinfo {
        return Some(RequestError::Userinfo);
    }
    if framed.chunked_params {
        return Some(RequestError::ChunkedParams);
    }
    if framed.compression_params {
        return Some(RequestError::CompressionParams);
    }
    if framed.unknown {
        return Some(RequestError::UnknownCoding);
    }
    if framed.exceeds {
        return Some(RequestError::ContentTooLarge);
    }
    None
}

/// What the fields of a request head that decodes say beyond its framing:
/// whether the server closes after its response (`closeRequired`), the
/// expectations (`hasExpect100`), and the host information (`hostInfoOf`).
fn request_facts(
    bytes: &[u8],
    rows: &[Row],
    section: &Section,
    line: &RequestLine,
    base: usize,
    read: &mut RequestHead,
) {
    let coded = lines_of(section, TRANSFER_ENCODING) != 0;
    let both = (lines_of(section, CONTENT_LENGTH) != 0) & coded;
    let old = line.version.is_10() & coded;
    let options = connection(bytes, rows, first_of(section, CONNECTION), false);
    read.close = both | old | !persists(&options, line.version);
    read.connection_close = options.close;
    read.connection_upgrade = options.upgrade;
    read.upgrade = upgrade(bytes, rows, first_of(section, UPGRADE));
    read.transfer_encoding = coded;
    let expected = expect(bytes, rows, first_of(section, EXPECT), false);
    read.expect_continue = expected.continue_100;
    read.expect_other = expected.other;
    let target = &line.target;
    read.host_info = match target.form {
        Form::Absolute => Some(span(
            base.wrapping_add(target.host_start),
            base.wrapping_add(target.info_end),
        )),
        _ => host_field(rows, first_of(section, HOST)),
    };
}

/// A request head: `bytes` holds it from its first octet, and `lines` and
/// `rows` are what the scanner found in it: the start-line (if it was read
/// to its end) and the field lines. Writes what it read to `read` and
/// gives the one outcome, the first that applies (`RequestErrorAt`, in an
/// order that keeps the precedence of `ServerAllowedUnder`: an error with
/// an exact status before one with a required status class, before another
/// mandatory one, before an optional one):
///
/// 1. `targetTooLong`, `wsBeforeColon`, `obsFold`;
/// 2. for a head that is not whole: `headerTooLarge` when a limit is
///    passed, nothing when the stream ended;
/// 3. for a head that decodes: `host`, then the framing errors of RFC 9112
///    6.3 items 4 and 5;
/// 4. `headerTooLarge`, for a whole head over its limit;
/// 5. for a head that does not decode: `badRequestLine` when the
///    request-line is not valid, else `malformed`;
/// 6. the errors of `other_error`.
pub(super) fn request_head(
    bytes: &[u8],
    lines: &Scanner,
    rows: &mut [Row],
    config: &Config,
    extent: Extent,
    read: &mut RequestHead,
) -> Verdict {
    *read = RequestHead::EMPTY;
    let start = &lines.start;
    let started = lines.started();
    let count = lines.count;
    let limits = &config.limits;
    let base = start.start as usize;
    let first = part(bytes, base, start.end as usize);
    let line = request_line(first, !start.bare_cr);
    let named = started & (start.end != start.start);
    if started {
        request_words(read, &line, base);
    }
    if matches!(extent, Extent::Unsplittable) {
        return Verdict::Rejected(RequestError::Malformed);
    }
    if matches!(extent, Extent::UnsplittableOver) {
        // The size limit has a required status; whitespace before a colon
        // is judged on a head that can still end (`wsBeforeColonB`).
        return Verdict::Rejected(RequestError::HeaderTooLarge);
    }
    let section = field_section(bytes, rows, count);
    let whole = matches!(extent, Extent::Whole | Extent::WholeOver);
    let over = matches!(extent, Extent::WholeOver);
    if let Some(error) = settled(&line, &section, limits, named, whole) {
        return Verdict::Rejected(error);
    }
    if matches!(extent, Extent::Over) {
        return Verdict::Rejected(RequestError::HeaderTooLarge);
    }
    if !whole {
        return Verdict::Unfinished;
    }
    let lines_ok = !(section.bad | section.ws_colon | section.continuation);
    if !(line.valid & lines_ok) {
        if over {
            return Verdict::Rejected(RequestError::HeaderTooLarge);
        }
        if !line.valid {
            return Verdict::Rejected(RequestError::BadRequestLine);
        }
        return Verdict::Rejected(RequestError::Malformed);
    }
    let framed = framing(bytes, rows, &section, true, false, config.max_content);
    let host = host_ok(bytes, rows, &section, line.version);
    if let Ok(kind) = framed.kind {
        read.kind = kind;
    }
    read.codings = framed.codings;
    request_facts(bytes, rows, &section, &line, base, read);
    if let Some(error) = exact_error(&framed, host) {
        return Verdict::Rejected(error);
    }
    if over {
        return Verdict::Rejected(RequestError::HeaderTooLarge);
    }
    match other_error(read, &line, &framed, limits) {
        Some(error) => Verdict::Rejected(error),
        None => Verdict::Head,
    }
}

/// The method of the request a response answers, as far as framing needs
/// it (RFC 9112 6.3 items 1 and 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Asked {
    /// HEAD: the response has no body.
    Head,
    /// CONNECT: a 2xx response opens a tunnel.
    Connect,
    /// Any other method.
    Other,
}

/// Whether `method` is HEAD, CONNECT or neither; methods are
/// case-sensitive (RFC 9110 9.1).
pub fn asked(method: &[u8]) -> Asked {
    if exact(method, b"HEAD") {
        return Asked::Head;
    }
    if exact(method, b"CONNECT") {
        return Asked::Connect;
    }
    Asked::Other
}

/// A response head as delivered (`Event.responseHead`).
#[derive(Clone, Copy, Debug)]
pub struct ResponseHead {
    pub version: Version,
    /// `status-code = 3DIGIT`.
    pub status: u16,
    pub reason: Span,
    pub kind: BodyKind,
    /// Transfer codings still on the content (`respCodingsOf`).
    pub codings: usize,
    /// What follows the response once its body is over: the `After` of the
    /// spec's `RecvResponse` (the reference's `afterMessage`). `Close` when
    /// it is an HTTP/1.0 response with Transfer-Encoding (RFC 9112 6.1),
    /// whatever its kind; else `Tunnel` or `Switched` for those kinds; else
    /// `Close` when the body runs to the close or the connection does not
    /// persist (`persists` is false; RFC 9112 9.3); else `Next`.
    pub after: After,
    /// The Connection field has the option "close" (`hasConnectionOption`).
    pub connection_close: bool,
    /// The Connection field has the option "upgrade".
    pub connection_upgrade: bool,
    /// The Upgrade field names a protocol (`upgradeList` with a member).
    pub upgrade: bool,
    /// The head has a Transfer-Encoding field line (`countOf` above zero).
    pub transfer_encoding: bool,
}

impl ResponseHead {
    pub(super) const EMPTY: Self = Self {
        version: Version::HTTP_11,
        status: 0,
        reason: Span::EMPTY,
        kind: BodyKind::None,
        codings: 0,
        after: After::Close,
        connection_close: false,
        connection_upgrade: false,
        upgrade: false,
        transfer_encoding: false,
    };
}

/// What follows a response of `kind` (`RecvResponse`). `faulty` says it is
/// an HTTP/1.0 response with Transfer-Encoding; `keeps` that the
/// connection persists.
fn follows(kind: BodyKind, faulty: bool, keeps: bool) -> After {
    if faulty {
        return After::Close;
    }
    match kind {
        BodyKind::Tunnel => After::Tunnel,
        BodyKind::Switched => After::Switched,
        BodyKind::UntilClose => After::Close,
        _ => {
            if keeps {
                return After::Next;
            }
            After::Close
        }
    }
}

/// The body length of a response with status `status` to a request with
/// method `asked` (RFC 9112 6.3 items 1 and 2, which come before every
/// length and coding field; `Framing`).
pub(super) fn bodiless(asked: Asked, status: u16) -> Option<BodyKind> {
    let informational = (status >= 100) & (status <= 199);
    let successful = (status >= 200) & (status <= 299);
    let tunnel = matches!(asked, Asked::Connect) & successful;
    if matches!(asked, Asked::Head) | informational | (status == 204) | (status == 304) {
        if status == 101 {
            return Some(BodyKind::Switched);
        }
        if tunnel {
            return Some(BodyKind::Tunnel);
        }
        return Some(BodyKind::None);
    }
    if tunnel {
        return Some(BodyKind::Tunnel);
    }
    None
}

/// A response head, as `request_head` takes a request's. An obs-fold must
/// already be replaced (`unfold`). Gives the framing error, or `None` in
/// it when the head does not decode (`respHeadDecodes`).
pub(super) fn response_head(
    bytes: &[u8],
    lines: &Scanner,
    rows: &mut [Row],
    count: usize,
    asked: Asked,
    read: &mut ResponseHead,
) -> Result<(), Option<FramingError>> {
    *read = ResponseHead::EMPTY;
    let start = &lines.start;
    let base = start.start as usize;
    let first = part(bytes, base, start.end as usize);
    let line = match status_line(first, start.clean) {
        Some(line) => line,
        None => return Err(None),
    };
    let section = field_section(bytes, rows, count);
    if section.bad | section.ws_colon | section.continuation {
        return Err(None);
    }
    read.version = line.version;
    read.status = line.code;
    read.reason = span(base.wrapping_add(line.reason), start.end as usize);
    let coded = lines_of(&section, TRANSFER_ENCODING) != 0;
    let faulty = line.version.is_10() & coded;
    let options = connection(bytes, rows, first_of(&section, CONNECTION), false);
    let keeps = persists(&options, line.version);
    read.connection_close = options.close;
    read.connection_upgrade = options.upgrade;
    read.upgrade = upgrade(bytes, rows, first_of(&section, UPGRADE));
    read.transfer_encoding = coded;
    if let Some(kind) = bodiless(asked, line.code) {
        read.kind = kind;
        read.after = follows(kind, faulty, keeps);
        return Ok(());
    }
    let framed = framing(bytes, rows, &section, false, false, u64::MAX);
    if framed.exceeds {
        return Err(None);
    }
    match framed.kind {
        Ok(kind) => {
            read.kind = kind;
            read.codings = framed.codings;
            read.after = follows(kind, faulty, keeps);
            Ok(())
        }
        Err(error) => Err(Some(error)),
    }
}

/// Replaces each obs-fold of a response head or trailer section with one
/// SP (RFC 9112 5.2; a user agent must; `Unfold`, `joinFold` with one SP):
/// a line that starts with whitespace is joined to the line before it, as
/// that line without its closing whitespace, SP, and this line without its
/// leading whitespace. The closing whitespace trimmed is only what the line
/// itself brought: the SP an earlier join wrote stays, so each fold gives
/// its own SP. The lines are moved down in `bytes` to close the gaps, and
/// `rows` name them where they now are. A whitespace-led first line stays,
/// and the head is then refused (`DropLeadingWs`). Gives the new count of
/// rows.
pub(super) fn unfold(bytes: &mut [u8], rows: &mut [Row], count: usize) -> usize {
    let mut kept = 0usize;
    // Where the next line goes: after the last one and its CRLF.
    let mut next = row(rows, 0).start as usize;
    // Where the last kept row may be trimmed back to: its start, or the end
    // of the SP the last join into it wrote.
    let mut floor = next;
    let mut i = 0usize;
    while i < count {
        let line = row(rows, i);
        let start = line.start as usize;
        let end = line.end as usize;
        let first = at(bytes, start);
        let folds = ((first == b' ' as u16) | (first == b'\t' as u16)) & (kept != 0);
        if folds {
            let last = kept.wrapping_sub(1);
            let mut joined = row(rows, last);
            let join = trimmed(bytes, floor, joined.end as usize);
            let from = start.wrapping_add(spaces(part(bytes, 0, end), start));
            put(bytes, join, b' ');
            let to = join.wrapping_add(1);
            floor = to;
            move_down(bytes, from, end, to);
            joined.end = to.wrapping_add(end.wrapping_sub(from)) as u32;
            joined.clean &= line.clean;
            joined.bare_cr |= line.bare_cr;
            set_row(rows, last, joined);
            next = (joined.end as usize).wrapping_add(2);
        } else {
            let mut moved = line;
            move_down(bytes, start, end, next);
            moved.start = next as u32;
            moved.end = next.wrapping_add(end.wrapping_sub(start)) as u32;
            set_row(rows, kept, moved);
            floor = next;
            kept = kept.wrapping_add(1);
            next = (moved.end as usize).wrapping_add(2);
        }
        i = i.wrapping_add(1);
    }
    kept
}

/// Moves `bytes[from..end]` down to start at `to`, which is not after
/// `from`.
fn move_down(bytes: &mut [u8], from: usize, end: usize, to: usize) {
    if to == from {
        return;
    }
    let mut i = from;
    let mut j = to;
    while i < end {
        let byte = at(bytes, i) as u8;
        put(bytes, j, byte);
        i = i.wrapping_add(1);
        j = j.wrapping_add(1);
    }
}
