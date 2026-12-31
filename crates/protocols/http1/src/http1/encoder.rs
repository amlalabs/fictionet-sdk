//! The encoder of one side of a connection (`Http1Spec.Interface.Encoder`).
//!
//! A head is written into the caller's room a line at a time and then
//! checked as a whole, by the functions the decoder reads a head with, so
//! nothing is written that the decoder would not read back as the same
//! message. A head that is refused leaves nothing to send. Content is not
//! copied: the encoder writes only the octets that go before and after it.

use super::class::{FieldByte, all, at, exact, is_ws, part, same, tail};
use super::field::{
    CONNECTION, CONTENT_LENGTH, EXPECT, HOST, TRANSFER_ENCODING, connection, expect, known_name,
};
use super::head::{
    Asked, BodyKind, Limits, Section, bodiless, first_of, framing, host_ok, lines_of,
    written_section,
};
use super::lines::{Row, Rows};
use super::send::{
    self, ClientSendCtx, Headers, Kept, Knowledge, Names, SendContext, ServerSendCtx, header_only,
};
use super::start::{RequestLine, Version, request_line, status_line};
use fictionet_codec::ascii::Token;

/// Why the encoder wrote nothing.
#[derive(Clone, Copy, Debug)]
pub enum Refused {
    /// The room is too small, the table of field lines is full, or a
    /// field line would end past the 4 GiB a row's positions record.
    Room,
    /// What was asked for is not a message the encoder may send, or not
    /// what the message so far allows next.
    Invalid,
}

/// Where the encoder is in a message.
#[derive(Clone, Copy, Debug)]
enum Sending {
    /// Between messages.
    Idle,
    /// In a head, after its start-line.
    Head,
    /// In a body of a known length: content octets left.
    Length(u64),
    /// In a chunked body, between chunks.
    Chunked,
    /// In a chunk, before the CRLF that ends it.
    Chunk,
    /// In the trailer section, after the last chunk.
    Trailers,
    /// In a body that runs to the close.
    UntilClose,
}

struct HeadFacts {
    valid: bool,
    allow_content: bool,
    need_content: bool,
    trace: bool,
    has_clock: bool,
}

/// The encoder of one side of a connection. `LINES` is the most field
/// lines a head or a trailer section can have.
pub struct Encoder<K: Knowledge, const LINES: usize> {
    knowledge: K,
    /// The limits this side's own decoder reads within. A trailer section
    /// and each of its lines are generated within them (RFC 9110 2.3).
    limits: Limits,
    state: Sending,
    /// The head being written is a request's.
    request: bool,
    /// The request's method is CONNECT.
    connect: bool,
    version: Version,
    status: u16,
    /// Octets of the head or trailer section written so far.
    filled: usize,
    /// Field lines written so far.
    count: usize,
    rows: Rows<LINES>,
    start_end: usize,
    /// The request-line of the request head being written, as `request_line`
    /// read it.
    line: Option<RequestLine>,
    /// The head of a chunked message, kept for its trailer section.
    accepted: Kept,
    /// The names of the last head checked, which for a chunked message is
    /// the one kept.
    head_names: Names,
    /// The names of the trailer section being checked.
    trailer_names: Names,
    allow_content: bool,
    need_content: bool,
    saw_content: bool,
    trace: bool,
    has_clock: bool,
}

impl<K: Knowledge + Clone, const LINES: usize> Clone for Encoder<K, LINES> {
    fn clone(&self) -> Self {
        Self {
            knowledge: self.knowledge.clone(),
            limits: self.limits,
            state: self.state,
            request: self.request,
            connect: self.connect,
            version: self.version,
            status: self.status,
            filled: self.filled,
            count: self.count,
            rows: self.rows.clone(),
            start_end: self.start_end,
            line: self.line,
            accepted: self.accepted.clone(),
            head_names: self.head_names.clone(),
            trailer_names: self.trailer_names.clone(),
            allow_content: self.allow_content,
            need_content: self.need_content,
            saw_content: self.saw_content,
            trace: self.trace,
            has_clock: self.has_clock,
        }
    }
}

/// Copies `bytes` into `out` at `to`; gives where they end, or nothing when
/// they do not fit.
fn write(out: &mut [u8], to: usize, bytes: &[u8]) -> Option<usize> {
    let end = match to.checked_add(bytes.len()) {
        Some(end) => end,
        None => return None,
    };
    match out.get_mut(to..end) {
        Some(space) => {
            space.copy_from_slice(bytes);
            Some(end)
        }
        None => None,
    }
}

/// `HTTP-version` as its eight octets (`Version.render`).
fn version_octets(version: Version) -> [u8; 8] {
    [
        b'H',
        b'T',
        b'T',
        b'P',
        b'/',
        b'0'.wrapping_add(version.major),
        b'.',
        b'0'.wrapping_add(version.minor),
    ]
}

/// Whether `version` is one this encoder sends: HTTP/1.1 or HTTP/1.0 (RFC
/// 9110 6.2).
fn sendable(version: Version) -> bool {
    (version.major == 1) & (version.minor <= 1)
}

/// The lower-case hex digit of `value`, which is below 16.
fn hex_digit(value: u8) -> u8 {
    if value < 10 {
        return b'0'.wrapping_add(value);
    }
    b'a'.wrapping_add(value.wrapping_sub(10))
}

/// `chunk-size CRLF` for `size` into `out`: `1*HEXDIG` with no leading zero
/// (RFC 9112 7.1; `ChunkSizeLine`). Gives its length.
fn chunk_size_line(out: &mut [u8], size: u64) -> Option<usize> {
    let mut digits = [b'0'; 18];
    let mut start = 16usize;
    let mut left = size;
    let mut going = true;
    while going {
        start = start.wrapping_sub(1);
        super::class::put(&mut digits, start, hex_digit((left & 15) as u8));
        left >>= 4;
        going = (left != 0) & (start != 0);
    }
    super::class::put(&mut digits, 16, b'\r');
    super::class::put(&mut digits, 17, b'\n');
    write(out, 0, tail(&digits, start))
}

/// Whether two body kinds are the same.
fn same_kind(a: BodyKind, b: BodyKind) -> bool {
    match (a, b) {
        (BodyKind::None, BodyKind::None) => true,
        (BodyKind::Tunnel, BodyKind::Tunnel) => true,
        (BodyKind::Switched, BodyKind::Switched) => true,
        (BodyKind::Chunked, BodyKind::Chunked) => true,
        (BodyKind::UntilClose, BodyKind::UntilClose) => true,
        (BodyKind::Length(n), BodyKind::Length(m)) => n == m,
        _ => false,
    }
}

/// Fields that have no definition as trailers (RFC 9110 6.5.1;
/// `headerOnlyField`).
/// Whether the body length the fields of a head give is `kind`, as a
/// sender frames it (RFC 9112 6.1 to 6.3; `SendBody`, `KnownFieldsGrammar`
/// for Content-Length and Transfer-Encoding): the lists are a sender's,
/// and chunked is applied once, last.
fn framed_as(bytes: &[u8], rows: &[Row], section: &Section, request: bool, kind: BodyKind) -> bool {
    let framed = framing(bytes, rows, section, request, true, u64::MAX);
    if framed.exceeds {
        return false;
    }
    let found = match framed.kind {
        Ok(found) => found,
        Err(_) => return false,
    };
    if framed.chunked > 1 {
        return false;
    }
    same_kind(found, kind)
}

impl<K: Knowledge, const LINES: usize> Encoder<K, LINES> {
    /// An encoder between messages that generates within `limits`, the
    /// limits its own side reads within (RFC 9110 2.3).
    pub fn new(knowledge: K, limits: Limits) -> Self {
        Self {
            knowledge,
            limits,
            state: Sending::Idle,
            request: true,
            connect: false,
            version: Version::HTTP_11,
            status: 0,
            filled: 0,
            count: 0,
            rows: Rows::new(),
            start_end: 0,
            line: None,
            accepted: Kept::empty(),
            head_names: Names::new(),
            trailer_names: Names::new(),
            allow_content: false,
            need_content: false,
            saw_content: false,
            trace: false,
            has_clock: false,
        }
    }

    /// A refused call leaves the encoder as it was.
    fn refuse(&mut self, why: Refused) -> Refused {
        why
    }

    /// Discard an unpublished head or trailer section. The caller must
    /// discard its staged output too. This cannot cancel transmitted content.
    pub fn cancel_pending(&mut self) {
        match self.state {
            Sending::Head => self.state = Sending::Idle,
            Sending::Trailers => self.state = Sending::Chunked,
            _ => return,
        }
        self.filled = 0;
        self.count = 0;
    }

    /// Starts a request head in `out` with its request-line: `method SP
    /// request-target SP HTTP-version CRLF` (RFC 9112 3; `RequestLine`).
    /// Refused unless the line is one the decoder reads as valid
    /// (`RequestLine.Valid`): a token method, and a target in the form the
    /// method takes, in the RFC 3986 grammar.
    pub fn request_line(
        &mut self,
        out: &mut [u8],
        method: &[u8],
        target: &[u8],
        version: Version,
    ) -> Result<(), Refused> {
        if !matches!(self.state, Sending::Idle) | !sendable(version) {
            return Err(self.refuse(Refused::Invalid));
        }
        let space = match write(out, 0, method) {
            Some(end) => write(out, end, b" "),
            None => None,
        };
        let target_end = match space {
            Some(end) => write(out, end, target),
            None => None,
        };
        let line_end = match target_end {
            Some(end) => match write(out, end, b" ") {
                Some(end) => write(out, end, &version_octets(version)),
                None => None,
            },
            None => None,
        };
        let end = match line_end {
            Some(end) => end,
            None => return Err(self.refuse(Refused::Room)),
        };
        let read = request_line(part(out, 0, end), true);
        let whole = read.valid
            & (read.method_end == method.len())
            & (read.target_end == end.wrapping_sub(9));
        if !whole {
            return Err(self.refuse(Refused::Invalid));
        }
        match write(out, end, b"\r\n") {
            Some(end) => {
                self.request = true;
                self.line = Some(read);
                self.connect = exact(method, b"CONNECT");
                self.version = version;
                self.state = Sending::Head;
                self.filled = end;
                self.count = 0;
                self.start_end = end.wrapping_sub(2);
                Ok(())
            }
            None => Err(self.refuse(Refused::Room)),
        }
    }

    /// Starts a response head in `out` with its status-line: `HTTP-version
    /// SP status-code SP [ reason-phrase ] CRLF` (RFC 9112 4;
    /// `StatusLine`). Refused unless the status is 100 to 599 (RFC 9110 15)
    /// and the reason holds only HTAB, SP, VCHAR and obs-text.
    pub fn status_line(
        &mut self,
        out: &mut [u8],
        version: Version,
        status: u16,
        reason: &[u8],
    ) -> Result<(), Refused> {
        let known = (status >= 100) & (status <= 599);
        if !matches!(self.state, Sending::Idle) | !sendable(version) | !known {
            return Err(self.refuse(Refused::Invalid));
        }
        let code = [
            b' ',
            b'0'.wrapping_add((status / 100) as u8),
            b'0'.wrapping_add((status / 10 % 10) as u8),
            b'0'.wrapping_add((status % 10) as u8),
            b' ',
        ];
        let reason_start = match write(out, 0, &version_octets(version)) {
            Some(end) => write(out, end, &code),
            None => None,
        };
        let line_end = match reason_start {
            Some(end) => write(out, end, reason),
            None => None,
        };
        let end = match line_end {
            Some(end) => end,
            None => return Err(self.refuse(Refused::Room)),
        };
        let line = part(out, 0, end);
        let clean = all::<FieldByte>(line);
        if status_line(line, clean).is_none() {
            return Err(self.refuse(Refused::Invalid));
        }
        match write(out, end, b"\r\n") {
            Some(end) => {
                self.request = false;
                self.connect = false;
                self.version = version;
                self.status = status;
                self.state = Sending::Head;
                self.filled = end;
                self.count = 0;
                self.start_end = end.wrapping_sub(2);
                Ok(())
            }
            None => Err(self.refuse(Refused::Room)),
        }
    }

    /// Adds a field line to the head, or to the trailer section after
    /// `last_chunk`: `field-name ":" SP field-value CRLF` (RFC 9112 5;
    /// `FieldLine`). `out` is the room the head was started in. Refused
    /// unless the name is a token and the value holds only HTAB, SP, VCHAR
    /// and obs-text and neither starts nor ends with whitespace (RFC 9110
    /// 5.5). The name "Close" is reserved (RFC 9112 9.6), and a trailer
    /// section takes no field that is only a header (RFC 9110 6.5.1), no
    /// line longer than this side's `max_field_line` and no line that would
    /// make the section longer than its `max_trailer` (RFC 9110 2.3); a
    /// head line no longer than `max_field_line`.
    pub fn field(&mut self, out: &mut [u8], name: &[u8], value: &[u8]) -> Result<(), Refused> {
        let trailer = matches!(self.state, Sending::Trailers);
        if !(trailer | matches!(self.state, Sending::Head)) {
            return Err(self.refuse(Refused::Invalid));
        }
        let token = (!name.is_empty()) & all::<Token>(name);
        let clean = all::<FieldByte>(value);
        let first = at(value, 0);
        let last = at(value, value.len().wrapping_sub(1));
        let edged = ((first < 256) & is_ws(first as u8)) | ((last < 256) & is_ws(last as u8));
        // Only a trailer section looks the name up among the header-only ones.
        let header = trailer && header_only(name);
        if !token | !clean | edged | same(name, b"close") | header {
            return Err(self.refuse(Refused::Invalid));
        }
        if self.count >= LINES {
            return Err(self.refuse(Refused::Room));
        }
        let start = self.filled;
        let value_start = match write(out, start, name) {
            Some(end) => write(out, end, b": "),
            None => None,
        };
        let value_end = match value_start {
            Some(end) => write(out, end, value),
            None => None,
        };
        let end = match value_end {
            Some(end) => end,
            None => return Err(self.refuse(Refused::Room)),
        };
        match write(out, end, b"\r\n") {
            Some(next) => {
                // A row records a line's positions in 32 bits.
                if (next as u64) > 0xFFFF_FFFF {
                    return Err(self.refuse(Refused::Room));
                }
                // RFC 9110 2.3: a line no longer than this side's own reader
                // takes, and a trailer section within its limit.
                let fits =
                    self.line_within(start, end) & (!trailer | self.within(start, end, next));
                if !fits {
                    return Err(self.refuse(Refused::Invalid));
                }
                // The row the decoder's `field_line` reads from this line:
                // the name, then ": ", then a value with no whitespace
                // around it.
                let mut line = Row::EMPTY;
                line.start = start as u32;
                line.end = end as u32;
                line.name_end = start.wrapping_add(name.len()) as u32;
                line.value_start = end.wrapping_sub(value.len()) as u32;
                line.value_end = end as u32;
                line.clean = true;
                line.known = known_name(name);
                self.rows.put(self.count, line);
                self.count = self.count.wrapping_add(1);
                self.filled = next;
                Ok(())
            }
            None => Err(self.refuse(Refused::Room)),
        }
    }

    /// Whether a line written from `start` to `end` is no longer than this
    /// side's own `max_field_line` (RFC 9110 2.3).
    fn line_within(&self, start: usize, end: usize) -> bool {
        end.wrapping_sub(start) <= self.limits.max_field_line
    }

    /// Whether a trailer line written from `start` to `end`, its CRLF
    /// ending at `next`, keeps the line and the trailer section so far
    /// within this side's own limits (RFC 9110 2.3; `ChunkedSend`). The
    /// trailer section starts after the last chunk, `"0" CRLF`, its three
    /// octets at the start of the room.
    fn within(&self, start: usize, end: usize, next: usize) -> bool {
        let line = end.wrapping_sub(start);
        let section = next.wrapping_sub(3);
        (line <= self.limits.max_field_line) & (section <= self.limits.max_trailer)
    }

    /// The checks of a head every message shares (`KnownFieldsGrammar` for
    /// Connection and Expect, as a sender writes lists).
    fn lists(&self, bytes: &[u8], rows: &[Row], section: &Section) -> bool {
        connection(bytes, rows, first_of(section, CONNECTION), true).valid
            & expect(bytes, rows, first_of(section, EXPECT), true).valid
    }

    /// Whether the request head in `bytes` is one a user agent sends with
    /// a body of `kind`: one valid Host line (RFC 9112 3.2), framing fields
    /// that give `kind` (RFC 9112 6), Transfer-Encoding only in HTTP/1.1
    /// (RFC 9112 6.1), and no content in CONNECT (RFC 9110 9.3.6).
    fn request_ok(&self, bytes: &[u8], rows: &[Row], section: &Section, kind: BodyKind) -> bool {
        if (lines_of(section, HOST) != 1) | !host_ok(bytes, rows, section, self.version) {
            return false;
        }
        let coded = lines_of(section, TRANSFER_ENCODING) != 0;
        if coded & !self.version.at_least_11() {
            return false;
        }
        if self.connect & (coded | !matches!(kind, BodyKind::None | BodyKind::Length(0))) {
            return false;
        }
        self.lists(bytes, rows, section) & framed_as(bytes, rows, section, true, kind)
    }

    /// Whether the response head in `bytes`, to a request whose method was
    /// `asked`, is one a server sends with a body of `kind` (RFC 9112 6.1
    /// to 6.3; RFC 9110 8.6): no Transfer-Encoding or Content-Length in a
    /// 1xx, a 204 or a 2xx to CONNECT; no body where the status or the
    /// method allows none; otherwise framing fields that give `kind`.
    fn response_ok(
        &self,
        bytes: &[u8],
        rows: &[Row],
        section: &Section,
        asked: Asked,
        kind: BodyKind,
    ) -> bool {
        if !self.lists(bytes, rows, section) {
            return false;
        }
        let coded = lines_of(section, TRANSFER_ENCODING) != 0;
        let sized = lines_of(section, CONTENT_LENGTH) != 0;
        let status = self.status;
        let bare =
            (status < 200) | (status == 204) | (matches!(asked, Asked::Connect) & (status < 300));
        if bare & (coded | sized) {
            return false;
        }
        if coded & (sized | !self.version.at_least_11()) {
            return false;
        }
        match bodiless(asked, status) {
            Some(found) => same_kind(found, kind),
            None => framed_as(bytes, rows, section, false, kind),
        }
    }

    /// Whether the head in `bytes` is one this side sends with a body of
    /// `kind`.
    /// Ends the head with its empty line, after checking it as a whole.
    /// `kind` says how the body will be framed, and for a response `asked`
    /// the method of the request it answers. Gives the length of the head
    /// in `out`: these octets are the head to send. A refused head leaves
    /// nothing to send. After a kind that frames no octets (`headOnly`) the
    /// message is complete.
    pub fn head(
        &mut self,
        out: &mut [u8],
        context: SendContext<'_>,
        kind: BodyKind,
    ) -> Result<usize, Refused> {
        if !matches!(self.state, Sending::Head) {
            return Err(self.refuse(Refused::Invalid));
        }
        if out.len().saturating_sub(self.filled) < b"\r\n".len() {
            return Err(self.refuse(Refused::Room));
        }
        // `field` wrote each row as the decoder reads its line, so the
        // section is only the rows of each known field chained in order.
        // A head refused here chains the same when it is checked again.
        let section = written_section(self.rows.all_mut(), self.count);
        let facts = {
            let head = Headers::new(
                part(out, 0, self.filled),
                self.rows.all(),
                self.count,
                section,
            );
            self.head_names.build(head);
            let facts = self.head_facts(head, &self.head_names, context, kind);
            if facts.valid & matches!(kind, BodyKind::Chunked) {
                // The trailers are checked against this head.
                self.accepted.keep(head);
            }
            facts
        };
        // RFC 9110 2.3: the header section, with the empty line that ends
        // it, no longer than this side's own reader takes.
        let section = self.filled.wrapping_sub(self.start_end);
        if !facts.valid | (section > self.limits.max_header) {
            return Err(self.refuse(Refused::Invalid));
        }
        let end = match write(out, self.filled, b"\r\n") {
            Some(end) => end,
            None => return Err(self.refuse(Refused::Room)),
        };
        self.allow_content = facts.allow_content;
        self.need_content = facts.need_content;
        self.saw_content = false;
        self.trace = facts.trace;
        self.has_clock = facts.has_clock;
        self.filled = 0;
        self.count = 0;
        self.state = match kind {
            BodyKind::None | BodyKind::Tunnel | BodyKind::Switched | BodyKind::Length(0) => {
                Sending::Idle
            }
            BodyKind::Length(length) => Sending::Length(length),
            BodyKind::Chunked => Sending::Chunked,
            BodyKind::UntilClose => Sending::UntilClose,
        };
        Ok(end)
    }

    fn head_facts(
        &self,
        headers: Headers<'_>,
        names: &Names,
        context: SendContext<'_>,
        kind: BodyKind,
    ) -> HeadFacts {
        match context {
            SendContext::Request(ctx) => self.request_facts(headers, names, ctx, kind),
            SendContext::Response(ctx) => self.response_facts(headers, names, ctx, kind),
        }
    }

    fn request_facts(
        &self,
        h: Headers<'_>,
        names: &Names,
        ctx: ClientSendCtx<'_>,
        kind: BodyKind,
    ) -> HeadFacts {
        let section = &h.section;
        let line = match self.line {
            Some(line) => line,
            None => request_line(part(h.bytes, 0, self.start_end), true),
        };
        let method = part(h.bytes, 0, line.method_end);
        let allow_content = send::request_allows_content(method, h);
        let need_content = expect(h.bytes, h.rows, first_of(section, EXPECT), false).continue_100;
        let trace = exact(method, b"TRACE");
        let valid = self.request
            & self.request_ok(h.bytes, h.rows, section, kind)
            & send::request_head(&self.knowledge, ctx, &line, h, names, kind);
        HeadFacts {
            valid,
            allow_content,
            need_content,
            trace,
            has_clock: false,
        }
    }

    fn response_facts(
        &self,
        h: Headers<'_>,
        names: &Names,
        ctx: ServerSendCtx<'_>,
        kind: BodyKind,
    ) -> HeadFacts {
        let valid = !self.request
            & self.response_ok(
                h.bytes,
                h.rows,
                &h.section,
                super::head::asked(ctx.method),
                kind,
            )
            & send::response_head(
                &self.knowledge,
                ctx,
                h,
                names,
                (self.version, self.status),
                kind,
            );
        HeadFacts {
            valid,
            allow_content: self.status != 205,
            need_content: false,
            trace: false,
            has_clock: ctx.has_clock,
        }
    }

    /// Before `length` octets of content, which is at least one: writes
    /// what goes before them and gives its length (a chunk-size line in a
    /// chunked body, nothing otherwise). The caller sends those octets,
    /// then the content, then what `content_end` writes. Refused when the
    /// body takes no more content, or less than this.
    pub fn content(&mut self, length: usize, out: &mut [u8]) -> Result<usize, Refused> {
        if (length == 0) | !self.allow_content {
            return Err(Refused::Invalid);
        }
        match self.state {
            Sending::Length(left) => {
                if (length as u64) > left {
                    return Err(Refused::Invalid);
                }
                self.state = Sending::Length(left.wrapping_sub(length as u64));
                self.saw_content = true;
                Ok(0)
            }
            Sending::Chunked => match chunk_size_line(out, length as u64) {
                Some(written) => {
                    self.state = Sending::Chunk;
                    self.saw_content = true;
                    Ok(written)
                }
                None => Err(Refused::Room),
            },
            Sending::UntilClose => {
                self.saw_content = true;
                Ok(0)
            }
            _ => Err(Refused::Invalid),
        }
    }

    /// After the content `content` announced: writes what goes after it
    /// and gives its length (the CRLF that ends a chunk, nothing
    /// otherwise).
    pub fn content_end(&mut self, out: &mut [u8]) -> Result<usize, Refused> {
        match self.state {
            Sending::Chunk => match write(out, 0, b"\r\n") {
                Some(written) => {
                    self.state = Sending::Chunked;
                    Ok(written)
                }
                None => Err(Refused::Room),
            },
            Sending::Length(_) | Sending::UntilClose | Sending::Idle => Ok(0),
            _ => Err(Refused::Invalid),
        }
    }

    /// Ends the chunks of a chunked body that has trailer fields: writes
    /// the last chunk, `"0" CRLF`, into `out` (RFC 9112 7.1). The trailer
    /// fields follow with `field`, in the same room, then `finish`.
    pub fn last_chunk(&mut self, out: &mut [u8]) -> Result<(), Refused> {
        if !matches!(self.state, Sending::Chunked) {
            return Err(Refused::Invalid);
        }
        if self.need_content & !self.saw_content {
            return Err(Refused::Invalid);
        }
        match write(out, 0, b"0\r\n") {
            Some(end) => {
                self.state = Sending::Trailers;
                self.filled = end;
                self.count = 0;
                Ok(())
            }
            None => Err(Refused::Room),
        }
    }

    /// Ends the body: writes what ends it into `out` and gives its length.
    /// A body of a known length must have had all its content and ends with
    /// nothing. A chunked body ends with the last chunk (unless
    /// `last_chunk` wrote it), the trailer fields and the empty line (RFC
    /// 9112 7.1; `ChunkedStrict`). A body that runs to the close has no end
    /// to write: closing the connection ends it (RFC 9112 6.3 item 8).
    pub fn finish(&mut self, out: &mut [u8]) -> Result<usize, Refused> {
        if self.need_content & !self.saw_content {
            return Err(Refused::Invalid);
        }
        if matches!(self.state, Sending::Trailers) {
            if out.len().saturating_sub(self.filled) < b"\r\n".len() {
                return Err(Refused::Room);
            }
            let section = written_section(self.rows.all_mut(), self.count);
            let trailers = Headers::new(
                part(out, 0, self.filled),
                self.rows.all(),
                self.count,
                section,
            );
            self.trailer_names.build(trailers);
            if !send::trailers_ok(
                &self.knowledge,
                self.accepted.view(),
                &self.head_names,
                trailers,
                &self.trailer_names,
                (self.request, self.trace, self.has_clock),
            ) {
                return Err(Refused::Invalid);
            }
        }
        match self.state {
            Sending::Length(0) => {
                self.state = Sending::Idle;
                Ok(0)
            }
            Sending::Chunked => match write(out, 0, b"0\r\n\r\n") {
                Some(end) => {
                    self.state = Sending::Idle;
                    Ok(end)
                }
                None => Err(Refused::Room),
            },
            Sending::Trailers => match write(out, self.filled, b"\r\n") {
                Some(end) => {
                    self.state = Sending::Idle;
                    self.filled = 0;
                    self.count = 0;
                    Ok(end)
                }
                None => Err(Refused::Room),
            },
            _ => Err(Refused::Invalid),
        }
    }
}
