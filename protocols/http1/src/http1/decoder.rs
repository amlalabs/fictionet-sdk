//! The decoder of one side of a connection (`Http1Spec.Interface.Decoder`).
//!
//! An engine gives it the octets of the stream a segment at a time. Each
//! `step` takes a prefix of the segment and reports at most one event. A
//! head that lies inside one segment is read where it is; one that
//! straddles segments is copied once into the decoder's buffer and read
//! there. Content is reported as a range of the segment and never copied.

use super::chunk_line::{ChunkLine, ChunkSize};
use super::class::{at, keep, part, tail};
use super::head::{
    After, Asked, BodyKind, Config, Extent, FramingError, Limits, RequestError, RequestHead,
    ResponseHead, Section, Verdict, field_section, request_head, response_head, unfold,
};
use super::lines::{Bounds, Found, Row, Scanner, row};
use super::start::{Overlong, overlong_request_line};
use fictionet_codec::parse::{Bytewise, Fed, Span};
use fictionet_core::Source;

/// What a step reports (`Event`). Heads and fields are read through the
/// decoder, not carried here.
#[derive(Clone, Copy, Debug)]
pub enum Event {
    /// A request head; `Decoder::request_head` has it.
    RequestHead,
    /// A request refused for this error; the stream is not read further.
    /// `Decoder::request_head` has the method when the request-line gave
    /// one.
    RejectedHead(RequestError),
    /// A response head; `Decoder::response_head` has it.
    ResponseHead,
    /// A response the client drops and closes on, with the framing error
    /// when that is why.
    RejectedResponse(Option<FramingError>),
    /// Content octets, never none: this range of the segment the step was
    /// given.
    Content(Span),
    /// The body ended; the decoder's fields are now its trailer fields.
    EndBody,
    /// The body cannot be read to its end.
    BrokenBody(RequestError),
}

/// What one `step` or `end` did.
#[derive(Clone, Copy, Debug)]
pub struct Step {
    /// Octets of the segment taken.
    pub consumed: usize,
    pub event: Option<Event>,
    /// Set once the message is over: what follows it. The decoder reads
    /// nothing more until `request` or `response` starts the next message.
    pub stop: Option<After>,
}

/// One field line: where its name and its value are in `Decoder::octets`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: Span,
    pub value: Span,
}

/// Where the decoder is in a message.
#[derive(Clone, Copy, Debug)]
enum State {
    /// In the head.
    Head,
    /// In a body of a known length: content octets left.
    Length(u64),
    /// In a chunk-size line.
    ChunkSize,
    /// In chunk data: octets left.
    ChunkData(u64),
    /// At the CRLF after chunk data; `true` after its CR.
    ChunkEnd(bool),
    /// In the trailer section.
    Trailers,
    /// In a body that runs to the close.
    UntilClose,
    /// The body is over and its end not yet reported.
    Finish,
    /// The message is over.
    Stopped(After),
}

/// The decoder of one side of a connection. `HEAD` is the size of the
/// buffer a head that straddles segments is copied to, and `LINES` the
/// number of field lines a head or a trailer section can have; `server` and
/// `client` say what they must be for the limits.
pub struct Decoder<const HEAD: usize, const LINES: usize> {
    config: Config,
    server: bool,
    asked: Asked,
    state: State,
    scanner: Scanner,
    /// The section being read is in `buffer`, not in the segment.
    buffered: bool,
    /// Octets of `buffer` in use.
    filled: usize,
    /// Where in the segment the section read in place starts.
    origin: usize,
    /// Field lines of the last head or trailer section read.
    fields: usize,
    /// Content octets a server still takes for this request.
    budget: u64,
    after: After,
    line: ChunkLine,
    request: RequestHead,
    response: ResponseHead,
    rows: [Row; LINES],
    buffer: [u8; HEAD],
}

/// The longest start-line read to its end: a method and a target at their
/// limits, two SP and an HTTP-version.
fn max_start(limits: &Limits) -> Option<usize> {
    match limits.max_method.checked_add(limits.max_target) {
        Some(sum) => sum.checked_add(10),
        None => None,
    }
}

/// Whether a buffer of `head` octets and a table of `lines` rows hold every
/// head and trailer section within `limits`.
fn fits(limits: &Limits, head: usize, lines: usize) -> bool {
    let start = match max_start(limits) {
        Some(start) => start,
        None => return false,
    };
    // An ignored empty line, the start-line and its CRLF, one octet past
    // it, then the field section and two octets past its limit.
    let whole = match start.checked_add(limits.max_header) {
        Some(sum) => sum.checked_add(9),
        None => None,
    };
    let trailer = limits.max_trailer.checked_add(2);
    let rows = lines.checked_mul(3);
    match (whole, trailer, rows) {
        (Some(whole), Some(trailer), Some(rows)) => {
            (whole <= head)
                & (trailer <= head)
                & (head <= u32::MAX as usize)
                & (limits.max_header < rows)
                & (limits.max_trailer < rows)
        }
        _ => false,
    }
}

impl<const HEAD: usize, const LINES: usize> Decoder<HEAD, LINES> {
    fn new(config: Config, server: bool) -> Option<Self> {
        if !fits(&config.limits, HEAD, LINES) {
            return None;
        }
        Some(Self {
            config,
            server,
            asked: Asked::Other,
            state: State::Stopped(After::Next),
            scanner: Scanner::new(true),
            buffered: false,
            filled: 0,
            origin: 0,
            fields: 0,
            budget: 0,
            after: After::Close,
            line: ChunkLine::new(0, false),
            request: RequestHead::EMPTY,
            response: ResponseHead::EMPTY,
            rows: [Row::EMPTY; LINES],
            buffer: [0; HEAD],
        })
    }

    /// A decoder of requests. `HEAD` must be at least `max_method +
    /// max_target + max_header + 19` and `max_trailer + 2`, and `LINES`
    /// more than a third of `max_header` and of `max_trailer`; otherwise
    /// there is no decoder. Call `request` before the first step.
    pub fn server(config: Config) -> Option<Self> {
        Self::new(config, true)
    }

    /// A decoder of responses, with the same conditions on `HEAD` and
    /// `LINES`. The limits bound a response's head and trailer section as
    /// they bound a request's. Call `response` before the first step.
    pub fn client(config: Config) -> Option<Self> {
        Self::new(config, false)
    }

    fn begin(&mut self) {
        self.state = State::Head;
        self.scanner = Scanner::new(true);
        self.buffered = false;
        self.filled = 0;
        self.origin = 0;
        self.fields = 0;
    }

    /// Starts reading a request at the next octet given.
    pub fn request(&mut self) {
        self.begin();
    }

    /// Starts reading, at the next octet given, the response to a request
    /// whose method was `asked` (RFC 9112 6.3 item 1, 9.2).
    pub fn response(&mut self, asked: Asked) {
        self.asked = asked;
        self.begin();
    }

    /// The request head, after `Event::RequestHead`. After
    /// `Event::RejectedHead` only its method is meaningful.
    pub fn request_head(&self) -> &RequestHead {
        &self.request
    }

    /// The response head, after `Event::ResponseHead`.
    pub fn response_head(&self) -> &ResponseHead {
        &self.response
    }

    /// How many field lines the last head read has; after `Event::EndBody`,
    /// how many the trailer section has.
    pub fn fields(&self) -> usize {
        self.fields
    }

    /// Field line `index` of those, in the order received.
    pub fn field(&self, index: usize) -> Option<Field> {
        if index >= self.fields {
            return None;
        }
        match self.rows.get(index) {
            Some(row) => Some(Field {
                name: Span {
                    start: row.start as usize,
                    end: row.name_end as usize,
                },
                value: Span {
                    start: row.value_start as usize,
                    end: row.value_end as usize,
                },
            }),
            None => None,
        }
    }

    /// The octets that the spans of the last head or trailer section name.
    /// `segment` is the segment given to the step that reported it. The
    /// octets stay the same until the next section is read.
    pub fn octets<'a>(&'a self, segment: &'a [u8]) -> &'a [u8] {
        if self.buffered {
            return part(&self.buffer, 0, self.filled);
        }
        tail(segment, self.origin)
    }

    fn bounds(&self, head: bool) -> Bounds {
        let limits = &self.config.limits;
        let start = match max_start(limits) {
            Some(start) => start,
            None => 0,
        };
        if head {
            return Bounds {
                empties: if self.server { 1 } else { 0 },
                max_start: start,
                max_section: limits.max_header,
                counts_end: true,
                max_line: limits.max_field_line,
            };
        }
        Bounds {
            empties: 0,
            max_start: 0,
            max_section: limits.max_trailer,
            counts_end: false,
            max_line: limits.max_field_line,
        }
    }

    fn stop(&mut self, out: &mut Step, event: Event, after: After) {
        out.event = Some(event);
        out.stop = Some(after);
        self.state = State::Stopped(after);
    }

    /// Reads on in the section at `rest`, the segment's octets not yet
    /// taken. In place while the section may still lie inside this
    /// segment; from the buffer once it does not. Gives what the scan found
    /// and how many octets of `rest` belong to the section so far.
    fn scan(&mut self, rest: &[u8], bounds: &Bounds) -> (Found, usize) {
        if !self.buffered {
            let found = self.scanner.scan(rest, &mut self.rows, bounds);
            if !matches!(found, Found::More) {
                return (found, self.scanner.taken());
            }
            // The segment is used up inside the section: keep it.
            self.buffered = true;
            self.filled = 0;
        }
        let before = self.filled;
        let room = HEAD.wrapping_sub(before);
        let count = if rest.len() < room { rest.len() } else { room };
        let end = before.wrapping_add(count);
        keep(&mut self.buffer, before, part(rest, 0, count));
        self.filled = end;
        let found = self
            .scanner
            .scan(part(&self.buffer, 0, end), &mut self.rows, bounds);
        let taken = self.scanner.taken().wrapping_sub(before);
        match found {
            Found::More => (found, count),
            Found::End(_) | Found::EndOver(_) => {
                self.filled = self.scanner.taken();
                (found, taken)
            }
            _ => (found, if taken < count { taken } else { count }),
        }
    }

    /// The head's lines are found, or cannot be: the one outcome of a
    /// request head.
    fn request_done(&mut self, rest: &[u8], found: Found, out: &mut Step) {
        let limits = self.config.limits;
        let extent = match found {
            Found::End(_) => Extent::Whole,
            Found::EndOver(_) => Extent::WholeOver,
            Found::TooLarge => Extent::Over,
            Found::BareLf => Extent::Unsplittable,
            _ => Extent::Cut,
        };
        let count = self.scanner.count;
        let verdict = if matches!(found, Found::StartTooLong) {
            self.request = RequestHead::EMPTY;
            let bytes = if self.buffered {
                part(&self.buffer, 0, self.filled)
            } else {
                rest
            };
            Verdict::Rejected(overlong(bytes, &self.scanner, &limits))
        } else {
            let bytes = if self.buffered {
                part(&self.buffer, 0, self.filled)
            } else {
                rest
            };
            request_head(
                bytes,
                &self.scanner,
                &mut self.rows,
                &self.config,
                extent,
                &mut self.request,
            )
        };
        self.fields = count;
        match verdict {
            Verdict::Head => {
                out.event = Some(Event::RequestHead);
                self.after = After::Next;
                self.budget = self.config.max_content;
                self.enter(self.request.kind, out);
            }
            Verdict::Rejected(error) => self.stop(out, Event::RejectedHead(error), After::Close),
            Verdict::Unfinished => {
                out.stop = Some(After::Close);
                self.state = State::Stopped(After::Close);
            }
        }
    }

    /// The head's lines are found, or cannot be: the one outcome of a
    /// response head.
    fn response_done(&mut self, rest: &[u8], found: Found, out: &mut Step) {
        let length = match found {
            Found::End(length) => length,
            _ => {
                self.stop(out, Event::RejectedResponse(None), After::Close);
                return;
            }
        };
        let mut count = self.scanner.count;
        if folded(
            if self.buffered {
                part(&self.buffer, 0, self.filled)
            } else {
                rest
            },
            &self.rows,
            count,
        ) {
            if !self.buffered {
                keep(&mut self.buffer, 0, part(rest, 0, length));
                self.buffered = true;
                self.filled = length;
            }
            count = unfold(&mut self.buffer, &mut self.rows, count);
        }
        let bytes = if self.buffered {
            part(&self.buffer, 0, self.filled)
        } else {
            rest
        };
        let read = response_head(
            bytes,
            &self.scanner,
            &mut self.rows,
            count,
            self.asked,
            &mut self.response,
        );
        self.fields = count;
        match read {
            Ok(()) => {
                out.event = Some(Event::ResponseHead);
                self.after = self.response.after;
                self.budget = u64::MAX;
                self.enter(self.response.kind, out);
            }
            Err(error) => self.stop(out, Event::RejectedResponse(error), After::Close),
        }
    }

    /// After a head of `kind`: the state its body starts in, or the stop
    /// when it frames no octets (`headOnly`).
    fn enter(&mut self, kind: BodyKind, out: &mut Step) {
        let after = self.after;
        match kind {
            BodyKind::None | BodyKind::Length(0) => {
                out.stop = Some(after);
                self.state = State::Stopped(after);
            }
            BodyKind::Tunnel | BodyKind::Switched => {
                out.stop = Some(after);
                self.state = State::Stopped(after);
            }
            BodyKind::Length(length) => self.state = State::Length(length),
            BodyKind::Chunked => self.chunk_line(),
            BodyKind::UntilClose => self.state = State::UntilClose,
        }
    }

    /// The end of a body with no trailer section.
    fn finish(&mut self, out: &mut Step) {
        self.fields = 0;
        let after = self.after;
        self.stop(out, Event::EndBody, after);
    }

    fn chunk_line(&mut self) {
        self.line = ChunkLine::new(self.budget, false);
        self.state = State::ChunkSize;
    }

    /// In the head: finds its lines, then reads it.
    fn head(&mut self, segment: &[u8], out: &mut Step) -> bool {
        let rest = tail(segment, out.consumed);
        if rest.is_empty() {
            return false;
        }
        let bounds = self.bounds(true);
        let was = self.buffered;
        let (found, taken) = self.scan(rest, &bounds);
        if !was {
            self.origin = out.consumed;
        }
        out.consumed = out.consumed.wrapping_add(taken);
        if matches!(found, Found::More) {
            return false;
        }
        if self.server {
            self.request_done(rest, found, out);
        } else {
            self.response_done(rest, found, out);
        }
        false
    }

    /// In the trailer section: finds its lines, then reads them
    /// (`trailer-section = *( field-line CRLF )`, RFC 9112 7.1.2;
    /// `RecvChunked`).
    fn trailers(&mut self, segment: &[u8], out: &mut Step) -> bool {
        let rest = tail(segment, out.consumed);
        if rest.is_empty() {
            return false;
        }
        let bounds = self.bounds(false);
        let was = self.buffered;
        let (found, taken) = self.scan(rest, &bounds);
        if !was {
            self.origin = out.consumed;
        }
        out.consumed = out.consumed.wrapping_add(taken);
        let length = match found {
            Found::More => return false,
            Found::End(length) => length,
            Found::TooLarge | Found::EndOver(_) => {
                let error = if self.server {
                    RequestError::TrailerTooLarge
                } else {
                    RequestError::BadChunked
                };
                self.stop(out, Event::BrokenBody(error), After::Close);
                return false;
            }
            _ => {
                self.stop(
                    out,
                    Event::BrokenBody(RequestError::BadChunked),
                    After::Close,
                );
                return false;
            }
        };
        let mut count = self.scanner.count;
        if !self.server {
            if folded(
                if self.buffered {
                    part(&self.buffer, 0, self.filled)
                } else {
                    rest
                },
                &self.rows,
                count,
            ) {
                if !self.buffered {
                    keep(&mut self.buffer, 0, part(rest, 0, length));
                    self.buffered = true;
                    self.filled = length;
                }
                count = unfold(&mut self.buffer, &mut self.rows, count);
            }
        }
        let section = if self.buffered {
            field_section(part(&self.buffer, 0, self.filled), &mut self.rows, count)
        } else {
            field_section(rest, &mut self.rows, count)
        };
        self.fields = count;
        match trailer_error(&section, self.server) {
            Some(error) => self.stop(out, Event::BrokenBody(error), After::Close),
            None => self.stop(out, Event::EndBody, self.after),
        }
        false
    }

    /// In a chunk-size line (`chunk-size [ chunk-ext ] CRLF`, RFC 9112 7.1;
    /// `ChunkSizeLine`): the line reader takes a run, then one octet.
    fn chunk_size(&mut self, segment: &[u8], out: &mut Step) -> bool {
        let rest = tail(segment, out.consumed);
        if rest.is_empty() {
            return false;
        }
        let mut taken = self.line.run(rest);
        if !self.line.full() {
            let byte = at(rest, taken);
            if byte < 256 {
                self.line.byte(byte as u8);
                taken = taken.wrapping_add(1);
            }
        }
        out.consumed = out.consumed.wrapping_add(taken);
        if !self.line.full() {
            return true;
        }
        match self.line.next() {
            Some(Ok(Fed::Last(ChunkSize::Exact(0)))) => {
                self.scanner = Scanner::new(false);
                self.buffered = false;
                self.filled = 0;
                self.fields = 0;
                self.state = State::Trailers;
                true
            }
            Some(Ok(Fed::Last(ChunkSize::Exact(size)))) => {
                self.budget = self.budget.wrapping_sub(size);
                self.state = State::ChunkData(size);
                true
            }
            Some(Ok(_)) => {
                // A chunk larger than the content still taken.
                let error = if self.server {
                    RequestError::ContentTooLarge
                } else {
                    RequestError::BadChunked
                };
                self.stop(out, Event::BrokenBody(error), After::Close);
                false
            }
            _ => {
                self.stop(
                    out,
                    Event::BrokenBody(RequestError::BadChunked),
                    After::Close,
                );
                false
            }
        }
    }

    /// At the CRLF that ends chunk data (RFC 9112 7.1; `RecvChunk`).
    fn chunk_end(&mut self, segment: &[u8], out: &mut Step, after_cr: bool) -> bool {
        let byte = at(segment, out.consumed);
        if byte == 256 {
            return false;
        }
        let want = if after_cr { b'\n' } else { b'\r' };
        if byte != want as u16 {
            self.stop(
                out,
                Event::BrokenBody(RequestError::BadChunked),
                After::Close,
            );
            return false;
        }
        out.consumed = out.consumed.wrapping_add(1);
        if after_cr {
            self.chunk_line();
        } else {
            self.state = State::ChunkEnd(true);
        }
        true
    }

    /// In content of a known extent: all of it that the segment holds is
    /// one event.
    fn content(&mut self, segment: &[u8], out: &mut Step, left: u64) -> u64 {
        let start = out.consumed;
        let have = segment.len().wrapping_sub(start);
        let count = if (have as u64) < left {
            have
        } else {
            left as usize
        };
        if count == 0 {
            return left;
        }
        let end = start.wrapping_add(count);
        out.consumed = end;
        out.event = Some(Event::Content(Span { start, end }));
        left.wrapping_sub(count as u64)
    }

    /// One move from the state the decoder is in. Gives whether another
    /// move can follow in this step: no event is out and the last move did
    /// something.
    fn advance(&mut self, segment: &[u8], out: &mut Step) -> bool {
        match self.state {
            State::Head => self.head(segment, out),
            State::Length(left) => {
                let rest = self.content(segment, out, left);
                self.state = if rest == 0 {
                    State::Finish
                } else {
                    State::Length(rest)
                };
                false
            }
            State::ChunkSize => self.chunk_size(segment, out),
            State::ChunkData(left) => {
                let rest = self.content(segment, out, left);
                self.state = if rest == 0 {
                    State::ChunkEnd(false)
                } else {
                    State::ChunkData(rest)
                };
                false
            }
            State::ChunkEnd(after_cr) => self.chunk_end(segment, out, after_cr),
            State::Trailers => self.trailers(segment, out),
            State::UntilClose => {
                let _ = self.content(segment, out, u64::MAX);
                false
            }
            State::Finish => {
                self.finish(out);
                false
            }
            State::Stopped(after) => {
                out.stop = Some(after);
                false
            }
        }
    }

    /// Reads on in `segment`, the next octets of the stream. Takes a prefix
    /// of it and reports at most one event. Call it again with the octets
    /// it did not take while it reports an event; when it reports none and
    /// no stop, it has taken the whole segment and needs the next one.
    pub fn step(&mut self, segment: &[u8]) -> Step {
        let mut out = Step {
            consumed: 0,
            event: None,
            stop: None,
        };
        let mut going = true;
        while going {
            going = self.advance(segment, &mut out);
        }
        out
    }

    /// The stream ended (`ConnEnd.closed`, `ConnEnd.closedWithError`). A
    /// body that runs to the close is over; whether it is complete is the
    /// engine's to tell from how the stream ended (RFC 9112 8, 9.8). A
    /// message cut short reports no event, except a request head that an
    /// error already applies to.
    pub fn end(&mut self) -> Step {
        let mut out = Step {
            consumed: 0,
            event: None,
            stop: None,
        };
        match self.state {
            State::Head => {
                if self.server & self.buffered & (self.filled != 0) {
                    self.request_done(&[], Found::More, &mut out);
                }
            }
            State::Finish => self.finish(&mut out),
            State::Stopped(after) => out.stop = Some(after),
            _ => {}
        }
        if out.stop.is_none() {
            out.stop = Some(After::Close);
            self.state = State::Stopped(After::Close);
        }
        out
    }
}

/// Whether a line after the first starts with whitespace: an obs-fold
/// (`Unfold`).
fn folded(bytes: &[u8], rows: &[Row], count: usize) -> bool {
    let mut found = false;
    let mut i = 1usize;
    while i < count {
        let first = at(bytes, row(rows, i).start as usize);
        found = found | (first == b' ' as u16) | (first == b'\t' as u16);
        i = i.wrapping_add(1);
    }
    found
}

/// The error of a trailer section whose lines are not all field lines: for
/// a server an obs-fold it rejects (RFC 9112 5.2; `hasTrailerObsFold`),
/// otherwise a malformed chunked body (`ChunkedBroken`).
fn trailer_error(section: &Section, server: bool) -> Option<RequestError> {
    if server & section.fold & !section.bare_cr {
        return Some(RequestError::ObsFold);
    }
    if section.bad | section.ws_colon | section.continuation {
        return Some(RequestError::BadChunked);
    }
    None
}

/// The error of a request-line that passed the longest one read before it
/// ended (`RequestError.targetTooLong`, `methodTooLong`, `badRequestLine`).
fn overlong(bytes: &[u8], scanner: &Scanner, limits: &Limits) -> RequestError {
    let partial = scanner.partial();
    let line = part(
        bytes,
        partial.start,
        partial.start.wrapping_add(partial.length),
    );
    match overlong_request_line(line, partial.cr, limits.max_method, limits.max_target) {
        Overlong::Target => RequestError::TargetTooLong,
        Overlong::Method => RequestError::MethodTooLong,
        Overlong::Bad => RequestError::BadRequestLine,
    }
}
