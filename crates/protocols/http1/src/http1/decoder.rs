//! The decoder of one side of a connection (`Http1Spec.Interface.Decoder`).
//!
//! An engine gives it the octets of the stream a segment at a time. Each
//! `step` takes a prefix of the segment and reports at most one event. A
//! head that lies inside one segment is read where it is; one that
//! straddles segments is copied once into the decoder's buffer and read
//! there. Content is reported as a range of the segment and never copied.

use super::chunk_line::{ChunkLine, ChunkSize};
use super::class::{FieldByte, at, keep, part, scan, tail};
use super::field::{Shape, field_line};
use super::head::{
    After, Asked, BodyKind, Config, Extent, FramingError, Limits, RequestError, RequestHead,
    ResponseHead, Verdict, field_section, request_head, response_head, unfold,
};
use super::lines::{Bounds, Found, Row, Rows, Scanner, StartFlaw, row};
use fictionet_codec::ascii::{Token, leading_short};
use fictionet_codec::parse::Parse;
use fictionet_codec::parse::{Bytewise, Fed, Span};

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
    /// Octets of the segment taken. With a stop of `After::Close` nothing
    /// after the message is read, and this is how far the decoder had
    /// looked, which can be past the octet that settled the outcome.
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
/// buffer a head that straddles segments is copied to, and `LINES` the most
/// field lines a head or a trailer section can have; `server` and
/// `client` say what they must be for the limits.
#[derive(Clone)]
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
    head_bounds: Bounds,
    trailer_bounds: Bounds,
    check: TrailerCheck,
    line: ChunkLine,
    request: RequestHead,
    response: ResponseHead,
    rows: Rows<LINES>,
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

/// The limit a client reads a response head within, counted from its first
/// octet: a status-line of `max_status_line` octets, its CRLF, and a header
/// section of `max_header` octets with the empty line that ends it
/// (`ResponseWithin`; RFC 9110 2.3), less the octet the scanner reads past
/// its limit. `fits` makes sure the sum does not wrap.
fn max_response(limits: &Limits) -> usize {
    limits
        .max_status_line
        .wrapping_add(limits.max_header)
        .wrapping_add(1)
}

/// The head buffer a client needs: a response head within `max_response`
/// and the octets the scanner reads past it.
fn client_head(limits: &Limits) -> Option<usize> {
    match limits.max_status_line.checked_add(limits.max_header) {
        Some(sum) => sum.checked_add(9),
        None => None,
    }
}

/// Whether a buffer of `head` octets and a table of `lines` rows can hold every
/// head and trailer section within `limits`, for a server or a client.
fn fits(limits: &Limits, head: usize, lines: usize, server: bool) -> bool {
    let start = match max_start(limits) {
        Some(start) => start,
        None => return false,
    };
    // The field lines of a head: within its field section on a server,
    // within the whole head on a client.
    let section = if server {
        limits.max_header
    } else {
        max_response(limits)
    };
    // An ignored empty line, the start-line and its CRLF, one octet past
    // it, then the field section and two octets past its limit.
    let whole = match start.checked_add(limits.max_header) {
        Some(sum) => sum.checked_add(9),
        None => None,
    };
    // A client also holds a response head at its limit.
    let response = if server { Some(0) } else { client_head(limits) };
    let trailer = limits.max_trailer.checked_add(2);
    let rows = lines.checked_mul(3);
    match (whole, response, trailer, rows) {
        (Some(whole), Some(response), Some(trailer), Some(rows)) => {
            (whole <= head)
                & (response <= head)
                & (trailer <= head)
                & (head <= u32::MAX as usize)
                & (section < rows)
                & (limits.max_trailer < rows)
        }
        _ => false,
    }
}

impl<const HEAD: usize, const LINES: usize> Decoder<HEAD, LINES> {
    fn new(config: Config, server: bool) -> Option<Self> {
        if !fits(&config.limits, HEAD, LINES, server) {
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
            head_bounds: bounds(&config.limits, server, true),
            trailer_bounds: bounds(&config.limits, server, false),
            check: TrailerCheck::NEW,
            line: ChunkLine::new(0, false),
            request: RequestHead::EMPTY,
            response: ResponseHead::EMPTY,
            rows: Rows::new(),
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

    /// A decoder of responses, with the same condition on `HEAD`, `HEAD`
    /// at least `max_status_line + max_header + 9`, and `LINES` more than a
    /// third of `max_trailer` and of `max_status_line + max_header + 1`. It
    /// reads every response head of at most that sum and one more octets:
    /// every head whose status-line is within `max_status_line` and whose
    /// header section is within `max_header`. It gives up on a longer head. Call
    /// `response` before the first step.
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
        match self.rows.all().get(index) {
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

    /// Gives up on a response: the connection closes, and no event says
    /// the message was malformed, since it was not shown to be (RFC 9112
    /// 9.5; `ClientOutcome.abort`).
    fn give_up(&mut self, out: &mut Step) {
        out.stop = Some(After::Close);
        self.state = State::Stopped(After::Close);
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
    #[inline]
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
        let extent = match found {
            Found::End(_) => Extent::Whole,
            Found::EndOver(_) => Extent::WholeOver,
            Found::TooLarge => Extent::Over,
            Found::BareLf => Extent::Unsplittable,
            Found::BareLfOver => Extent::UnsplittableOver,
            _ => Extent::Cut,
        };
        let count = self.scanner.count;
        let verdict = if let Found::Start(flaw) = found {
            self.request = RequestHead::EMPTY;
            Verdict::Rejected(match flaw {
                StartFlaw::Method => RequestError::MethodTooLong,
                StartFlaw::Target => RequestError::TargetTooLong,
                StartFlaw::Bad => RequestError::BadRequestLine,
            })
        } else {
            let bytes = if self.buffered {
                part(&self.buffer, 0, self.filled)
            } else {
                rest
            };
            request_head(
                bytes,
                &self.scanner,
                self.rows.all_mut(),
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
            self.rows.all(),
            count,
        ) {
            if !self.buffered {
                keep(&mut self.buffer, 0, part(rest, 0, length));
                self.buffered = true;
                self.filled = length;
            }
            count = unfold(&mut self.buffer, self.rows.all_mut(), count);
        }
        let bytes = if self.buffered {
            part(&self.buffer, 0, self.filled)
        } else {
            rest
        };
        let read = response_head(
            bytes,
            &self.scanner,
            self.rows.all_mut(),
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
    #[inline]
    fn head(&mut self, segment: &[u8], out: &mut Step) -> bool {
        let rest = tail(segment, out.consumed);
        if rest.is_empty() {
            return false;
        }
        let bounds = self.head_bounds;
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
        let bounds = self.trailer_bounds;
        let was = self.buffered;
        let (found, taken) = self.scan(rest, &bounds);
        if !was {
            self.origin = out.consumed;
        }
        out.consumed = out.consumed.wrapping_add(taken);
        let bytes = if self.buffered {
            part(&self.buffer, 0, self.filled)
        } else {
            rest
        };
        // A field line over its limit is judged when it ends (lines.rs). An
        // LF with no CR before it that ends one which passed the limit
        // earlier is one more octet that rules the section out after the
        // limit was passed: which came first decides, below.
        let over = matches!(
            found,
            Found::TooLarge | Found::EndOver(_) | Found::BareLfOver
        ) | (matches!(found, Found::BareLf)
            & (self.scanner.over_at(bytes, &bounds) != usize::MAX));
        let known = over | matches!(found, Found::More | Found::End(_));
        let mut flaw = true;
        if known {
            flaw = trailer_flaw(&mut self.check, &self.scanner, self.rows.all(), bytes);
        }
        if flaw & over {
            // Which came first decides. With both at one octet a server
            // answers the limit, which has a required status; a client
            // reports the body it has seen fail (the reference's
            // `trailerRun`).
            let ruled = ruled_out_at(&self.scanner, self.rows.all(), bytes);
            let passed = self.scanner.over_at(bytes, &bounds);
            flaw = if self.server {
                ruled < passed
            } else {
                ruled <= passed
            };
        }
        if flaw {
            self.stop(
                out,
                Event::BrokenBody(RequestError::BadChunked),
                After::Close,
            );
            return false;
        }
        let length = match found {
            Found::End(length) => length,
            Found::More => return false,
            _ => {
                // Over `max_trailer`, or a line over `max_field_line`.
                if self.server {
                    self.stop(
                        out,
                        Event::BrokenBody(RequestError::TrailerTooLarge),
                        After::Close,
                    );
                } else {
                    self.give_up(out);
                }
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
                self.rows.all(),
                count,
            ) {
                if !self.buffered {
                    keep(&mut self.buffer, 0, part(rest, 0, length));
                    self.buffered = true;
                    self.filled = length;
                }
                count = unfold(&mut self.buffer, self.rows.all_mut(), count);
            }
        }
        let section = if self.buffered {
            field_section(
                part(&self.buffer, 0, self.filled),
                self.rows.all_mut(),
                count,
            )
        } else {
            field_section(rest, self.rows.all_mut(), count)
        };
        self.fields = count;
        // Every line is a field line or a continuation. A server rejects
        // the obs-fold (RFC 9112 5.2; `hasTrailerObsFold`); a client has
        // replaced it.
        if section.continuation {
            self.stop(out, Event::BrokenBody(RequestError::ObsFold), After::Close);
        } else {
            self.stop(out, Event::EndBody, self.after);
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
                self.check = TrailerCheck::NEW;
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
                // A chunk larger than the content still taken (RFC 9110
                // 15.5.14). A client takes any size it can count.
                if self.server {
                    self.stop(
                        out,
                        Event::BrokenBody(RequestError::ContentTooLarge),
                        After::Close,
                    );
                } else {
                    self.give_up(out);
                }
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

/// What the scanner holds a head, or a trailer section, of this side to.
fn bounds(limits: &Limits, server: bool, head: bool) -> Bounds {
    if !head {
        return Bounds {
            empties: 0,
            words: false,
            max_method: 0,
            max_target: 0,
            whole: false,
            max_section: limits.max_trailer,
            counts_end: false,
            max_line: limits.max_field_line,
            lf_first: !server,
        };
    }
    if server {
        return Bounds {
            empties: 1,
            words: true,
            max_method: limits.max_method,
            max_target: limits.max_target,
            whole: false,
            max_section: limits.max_header,
            counts_end: true,
            max_line: limits.max_field_line,
            lf_first: false,
        };
    }
    // A client gives up on a response head that is not over after
    // `max_response` octets in all.
    Bounds {
        empties: 0,
        words: false,
        max_method: 0,
        max_target: 0,
        whole: true,
        max_section: max_response(limits),
        counts_end: true,
        max_line: usize::MAX,
        lf_first: true,
    }
}

/// How far the lines of a trailer section were checked as they came.
#[derive(Clone, Copy, Debug)]
struct TrailerCheck {
    /// Finished lines checked.
    rows: usize,
    /// The unfinished line the two fields below are about.
    line: usize,
    /// How far its field name was read.
    name_at: usize,
    /// Its name and colon were read.
    named: bool,
}

impl TrailerCheck {
    const NEW: Self = Self {
        rows: 0,
        line: usize::MAX,
        name_at: 0,
        named: false,
    };
}

/// Whether a finished trailer line can be part of a field section whose
/// obs-folds are replaced: a field line, or after another line a
/// continuation of value octets (the reference's `trailerLineOk`).
fn trailer_line_ok(bytes: &[u8], rows: &[Row], index: usize) -> bool {
    let mut line = row(rows, index);
    match field_line(bytes, &mut line) {
        Shape::Field => true,
        Shape::Continuation => (index != 0) & line.clean,
        _ => false,
    }
}

/// Whether the octets read of a trailer section already rule out every
/// chunked body (`ChunkedBroken`; the reference's `trailerLinesOk` and
/// `trailerTailOk`): a finished line that is no field line or continuation,
/// or an unfinished one that can become neither. Each octet is looked at
/// once: `check` keeps how far the lines and the name of the unfinished line
/// were read.
fn trailer_flaw(check: &mut TrailerCheck, scanner: &Scanner, rows: &[Row], bytes: &[u8]) -> bool {
    let mut flaw = false;
    while !flaw & (check.rows < scanner.count) {
        flaw = !trailer_line_ok(bytes, rows, check.rows);
        check.rows = check.rows.wrapping_add(1);
    }
    if flaw {
        return true;
    }
    let tail = scanner.tail();
    if tail.flawed {
        return true;
    }
    if tail.end == tail.start {
        return false;
    }
    let first = at(bytes, tail.start);
    if (first == b' ' as u16) | (first == b'\t' as u16) {
        return scanner.count == 0;
    }
    if check.line != tail.start {
        check.line = tail.start;
        check.name_at = tail.start;
        check.named = false;
    }
    if !check.named {
        let name = leading_short::<Token>(part(bytes, check.name_at, tail.end));
        check.name_at = check.name_at.wrapping_add(name);
        if check.name_at < tail.end {
            if (at(bytes, check.name_at) != b':' as u16) | (check.name_at == tail.start) {
                return true;
            }
            check.named = true;
        }
    }
    tail.pending & !check.named
}

/// How many octets of a trailer section had been read when the line
/// `bytes[start..end]` was first ruled out as a field line or a
/// continuation (`trailerLineOk`, `trailerTailOk`); past every count when
/// it is not ruled out. `ended` says a CR that can end the line follows it,
/// and `prev` that a line came before it. One pass over the line, made once,
/// when the section is refused.
fn line_ruled_out(bytes: &[u8], start: usize, end: usize, ended: bool, prev: bool) -> usize {
    if end <= start {
        return usize::MAX;
    }
    let line = part(bytes, 0, end);
    let first = at(line, start);
    let mut value = start;
    if (first == b' ' as u16) | (first == b'\t' as u16) {
        if !prev {
            return start.wrapping_add(1);
        }
    } else {
        let colon = start.wrapping_add(leading_short::<Token>(tail(line, start)));
        if colon == end {
            if ended {
                return end.wrapping_add(1);
            }
            return usize::MAX;
        }
        if (at(line, colon) != b':' as u16) | (colon == start) {
            if (colon == start) & (first == b'\r' as u16) {
                // A CR that starts a line can begin the CRLF that ends the
                // section: the octet after it, no LF, rules it out.
                return start.wrapping_add(2);
            }
            return colon.wrapping_add(1);
        }
        value = colon.wrapping_add(1);
    }
    let bad = value.wrapping_add(scan::<FieldByte>(line, value));
    if bad >= end {
        return usize::MAX;
    }
    if at(line, bad) == b'\r' as u16 {
        // A CR is ruled out by the octet after it that is no LF.
        return bad.wrapping_add(2);
    }
    bad.wrapping_add(1)
}

/// How many octets of a trailer section had been read when it was first
/// ruled out (`trailer_flaw`, with the place).
fn ruled_out_at(scanner: &Scanner, rows: &[Row], bytes: &[u8]) -> usize {
    let mut first = usize::MAX;
    let mut index = 0usize;
    while (first == usize::MAX) & (index < scanner.count) {
        let line = row(rows, index);
        first = line_ruled_out(
            bytes,
            line.start as usize,
            line.end as usize,
            true,
            index != 0,
        );
        index = index.wrapping_add(1);
    }
    if first != usize::MAX {
        return first;
    }
    let tail = scanner.tail();
    line_ruled_out(
        bytes,
        tail.start,
        tail.end,
        tail.pending,
        scanner.count != 0,
    )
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
