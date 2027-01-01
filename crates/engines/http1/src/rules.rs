//! The rules of the connection: each constructor of the spec's `Move`
//! relation (`Http1EngineSpec.lean`) is one function here, named after it,
//! and the spec's helper functions (`close`, `halfClose`, `startResponse`
//! and the rest) keep their names too.
//!
//! A rule runs only when everything it can queue has room. The three
//! places that decide to run rules check that first: `receive` (a decoder
//! event or the end of the stream), `takes_command` (an application
//! command) and `drive` (the engine's own work).

use crate::{Clock, RequestContext, RequestFacts, ResponseContext};
use alloc::vec::Vec;
use fictionet_codec::parse::Span;
use fictionet_core::{Piece, Time};
use fictionet_proto_http1::http1 as proto;
use fictionet_proto_http1::http1::{After, Asked, BodyKind, Version};

use crate::connection::{ExpectState, Info, Owed, RequestTraits, Work};
use crate::fields::{
    Facts, Head, exact, facts_of, lists_protocol, member, offers_all, part, same, tail,
};
use crate::{
    Below, Command, Error, Event, Exchange, Handoff, Held, Http1, Is, Read, ReceiveBoundary,
    Receiving, Refusal, SendClose, Sending, Wire, Write,
};
use crate::{Octets, Short, StreamCommand, StreamEvent};
use fictionet_interface_byte_stream::ReceiveEnd;

/// The most writes one rule queues: four. A generated error with a Date
/// uses two inline head pieces, the end of writing and the close.
pub const RULE_WRITES: usize = 4;

/// Input processing can need a response and a close even while application
/// output is blocked. Application admission leaves these slots available.
pub const READ_WRITES: usize = 2;

/// The most events a command or the engine's own work queues: a local
/// close on a client reports the response it abandons, the recovery record
/// and the closure.
const RULE_EVENTS: usize = 3;

/// The most events a decoder event queues: six, for a closing 417 that
/// stops a body (`closing_417_queues_six`).
const HEAD_EVENTS: usize = 6;

/// These kinds have no content (`emptyBody`).
const fn empty_body(kind: BodyKind) -> bool {
    match kind {
        BodyKind::None => true,
        BodyKind::Length(length) => length == 0,
        _ => false,
    }
}

/// Whether a final response closes the connection (RFC 9112 6.1 and 9.3).
const fn closes_response(
    exchange: Info,
    facts: Facts,
    kind: BodyKind,
    version: Version,
    drain: bool,
) -> bool {
    exchange.close
        || matches!((drain, exchange.received), (false, false))
        || facts.connection.close
        || matches!(kind, BodyKind::UntilClose)
        || matches!((facts.coded, version.minor), (true, 0))
}

/// What a server reads after a request (`afterRequest`): nothing more once
/// the connection closes after it, nothing until the answer to a CONNECT,
/// otherwise the next request.
const fn after_request(close: bool, connect: bool) -> Read {
    if close {
        return Read::Discard;
    }
    if connect { Read::Paused } else { Read::Head }
}

/// The diagnosis for a protocol request error (`ErrorFor`).
const fn error_for(error: proto::RequestError) -> Error {
    match error {
        proto::RequestError::WsBeforeColon
        | proto::RequestError::ObsFold
        | proto::RequestError::BadRequestLine
        | proto::RequestError::Malformed => Error::Malformed,
        proto::RequestError::Host
        | proto::RequestError::HttpEmptyHost
        | proto::RequestError::Userinfo => Error::BadHost,
        proto::RequestError::TargetTooLong => Error::TargetTooLong,
        proto::RequestError::HeaderTooLarge | proto::RequestError::TrailerTooLarge => {
            Error::FieldsTooLarge
        }
        proto::RequestError::MethodTooLong => Error::MethodTooLong,
        proto::RequestError::ConnectPort => Error::BadTargetPort,
        proto::RequestError::Framing(framing) => match framing {
            proto::FramingError::TeNotChunkedFinal
            | proto::FramingError::InvalidTransferEncoding => Error::NonfinalChunked,
            proto::FramingError::InvalidContentLength => Error::InvalidLength,
            proto::FramingError::BothClTe => Error::BothFraming,
            proto::FramingError::RepeatedCl => Error::RepeatedLength,
        },
        proto::RequestError::UnknownCoding => Error::UnknownCoding,
        proto::RequestError::ChunkedParams | proto::RequestError::CompressionParams => {
            Error::CodingParameters
        }
        proto::RequestError::BadChunked => Error::BrokenChunked,
        proto::RequestError::VersionNotSupported => Error::UnsupportedVersion,
        proto::RequestError::ContentTooLarge => Error::ContentTooLarge,
    }
}

/// The diagnosis for a response the client drops (`responseError`).
const fn response_error(framing: Option<proto::FramingError>) -> Error {
    match framing {
        Some(proto::FramingError::InvalidContentLength) => Error::InvalidLength,
        Some(proto::FramingError::BothClTe) => Error::BothFraming,
        Some(proto::FramingError::RepeatedCl) => Error::RepeatedLength,
        Some(proto::FramingError::TeNotChunkedFinal) => Error::NonfinalChunked,
        Some(proto::FramingError::InvalidTransferEncoding) | None => Error::Malformed,
    }
}

/// The status the engine answers a diagnosis with (`ErrorStatus`). Where
/// the spec leaves a choice: 431 for fields too large (RFC 6585 5), 505
/// for a major version it does not speak (RFC 9110 15.6.6).
const fn error_status(reason: Error) -> u16 {
    match reason {
        Error::MethodTooLong | Error::UnknownCoding => 501,
        Error::TargetTooLong => 414,
        Error::FieldsTooLarge => 431,
        Error::ContentTooLarge => 413,
        Error::UnsupportedVersion => 505,
        _ => 400,
    }
}

/// How a status code is interpreted (`effectiveStatus`; RFC 9110 15): an
/// invalid code as 500, a code RFC 9110 does not define as the x00 of its
/// class.
const fn effective_status(status: u16) -> u16 {
    if (status < 100) || (status > 599) {
        return 500;
    }
    let class = status / 100;
    let rest = status % 100;
    let most = match class {
        1 => 1,
        2 => 6,
        3 => 8,
        4 => 18,
        _ => 5,
    };
    let known = (rest <= most) || ((class == 4) && matches!(rest, 21 | 22 | 26));
    if known { status } else { class * 100 }
}

/// What the connection needs of a method: how a response to it is framed,
/// and whether it is safe and idempotent (`safe`, `idempotent`; RFC 9110
/// 9.2.1, 9.2.2).
fn method_facts(method: &[u8]) -> (Asked, bool, bool) {
    let asked = proto::asked(method);
    let safe = exact(method, b"GET")
        | exact(method, b"HEAD")
        | exact(method, b"OPTIONS")
        | exact(method, b"TRACE");
    let idempotent = safe | exact(method, b"PUT") | exact(method, b"DELETE");
    (asked, safe, idempotent)
}

/// Writes the field lines of `head` through the encoder. A line the head
/// does not have is given to the encoder as an empty name, which it
/// refuses, so a refusal always leaves the encoder between messages.
fn write_fields<H: Head, K: proto::Knowledge, const LINES: usize>(
    encoder: &mut proto::Encoder<K, LINES>,
    out: &mut [u8],
    head: &H,
) -> bool {
    let octets = head.octets();
    let count = head.fields();
    let mut ok = true;
    let mut i = 0usize;
    while ok && (i < count) {
        let written = match head.field(i) {
            Some(field) => encoder.field(
                out,
                part(octets, field.name.start, field.name.end),
                part(octets, field.value.start, field.value.end),
            ),
            None => encoder.field(out, &[], &[]),
        };
        ok = written.is_ok();
        i += 1;
    }
    ok
}

/// Octets occupied by the encoded fields and the terminating empty line.
fn fields_room(head: &impl Head, lines: usize) -> Option<usize> {
    let count = head.fields();
    if count > lines {
        return None;
    }
    let octets = head.octets();
    let mut length = Some(b"\r\n".len());
    let mut i = 0;
    while length.is_some() && i < count {
        length = match (length, head.field(i)) {
            (Some(length), Some(field)) => {
                let name = part(octets, field.name.start, field.name.end);
                let value = part(octets, field.value.start, field.value.end);
                let lengths = length
                    .saturating_add(name.len())
                    .saturating_add(value.len());
                lengths.checked_add(b": \r\n".len())
            }
            _ => None,
        };
        i += 1;
    }
    length
}

/// `a + b`, or nothing past the last clock value.
const fn later(a: u64, b: u64) -> Option<u64> {
    a.checked_add(b)
}

/// Preserve a field value before the receive buffer is reused. Each comma
/// replaces the field line's name and delimiter, so the joined values fit
/// inside the original accepted header section.
fn append_offer(out: &mut Vec<u8>, value: &[u8]) {
    if !out.is_empty() {
        out.push(b',');
    }
    let mut i = 0usize;
    while i < value.len() {
        let byte = match value.get(i) {
            Some(byte) => *byte,
            None => return,
        };
        out.push(byte);
        i += 1;
    }
}

fn value_bytes(value: &Option<Vec<u8>>) -> Option<&[u8]> {
    match value {
        Some(bytes) => Some(bytes),
        None => None,
    }
}

fn response_context<'a>(
    request: &'a RequestFacts,
    octets: &'a [u8],
    context: ResponseContext,
    date: &'a Option<[u8; 29]>,
    closes: bool,
    received: bool,
) -> proto::ServerSendCtx<'a> {
    proto::ServerSendCtx {
        method: &request.method,
        request_version: request.version,
        request_te: value_bytes(&request.te),
        request_upgrade: value_bytes(&request.upgrade),
        get_length: context.get_length,
        upgrade_acceptable: part(
            octets,
            context.upgrade_acceptable.start,
            context.upgrade_acceptable.end,
        ),
        persistent: true,
        has_clock: date.is_some(),
        clock_now: match date {
            Some(bytes) => Some(bytes),
            None => None,
        },
        before_content_read: !received,
        client_needs_downgrade: context.client_needs_downgrade,
        closes,
    }
}

/// Internally generated responses have an empty selected representation
/// and no application-specific upgrade protocol.
const fn automatic_context() -> ResponseContext {
    ResponseContext {
        get_length: Some(0),
        upgrade_acceptable: Span { start: 0, end: 0 },
        client_needs_downgrade: false,
    }
}

/// The longest line of `error_head`, a Date field.
pub const ERROR_LINE: usize = 35;

/// The octets of its fields: Content-Length, Date and Connection, each with
/// its CRLF, and the empty line.
pub const ERROR_FIELDS: usize = 77;

fn error_head<K: proto::Knowledge, const LINES: usize>(
    encoder: &mut proto::Encoder<K, LINES>,
    request: &RequestFacts,
    date: Option<[u8; 29]>,
    received: bool,
    status: u16,
    kind: BodyKind,
) -> Option<(Short, Short)> {
    let ctx = response_context(request, &[], automatic_context(), &date, true, received);
    let mut storage = [0u8; 128];
    let out = &mut storage[..];
    let mut ok = encoder
        .status_line(out, Version::HTTP_11, status, &[])
        .is_ok();
    if ok {
        ok = encoder.field(out, b"Content-Length", b"0").is_ok();
    }
    if ok && let Some(date) = date {
        ok = encoder.field(out, b"Date", &date).is_ok();
    }
    if ok {
        ok = encoder.field(out, b"Connection", b"close").is_ok();
    }
    if !ok {
        return None;
    }
    let Ok(length) = encoder.head(out, proto::SendContext::Response(ctx), kind) else {
        return None;
    };
    if length == 0 {
        return None;
    }
    let split = if length > crate::SHORT {
        crate::SHORT
    } else {
        0
    };
    let prefix = short_copy(part(&storage, 0, split));
    let head = short_copy(part(&storage, split, length));
    Some((prefix, head))
}

fn short_copy(bytes: &[u8]) -> Short {
    let mut out = Short::new();
    let length = bytes.len().min(crate::SHORT);
    let mut i = 0;
    while i < length {
        if let Some(place) = out.room().get_mut(i) {
            let Some(byte) = bytes.get(i) else {
                break;
            };
            *place = *byte;
        }
        i += 1;
    }
    out.keep(length);
    out
}

/// Every selected protocol must occur in the request's combined offer.
fn selected_from(offered: &[u8], selected: &[u8]) -> bool {
    let mut all = true;
    let mut from = 0usize;
    while all & (from <= selected.len()) & (from != usize::MAX) {
        let m = member(selected, from);
        all = (m.start >= m.end) | lists_protocol(offered, part(selected, m.start, m.end));
        from = m.next;
    }
    all
}

#[derive(Clone, Copy)]
struct RequestLine {
    method: Span,
    target: Span,
    version: Version,
}

/// The status line, field lines, framing, and sender context of a response.
#[derive(Clone, Copy)]
struct ResponseMessage {
    version: Version,
    status: u16,
    reason: Span,
    kind: BodyKind,
    context: ResponseContext,
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    // ---- Room ----

    /// Whether the application queue has `user` free places and the
    /// transport queue `wire`.
    const fn room(&self, user: usize, wire: usize) -> bool {
        let held = self.user.len();
        let queued = self.wire.len();
        if (held > USER) || (queued > WIRE) {
            return false;
        }
        (USER - held >= user) && (WIRE - queued >= wire)
    }

    /// Whether a command is carried out now: room for the events and
    /// writes of any rule, one content piece of octets, and on a client
    /// that could start a request a free exchange.
    pub(crate) const fn command_room(&self) -> bool {
        // Leave room after a refusal for a Continue notice, an abandoned
        // response and the three places needed to close without a pull.
        if !self.room(HEAD_EVENTS, RULE_WRITES + READ_WRITES) {
            return false;
        }
        let octets = self.config.transport_octets;
        if self.wire_octets > octets {
            return false;
        }
        if octets - self.wire_octets < self.config.piece {
            return false;
        }
        let full = self.rules.full();
        !(full && !self.server && matches!(self.write, Write::Ready))
    }

    /// Whether the next command is pulled: with room while the connection
    /// is HTTP, and afterwards whenever its refusal has a place.
    pub(crate) const fn takes_command(&self) -> bool {
        if self.connection.live {
            return self.command_room();
        }
        self.room(1, 0)
    }

    // ---- The two queues (`emit`) ----

    /// Queues an event for the application.
    fn emit(&mut self, event: Event<B>) {
        let octets = match &event {
            Event::Content { bytes, .. } => bytes.len(),
            _ => 0,
        };
        let parks = match &event {
            Event::RequestHead { .. } | Event::ResponseHead { .. } | Event::Interim { .. } => true,
            Event::EndMessage { trailers, .. } => *trailers != 0,
            _ => false,
        };
        match self.user.push(event) {
            Ok(()) => {
                self.user_octets += octets;
                if parks {
                    self.parked += 1;
                }
            }
            Err(_) => self.overrun = true,
        }
    }

    /// The application pulled an event whose head the reader was keeping.
    pub(crate) const fn unpark(&mut self) {
        if self.parked != 0 {
            self.parked -= 1;
        }
    }

    /// Queues a write for the stream. The oldest write waits in `front`.
    fn send(&mut self, wire: Wire<B>) {
        if self.front.is_none() & self.wire.is_empty() {
            self.front = Some(wire);
            return;
        }
        match self.wire.push(wire) {
            Ok(()) => {}
            Err(_) => self.overrun = true,
        }
    }

    /// Transport activity now (`active`).
    const fn active(&mut self) {
        self.last_activity = self.now;
    }

    // ---- The pending exchanges ----

    /// Adds the table row of exchange `number`, just added to `rules`.
    fn insert(&mut self, number: u64, head: Option<H>) -> Option<usize> {
        if let Ok(row) = self.exchanges.insert(
            number,
            Exchange {
                head,
                request: RequestFacts {
                    method: Vec::new(),
                    version: Version::HTTP_11,
                    te: None,
                    upgrade: None,
                },
            },
        ) {
            if self.rules.pending() == 1 {
                self.oldest = row;
            }
            Some(row)
        } else {
            self.overrun = true;
            None
        }
    }

    /// Takes the table row of the oldest exchange out, after `rules` took
    /// the exchange out: its final response has started.
    fn drop_oldest(&mut self) {
        let _ = self.exchanges.remove(self.oldest);
        self.oldest = 0;
        if self.rules.pending() != 0
            && let Some(row) = self.exchanges.find(&Is(self.rules.first()))
        {
            self.oldest = row;
        }
    }

    /// Takes every table row out.
    fn clear_pending(&mut self) {
        let mut row = 0usize;
        while row < PENDING {
            let _ = self.exchanges.remove(row);
            row += 1;
        }
    }

    // ---- The current head ----

    /// The Host line of the current head, which the application does not see
    /// in an absolute-form request. An accepted request has one at most.
    fn hide_host(&mut self, absolute: bool) {
        self.hidden_field = None;
        if !absolute {
            return;
        }
        let mut i = 0usize;
        while i < self.decoder.fields() {
            if let Some(field) = self.decoder.field(i)
                && same(
                    part(self.octets(), field.name.start, field.name.end),
                    b"host",
                )
            {
                self.hidden_field = Some(i);
                return;
            }
            i += 1;
        }
    }

    /// Only Upgrade values outlive the decoder's head. The decoder's
    /// header limit bounds them before this request can be admitted.
    fn request_field_values(&self, name: &[u8]) -> Option<Vec<u8>> {
        let mut values = Vec::new();
        let mut found = false;
        let mut i = 0;
        while i < self.decoder.fields() {
            if let Some(field) = self.decoder.field(i) {
                let bytes = self.octets();
                if same(part(bytes, field.name.start, field.name.end), name) {
                    if found {
                        values.push(b',');
                    }
                    let value = part(bytes, field.value.start, field.value.end);
                    let mut j = 0;
                    while j < value.len() {
                        let Some(byte) = value.get(j) else {
                            break;
                        };
                        values.push(*byte);
                        j += 1;
                    }
                    found = true;
                }
            }
            i += 1;
        }
        if found { Some(values) } else { None }
    }

    fn received_request(&self) -> RequestFacts {
        let head = self.decoder.request_head();
        let mut method = Vec::new();
        append_offer(
            &mut method,
            part(self.octets(), head.method.start, head.method.end),
        );
        RequestFacts {
            method,
            version: head.version,
            te: self.request_field_values(b"te"),
            upgrade: self.request_field_values(b"upgrade"),
        }
    }

    fn selected_line_offered(&self, head: &H, index: usize) -> bool {
        let Some(field) = head.field(index) else {
            return false;
        };
        let octets = head.octets();
        if !same(part(octets, field.name.start, field.name.end), b"upgrade") {
            return true;
        }
        match self.exchanges.get(self.oldest) {
            Some(exchange) => match &exchange.request.upgrade {
                Some(offered) => {
                    selected_from(offered, part(octets, field.value.start, field.value.end))
                }
                None => false,
            },
            None => false,
        }
    }

    fn response_selects_offered(&self, head: &H) -> bool {
        let mut all = true;
        let mut i = 0usize;
        while all & (i < head.fields()) {
            all = self.selected_line_offered(head, i);
            i += 1;
        }
        all
    }

    /// Whether the oldest request offered every protocol that field line
    /// `index` of the response the decoder just read selects.
    fn line_offered(&self, index: usize) -> bool {
        let Some(field) = self.decoder.field(index) else {
            return true;
        };
        let octets = self.octets();
        let name = part(octets, field.name.start, field.name.end);
        if !same(name, b"upgrade") {
            return true;
        }
        let value = part(octets, field.value.start, field.value.end);
        match self.exchanges.get(self.oldest) {
            Some(exchange) => match &exchange.head {
                Some(request) => offers_all(request, value),
                None => false,
            },
            None => false,
        }
    }

    /// Whether the oldest request offered every protocol the response the
    /// decoder just read selects (`UpgradeReceived`, its last clause; RFC
    /// 9110 7.8).
    fn selects_offered(&self) -> bool {
        let count = self.decoder.fields();
        let mut all = true;
        let mut i = 0usize;
        while all && (i < count) {
            all = self.line_offered(i);
            i += 1;
        }
        all
    }

    // ---- Closing (`cancelRequests`, `close`, `halfClose`, `finishClosure`) ----

    /// Takes back the writes the stream has not been given
    /// (`cancelRequests`); the ends of writing stay, in order.
    fn cancel_requests(&mut self) {
        match self.front.take() {
            Some(Wire::Octets { .. }) => {}
            other => self.front = other,
        }
        let mut left = self.wire.len();
        while left != 0 {
            match self.wire.pop() {
                Some(Wire::Octets { .. }) | None => {}
                Some(other) => self.send(other),
            }
            left -= 1;
        }
        if self.front.is_none() {
            self.front = self.wire.pop();
        }
        self.wire_octets = 0;
    }

    /// Ends HTTP on the connection (`close`). A client reports every
    /// request that got no final response.
    fn close(&mut self) {
        if !self.server {
            self.cancel_requests();
            let current = matches!(self.read, Read::Body(_)) | self.abandoned.is_some();
            let first = self.rules.first();
            let from = if current && (first != 0) {
                first - 1
            } else {
                first
            };
            let event = Event::Recovery {
                from,
                until: first.wrapping_add(self.rules.pending() as u64),
                was_pipelined: self.history.pipelined,
                failed_pipeline: self.history.pipelined && !self.history.last_complete_closed,
                explicitly_closed: self.history.last_complete_closed,
            };
            self.emit(event);
        }
        self.connection.live = false;
        self.read = Read::Ended;
        self.write = Write::Ended;
        self.clear_pending();
        self.rules.close();
        self.send(Wire::Close);
        self.emit(Event::Closed);
    }

    /// Stops writing and keeps reading what the peer still sends
    /// (`halfClose`; RFC 9112 9.6).
    fn half_close(&mut self) {
        let ended = matches!(self.write, Write::Ended);
        self.write = Write::Ended;
        self.read = if self.connection.peer_ended {
            Read::Ended
        } else {
            Read::Discard
        };
        self.rules.half_close();
        if !ended {
            self.active();
            self.send(Wire::Finish);
        }
    }

    /// Closes once both directions are over (`finishClosure`), or this side
    /// has `waited` for the peer's.
    fn finish_closure(&mut self, waited: bool) {
        if (self.connection.peer_ended | waited) & matches!(self.write, Write::Ended) {
            self.close();
        }
    }

    /// Whether the connection may close by a local choice
    /// (`MayCloseLocally`): a server still owes every error response.
    pub(crate) const fn may_close_locally(&self) -> bool {
        !self.server || self.rules.may_close()
    }

    /// A side that stops reading a message before its end reports that
    /// message incomplete (`abandonResponse`; RFC 9112 6.3 item 6, 8). A
    /// rejected request being drained was never delivered, so it is not
    /// reported.
    fn abandon_response(&mut self) {
        if let Read::Body(rd) = self.read {
            if self.server {
                if rd.discard {
                    return;
                }
            } else {
                self.abandoned = Some(rd.number);
            }
            self.emit(Event::Error {
                number: rd.number,
                reason: Error::Incomplete,
            });
        }
    }

    /// Hands the connection to its next owner (`handOver`).
    fn hand_over(&mut self, hand: Handoff) {
        if !self.server && (self.rules.pending() != 0) {
            let first = self.rules.first();
            let event = Event::Recovery {
                from: first,
                until: first.wrapping_add(self.rules.pending() as u64),
                was_pipelined: self.history.pipelined,
                failed_pipeline: false,
                explicitly_closed: true,
            };
            self.emit(event);
        }
        self.connection.live = false;
        self.handed = true;
        self.rules.end_requests();
        self.emit(Event::HandedOff {
            number: hand.number,
            tunnel: hand.tunnel,
        });
    }

    // ---- From below ----

    /// Keeps what the stream gave; the rules run from `advance`. Notices
    /// about the stream's own storage and shutdown change nothing here.
    pub(crate) fn receive_stream(&mut self, event: StreamEvent<B>) {
        match event {
            StreamEvent::Data { span } => {
                let length = span.len();
                if self.segment.is_some()
                    | (length > self.config.stream_segment)
                    | (span.backing_len() > self.config.stream_backing)
                {
                    self.overrun = true;
                    self.below = Below::Failed;
                } else {
                    // A fragment counts even before it completes a head.
                    // Leave an expired clock for the timeout to run first.
                    if length != 0 && !self.timed_out() {
                        self.active();
                    }
                    self.segment = Some(Held { bytes: span, at: 0 });
                }
            }
            StreamEvent::Ended(ending) => {
                if matches!(self.below, Below::Open) {
                    self.below = Below::Ended(ending);
                }
            }
            // HTTP cannot continue an exchange after either direction
            // fails. Its closure is a user of the stream's half failures.
            StreamEvent::ReadFailed(_) | StreamEvent::WriteFailed(_) | StreamEvent::Failed(_) => {
                self.below = Below::Failed;
            }
            StreamEvent::WriteFinished | StreamEvent::Closed => {}
        }
    }

    /// The clock reached `now` (`Move.time`). The wait for 100 is released
    /// by `tick`.
    pub(crate) const fn time(&mut self, now: Time) {
        if now.as_micros() > self.now {
            self.now = now.as_micros();
        }
    }

    /// One rule that is enabled and has room, if there is one. It does
    /// something exactly when `enabled` says so.
    pub(crate) fn advance(&mut self) -> bool {
        if !self.connection.live {
            if self.handed {
                return false;
            }
            return self.release_segment(true);
        }
        if matches!(self.below, Below::Failed) {
            if !self.room(RULE_EVENTS, 0) {
                return false;
            }
            self.transport_failed();
            return true;
        }
        if self.drive() {
            return true;
        }
        self.receive()
    }

    /// Whether a rule is enabled and has room: whether a step now does
    /// something with no new input.
    pub(crate) const fn enabled(&self) -> bool {
        if !self.connection.live {
            return !self.handed & self.releasable(true);
        }
        if matches!(self.below, Below::Failed) {
            return self.room(RULE_EVENTS, 0);
        }
        self.own_work().is_some() | self.readable()
    }

    // ---- Reading ----

    /// Whether the held segment can go back: the engine has read it (or
    /// `whole`: reads no more), and neither the engine nor the application
    /// queue holds a range of it.
    const fn releasable(&self, whole: bool) -> bool {
        let unread = match &self.segment {
            Some(held) => (held.at < held.bytes.len()) | self.reading.again,
            None => return false,
        };
        if !whole & unread {
            return false;
        }
        (self.user_octets == 0) && (self.parked == 0)
    }

    /// Gives the held segment back when it can go.
    fn release_segment(&mut self, whole: bool) -> bool {
        if !self.releasable(whole) {
            return false;
        }
        self.segment = None;
        self.carry = None;
        self.reading.again = false;
        true
    }

    /// Whether the held segment has octets the reader has not taken.
    const fn unread(&self) -> bool {
        match &self.segment {
            Some(held) => held.at < held.bytes.len(),
            None => false,
        }
    }

    /// The stream ended and its end has not been acted on.
    const fn end_ready(&self) -> bool {
        matches!(self.below, Below::Ended(_)) && !self.reading.settled
    }

    /// Room for everything one decoder event or the end of the stream can
    /// queue, and no head the application has yet to read.
    const fn read_room(&self) -> bool {
        if self.parked != 0 {
            return false;
        }
        let ends = self.rules.pending() + 2;
        let events = if ends > HEAD_EVENTS {
            ends
        } else {
            HEAD_EVENTS
        };
        self.room(events, READ_WRITES)
    }

    /// Whether `receive` does something.
    const fn readable(&self) -> bool {
        if !self.read_room() {
            return false;
        }
        match self.read {
            Read::Ended => self.releasable(true),
            Read::Paused => self.end_ready(),
            Read::Discard => match &self.segment {
                Some(held) => {
                    if held.at < held.bytes.len() {
                        true
                    } else {
                        self.releasable(true)
                    }
                }
                None => self.end_ready(),
            },
            Read::Head => self.message_ready(),
            Read::Body(rd) => match self.carry {
                Some(_) => rd.discard || (self.user_octets < self.config.user_octets),
                None => self.message_ready(),
            },
        }
    }

    /// Whether `read_message` does something.
    const fn message_ready(&self) -> bool {
        let unread = match &self.segment {
            Some(held) => (held.at < held.bytes.len()) | self.reading.again,
            None => return self.end_ready(),
        };
        if !unread {
            return self.releasable(false);
        }
        // RFC 9112 9.5: with every exchange in use the next request stays
        // with the stream.
        if !self.reading.started && self.server && self.rules.full() {
            return false;
        }
        if let Read::Body(rd) = self.read
            && !rd.discard
            && (self.user_octets >= self.config.user_octets)
        {
            return false;
        }
        true
    }

    /// One step of reading: content the application queue had no room
    /// for, the next decoder event, or the end of the stream. It runs only
    /// with room for everything one event can queue.
    fn receive(&mut self) -> bool {
        if !self.readable() {
            return false;
        }
        match self.read {
            Read::Ended => self.release_segment(true),
            Read::Paused => self.end_of_stream(),
            Read::Discard => {
                if self.segment.is_none() {
                    self.end_of_stream()
                } else if self.unread() {
                    self.discard();
                    true
                } else {
                    self.release_segment(true)
                }
            }
            Read::Head => self.read_message(),
            Read::Body(rd) => match self.carry {
                Some(_) => self.receive_data(rd),
                None => self.read_message(),
            },
        }
    }

    /// Steps the decoder over the held segment and applies the rule of
    /// the event it reports. Called when `message_ready`.
    fn read_message(&mut self) -> bool {
        let (length, at) = match &self.segment {
            Some(held) => (held.bytes.len(), held.at),
            None => return self.end_of_stream(),
        };
        if (at >= length) && !self.reading.again {
            return self.release_segment(false);
        }
        if !self.reading.started {
            if self.server {
                self.decoder.request();
            } else if let Some(exchange) = self.rules.oldest() {
                self.decoder.response(exchange.asked);
            } else {
                self.extra();
                return true;
            }
            self.reading.started = true;
        }
        let step = match &self.segment {
            Some(held) => self.decoder.step(tail(held.bytes.bytes(), at)),
            None => return false,
        };
        if let Some(held) = &mut self.segment {
            held.at = at + step.consumed;
        }
        self.reading.again = step.event.is_some() & step.stop.is_none();
        if step.stop.is_some() {
            self.reading.started = false;
        }
        match step.event {
            Some(event) => self.decoded(event, at),
            None => {
                if matches!(step.stop, Some(After::Close)) {
                    self.gave_up();
                } else if (at < length) & (step.consumed == 0) {
                    // The range still claims unread bytes but the decoder
                    // saw none. Retrying the same range cannot advance it.
                    self.overrun = true;
                    self.below = Below::Failed;
                }
            }
        }
        true
    }

    /// The decoder stopped reading a response it will not hold: a head or
    /// a trailer section over its limits, or a chunk too large to count
    /// (RFC 9112 9.5; RFC 9110 5.4; `ClientOutcome.abort`). In the head
    /// that is the spec's `rejectedResponse none`, so `Move.clientRejected`.
    /// In the body the response is incomplete and the client closes, as
    /// for an end of the stream inside it (`failBody`; RFC 9112 8).
    fn gave_up(&mut self) {
        if self.server {
            // A server's decoder stops only with an event.
            self.overrun = true;
            return;
        }
        match self.read {
            Read::Head => self.client_rejected(None),
            Read::Body(rd) => self.fail_body(rd, Error::Incomplete, 400),
            _ => {}
        }
    }

    /// The rule for a decoder event (`CodecInput`). `base` is where in the
    /// segment the step that reported it began.
    pub(crate) fn decoded(&mut self, event: proto::Event, base: usize) {
        match event {
            // Content is carried only for the body being read: content of
            // a message no exchange took is dropped, never carried into the
            // next message (RFC 9112 6.3 item 6 counts a body's own octets).
            proto::Event::Content(span) => {
                if let Read::Body(rd) = self.read {
                    self.carry = Some(Span {
                        start: base + span.start,
                        end: base + span.end,
                    });
                    let _ = self.receive_data(rd);
                }
            }
            proto::Event::RequestHead => {
                self.head_at = base;
                self.server_head();
            }
            proto::Event::RejectedHead(error) => {
                self.head_at = base;
                self.hidden_field = None;
                self.server_rejected(error);
            }
            proto::Event::ResponseHead => {
                self.head_at = base;
                self.hidden_field = None;
                self.response_head();
            }
            proto::Event::RejectedResponse(framing) => self.client_rejected(framing),
            proto::Event::EndBody => {
                self.head_at = base;
                self.hidden_field = None;
                if let Read::Body(rd) = self.read {
                    self.receive_end(rd);
                }
            }
            proto::Event::BrokenBody(error) => {
                if let Read::Body(rd) = self.read {
                    self.body_failure(rd, error);
                }
            }
        }
    }

    /// The stream ended and every octet before the end was read
    /// (`EofInput`): the decoder settles the message being read, then the
    /// rule for the end in the state that leaves.
    fn end_of_stream(&mut self) -> bool {
        let Below::Ended(ending) = self.below else {
            return false;
        };
        if self.reading.settled {
            return false;
        }
        self.reading.settled = true;
        // A message cut off by the close is dropped unread (RFC 9112 9.6).
        if self.reading.started & !matches!(self.read, Read::Discard) {
            self.reading.started = false;
            let step = self.decoder.end();
            if let Some(event) = step.event {
                self.decoded(event, 0);
            }
        }
        let clean = matches!(ending, ReceiveEnd::Normal);
        match self.read {
            Read::Head => {
                if self.server {
                    self.server_eof();
                } else {
                    self.client_eof();
                }
            }
            Read::Body(rd) => {
                if !rd.to_close {
                    self.body_eof(rd);
                } else if clean {
                    self.close_body_eof(rd);
                } else {
                    self.close_body_broken(rd);
                }
            }
            Read::Discard => self.discard_eof(),
            Read::Paused => self.paused_eof(),
            Read::Ended => {}
        }
        true
    }

    /// `Move.serverHead` (`receiveRequest`): a request head arrived. The
    /// exchange keeps what later rules read of it; the head itself goes to
    /// the application by `Event::RequestHead`.
    fn server_head(&mut self) {
        let head = *self.decoder.request_head();
        let (asked, safe, idempotent) =
            method_facts(part(self.octets(), head.method.start, head.method.end));
        let modern = head.version.at_least_11();
        let empty = empty_body(head.kind);
        let connect = matches!(asked, Asked::Connect);
        let info = Info {
            asked,
            close: head.close,
            received: empty,
            work: Work::Waiting,
            upgrade: head.connection_upgrade,
            error: None,
            traits: RequestTraits {
                modern,
                safe,
                idempotent,
            },
            expect: ExpectState {
                continue_due: modern && head.expect_continue && !empty,
                sent100: false,
                expects: head.expect_continue,
            },
        };
        let Some(number) = self.rules.receive_request(info) else {
            self.overrun = true;
            return;
        };
        let Some(row) = self.insert(number, None) else {
            return;
        };
        let request = self.received_request();
        if let Some(exchange) = self.exchanges.get_mut(row) {
            exchange.request = request;
        }
        self.hide_host(matches!(head.form, proto::Form::Absolute));
        self.connection.peer11 |= modern;
        self.read = if empty {
            after_request(head.close, connect)
        } else {
            Read::Body(Receiving {
                number,
                close: head.close,
                to_close: false,
                discard: false,
                after: ReceiveBoundary {
                    connect,
                    close_after: false,
                    explicit: false,
                },
            })
        };
        self.active();
        self.emit(Event::RequestHead { number });
        if empty {
            self.emit(Event::EndMessage {
                number,
                trailers: 0,
            });
        }
    }

    /// `Move.serverRejected`: a request the decoder refused. The error
    /// response waits its turn behind the earlier responses; nothing more
    /// is read.
    fn server_rejected(&mut self, error: proto::RequestError) {
        let reason = error_for(error);
        let status = error_status(reason);
        let method = self.decoder.request_head().method;
        let (asked, _, _) = method_facts(part(self.octets(), method.start, method.end));
        let info = Info {
            asked,
            close: true,
            received: true,
            work: Work::Waiting,
            upgrade: false,
            error: Some((reason, status)),
            traits: RequestTraits {
                modern: true,
                safe: false,
                idempotent: true,
            },
            expect: ExpectState {
                continue_due: false,
                sent100: false,
                expects: false,
            },
        };
        let request = self.received_request();
        if let Some(number) = self.rules.receive_request(info) {
            if let Some(row) = self.insert(number, None)
                && let Some(exchange) = self.exchanges.get_mut(row)
            {
                exchange.request = request;
            }
            self.emit(Event::RequestRejected {
                number,
                status,
                reason,
            });
        } else {
            self.overrun = true;
            self.rules.end_requests();
        }
        self.read = Read::Discard;
    }

    /// `Move.receiveData`: content of the message being read, in the cut
    /// that fits the application queue. What does not fit stays in the
    /// segment for the next call.
    fn receive_data(&mut self, rd: Receiving) -> bool {
        let Some(span) = self.carry else { return false };
        if self.server {
            self.rules.content(rd.number);
        }
        if rd.discard {
            self.carry = None;
            self.active();
            return true;
        }
        let most = self.config.user_octets;
        if self.user_octets >= most {
            return false;
        }
        let space = most - self.user_octets;
        let length = span.end.saturating_sub(span.start);
        let count = if length < space { length } else { space };
        let cut = span.start + count;
        let bytes = if let Some(held) = &self.segment {
            held.bytes.part(span.start, cut)
        } else {
            self.carry = None;
            return false;
        };
        self.carry = if cut < span.end {
            Some(Span {
                start: cut,
                end: span.end,
            })
        } else {
            None
        };
        self.active();
        self.emit(Event::Content {
            number: rd.number,
            bytes,
        });
        true
    }

    /// `Move.receiveEnd`: the body ended. Every trailer field is kept
    /// (`receiveEndSelected` is the choice to keep fewer).
    fn receive_end(&mut self, rd: Receiving) {
        self.active();
        let trailers = self.decoder.fields();
        self.finish_receive(rd, trailers);
    }

    /// `finishReceive`: the message is complete; what is read next.
    fn finish_receive(&mut self, rd: Receiving, trailers: usize) {
        let pending = self.rules.is_pending(rd.number);
        if self.server {
            self.rules.content_end(rd.number);
            self.read = if self.rules.stop_requests() {
                Read::Discard
            } else if rd.after.connect && !pending {
                Read::Head
            } else {
                after_request(rd.close, rd.after.connect)
            };
        } else {
            self.read = if rd.after.close_after {
                Read::Ended
            } else {
                Read::Head
            };
            self.history.last_complete_closed = rd.after.explicit;
        }
        if !rd.discard {
            self.emit(Event::EndMessage {
                number: rd.number,
                trailers,
            });
        }
        if !self.server & rd.after.close_after {
            self.close();
        }
    }

    /// `Move.bodyFailure`: the body cannot be read to its end.
    fn body_failure(&mut self, rd: Receiving, error: proto::RequestError) {
        let reason = if self.server {
            error_for(error)
        } else {
            Error::BrokenChunked
        };
        self.fail_body(rd, reason, error_status(reason));
    }

    /// `failBody`: a server owes the error response and reads no further;
    /// a client records the response incomplete and closes (RFC 9112 8).
    fn fail_body(&mut self, rd: Receiving, reason: Error, status: u16) {
        if self.server {
            self.rules.content_failed(rd.number, reason, status);
            self.read = Read::Discard;
            self.emit(Event::Error {
                number: rd.number,
                reason,
            });
        } else {
            if !matches!(reason, Error::Incomplete) {
                self.emit(Event::Error {
                    number: rd.number,
                    reason,
                });
            }
            self.emit(Event::Error {
                number: rd.number,
                reason: Error::Incomplete,
            });
            self.close();
        }
    }

    /// `Move.serverEof`: the client finished sending between requests. The
    /// requests already read are still answered (RFC 9112 9.6). Where the
    /// stream ends inside a head with no error, the spec's
    /// `serverPartialError` is the choice to answer 400; this engine does
    /// not.
    const fn server_eof(&mut self) {
        self.read = Read::Ended;
        self.connection.peer_ended = true;
        self.rules.end_requests();
    }

    /// `Move.bodyEof`: the stream ended inside a body with a known end.
    /// (`serverBodyEofWithoutError` is the choice to drop the request
    /// unanswered; this engine answers 400.)
    fn body_eof(&mut self, rd: Receiving) {
        self.fail_body(rd, Error::Incomplete, 400);
        self.read = Read::Ended;
        self.connection.peer_ended = true;
    }

    /// `Move.closeBodyEof`: a clean end of the stream completes a response
    /// whose body runs to the close (RFC 9112 6.3 item 8).
    fn close_body_eof(&mut self, rd: Receiving) {
        self.connection.peer_ended = true;
        self.read = Read::Ended;
        self.emit(Event::EndMessage {
            number: rd.number,
            trailers: 0,
        });
        self.close();
    }

    /// `Move.closeBodyBroken`: an end that is not clean leaves it
    /// incomplete (RFC 9112 8, 9.8).
    fn close_body_broken(&mut self, rd: Receiving) {
        self.connection.peer_ended = true;
        self.fail_body(rd, Error::Incomplete, 400);
    }

    /// `Move.discard`: after the closure barrier the peer's octets are
    /// read and dropped (RFC 9112 9.6).
    const fn discard(&mut self) {
        if let Some(held) = &mut self.segment {
            held.at = held.bytes.len();
        }
        self.carry = None;
        self.reading.again = false;
        self.active();
    }

    /// `Move.discardEof`.
    fn discard_eof(&mut self) {
        self.read = Read::Ended;
        self.connection.peer_ended = true;
        self.finish_closure(false);
    }

    /// `Move.pausedEof`.
    const fn paused_eof(&mut self) {
        self.read = Read::Ended;
        self.connection.peer_ended = true;
        self.rules.end_requests();
    }

    /// A response head arrived: which of the client's rules it is.
    fn response_head(&mut self) {
        let head = *self.decoder.response_head();
        let Some(exchange) = self.rules.oldest() else {
            return;
        };
        let status = head.status;
        let modern = head.version.at_least_11();
        // RFC 9112 6.1 (`faultyReuse`): Transfer-Encoding in HTTP/1.0.
        let faulty = head.transfer_encoding && (head.version.minor == 0);
        if status == 101 {
            let offered = exchange.upgrade & head.connection_upgrade & head.upgrade;
            if offered & self.selects_offered() {
                self.client_upgrade();
            } else {
                self.client_invalid_upgrade();
            }
            return;
        }
        if matches!(status, 100..=199) {
            // RFC 9112 9.3: no further requests after an HTTP/1.0 response
            // without "keep-alive"; the connection stays open for the
            // final response (RFC 9110 15.2).
            self.client_interim(status, modern, head.connection_close, faulty, head.after);
            return;
        }
        if matches!(head.kind, BodyKind::Tunnel) {
            self.client_tunnel(status);
            return;
        }
        let closes = matches!(head.after, After::Close) | head.connection_close | faulty;
        self.client_final(
            exchange,
            status,
            head.kind,
            modern,
            closes,
            head.connection_close,
        );
    }

    /// `Move.clientInterim` (`receiveInterim`): an informational response
    /// to the oldest request. A 100 releases the wait for it.
    fn client_interim(
        &mut self,
        status: u16,
        modern: bool,
        close: bool,
        faulty: bool,
        after: After,
    ) {
        let ends = matches!(after, After::Close);
        let number = self.rules.first();
        if status == 100
            && let Write::Body(w) = self.write
            && w.number == number
        {
            self.write = Write::Body(Sending { waiting: None, ..w });
            self.emit(Event::BodyMayProceed { number });
        }
        self.active();
        self.connection.peer11 |= modern;
        self.rules.interim_received(close | ends | faulty);
        self.emit(Event::Interim {
            number,
            status,
            effective: effective_status(status),
        });
        if faulty | close {
            self.history.last_complete_closed = close;
            self.emit(Event::Error {
                number,
                reason: Error::Incomplete,
            });
            self.close();
        }
    }

    /// `Move.clientFinal` (`receiveResponse`): the final response to the
    /// oldest request starts.
    fn client_final(
        &mut self,
        exchange: Info,
        status: u16,
        kind: BodyKind,
        modern: bool,
        closes: bool,
        explicit: bool,
    ) {
        let number = self.rules.first();
        let to_close = matches!(kind, BodyKind::UntilClose);
        let cl = exchange.close | closes | to_close;
        self.rules.final_received(cl);
        self.drop_oldest();
        self.connection.peer11 |= modern;
        self.active();
        if cl {
            self.stop_body();
        }
        self.emit(Event::ResponseHead {
            number,
            status,
            effective: effective_status(status),
        });
        if (status == 417) & exchange.expect.expects {
            self.emit(Event::RepeatWithoutExpect { number });
        }
        let rd = Receiving {
            number,
            close: false,
            to_close,
            discard: false,
            after: ReceiveBoundary {
                connect: false,
                close_after: cl,
                explicit,
            },
        };
        if empty_body(kind) {
            self.finish_receive(rd, 0);
        } else {
            self.read = Read::Body(rd);
        }
    }

    /// `stopBody`: the server closes after its response, so the request
    /// body stops (RFC 9112 9.5).
    fn stop_body(&mut self) {
        self.cancel_requests();
        if let Write::Body(w) = self.write {
            self.write = Write::Ended;
            self.send(Wire::Finish);
            self.emit(Event::StoppedBody { number: w.number });
        }
    }

    /// `Move.clientUpgrade` (`acceptUpgrade`): a 101 that selects only
    /// protocols the request offered. The hand-over waits for the request
    /// body to be sent (RFC 9110 7.8).
    fn client_upgrade(&mut self) {
        let number = self.rules.first();
        self.rules.switched();
        self.drop_oldest();
        self.emit(Event::Interim {
            number,
            status: 101,
            effective: 101,
        });
        self.read = Read::Paused;
        let hand = Handoff {
            number,
            tunnel: false,
        };
        if matches!(self.write, Write::Ready) {
            self.hand_over(hand);
        } else {
            self.pending_handoff = Some(hand);
        }
    }

    /// `Move.clientInvalidUpgrade`: a 101 the request did not ask for.
    fn client_invalid_upgrade(&mut self) {
        self.emit(Event::Error {
            number: self.rules.first(),
            reason: Error::InvalidSwitch,
        });
        self.close();
    }

    /// `Move.clientTunnel`: a 2xx to CONNECT. Everything after the head
    /// belongs to the tunnel (RFC 9110 9.3.6).
    fn client_tunnel(&mut self, status: u16) {
        let number = self.rules.first();
        self.rules.switched();
        self.drop_oldest();
        self.read = Read::Paused;
        self.emit(Event::ResponseHead {
            number,
            status,
            effective: status,
        });
        self.hand_over(Handoff {
            number,
            tunnel: true,
        });
    }

    /// `Move.clientRejected`: a response the client drops and closes on
    /// (RFC 9112 6.3 item 5).
    fn client_rejected(&mut self, framing: Option<proto::FramingError>) {
        if self.rules.pending() != 0 {
            self.emit(Event::Error {
                number: self.rules.first(),
                reason: response_error(framing),
            });
        }
        self.close();
    }

    /// `Move.clientEof`: the server closed between responses. Every
    /// request still waiting is incomplete (RFC 9112 8, 9.3.1).
    fn client_eof(&mut self) {
        self.connection.peer_ended = true;
        let mut number = self.rules.first();
        let mut left = self.rules.pending();
        while left != 0 {
            self.emit(Event::Error {
                number,
                reason: Error::Incomplete,
            });
            number = number.wrapping_add(1);
            left -= 1;
        }
        self.close();
    }

    /// `Move.extra`: octets with no request outstanding are no response
    /// (RFC 9112 6.3, 9.2). They are not shown to the application.
    fn extra(&mut self) {
        self.close();
    }

    // ---- From above ----

    /// Octets to provide in `room` for the next [`Command::Response`],
    /// including the final empty line and any Connection line the engine
    /// adds. Pass the same arguments to the command before advancing the
    /// connection. Include Date in `head` when required. This call counts
    /// the supplied fields without reading the clock.
    ///
    /// Returns `None` for too many or missing field lines or a length that
    /// does not fit in `usize`. The encoder still checks the response when
    /// the command is taken.
    #[must_use]
    pub fn response_length(
        &self,
        head: &H,
        version: Version,
        status: u16,
        reason: Span,
        kind: BodyKind,
        drain: bool,
    ) -> Option<usize> {
        let octets = head.octets();
        let reason = part(octets, reason.start, reason.end);
        let facts = facts_of(head);
        let extra = match self.rules.oldest() {
            Some(exchange)
                if status >= 200
                    && !(matches!(exchange.asked, Asked::Connect) && status <= 299)
                    && !facts.connection.close
                    && closes_response(exchange, facts, kind, version, drain) =>
            {
                b"Connection: close\r\n".len()
            }
            _ => 0,
        };
        let lines = LINES.saturating_sub(usize::from(extra != 0));
        let prefix = b"HTTP/1.1 000 \r\n"
            .len()
            .saturating_add(reason.len())
            .saturating_add(extra);
        let Some(fields) = fields_room(head, lines) else {
            return None;
        };
        prefix.checked_add(fields)
    }

    /// Whether an outgoing command needs a larger buffer before it can run.
    pub(crate) fn short_room(&self, command: &Command<B, H>) -> Option<usize> {
        if !self.connection.live {
            return None;
        }
        let (room, needed) = match command {
            Command::Request {
                head,
                method,
                target,
                room,
                ..
            } => {
                let octets = head.octets();
                let method = part(octets, method.start, method.end);
                let target = part(octets, target.start, target.end);
                let prefix = b"  HTTP/1.1\r\n"
                    .len()
                    .saturating_add(method.len())
                    .saturating_add(target.len());
                let Some(fields) = fields_room(head, LINES) else {
                    return None;
                };
                (room, prefix.checked_add(fields))
            }
            Command::Response {
                head,
                status,
                reason,
                room,
                kind,
                version,
                drain,
                ..
            } => (
                room,
                self.response_length(head, *version, *status, *reason, *kind, *drain),
            ),
            Command::FinishWith { trailers, room } => {
                let Some(fields) = fields_room(trailers, LINES) else {
                    return None;
                };
                (room, b"0\r\n".len().checked_add(fields))
            }
            _ => return None,
        };
        let Some(needed) = needed else {
            return None;
        };
        if room.as_ref().len() < needed {
            Some(needed)
        } else {
            None
        }
    }

    /// Carries out a command, or queues why not.
    pub(crate) fn command(&mut self, command: Command<B, H>) {
        if !self.connection.live {
            self.emit(Event::Refused {
                reason: Refusal::Closed,
            });
            return;
        }
        let done = match command {
            Command::Request {
                head,
                context,
                method,
                target,
                version,
                room,
                kind,
                wait,
            } => self.client_request(
                head,
                RequestLine {
                    method,
                    target,
                    version,
                },
                room,
                kind,
                wait,
                context,
            ),
            Command::Response {
                head,
                context,
                version,
                status,
                reason,
                room,
                kind,
                drain,
            } => self.respond(
                &head,
                ResponseMessage {
                    version,
                    status,
                    reason,
                    kind,
                    context,
                },
                room,
                drain,
            ),
            Command::Content(bytes) => self.send_data(bytes),
            Command::Finish => match self.write {
                Write::Body(w) if w.close.to_close => self.send_close_delimited_end(),
                _ => self.send_end(None),
            },
            Command::FinishWith { trailers, room } => self.send_end(Some((trailers, room))),
            Command::Process(number) => self.process(number),
            Command::Processed(number) => self.processed(number),
            Command::Close => self.application_close(),
        };
        if !done {
            self.encoder.cancel_pending();
            self.emit(Event::Refused {
                reason: Refusal::Invalid,
            });
        }
    }

    /// `Move.clientRequest` (`CanSendRequest`, `beginRequest`): a request,
    /// after every request already sent. Automatic retries on a new
    /// connection come this way too (`clientRetry`); the owner keeps the
    /// record of what it retries.
    fn client_request(
        &mut self,
        head: H,
        line: RequestLine,
        room: B,
        kind: BodyKind,
        wait: bool,
        context: RequestContext,
    ) -> bool {
        if self.server | !matches!(self.write, Write::Ready) {
            return false;
        }
        if !matches!(self.read, Read::Head | Read::Body(_)) {
            return false;
        }
        // RFC 9112 9.3, 9.3.2, 9.6 (`CanSendRequest`, `CanPipeline`).
        if !self.rules.request_allowed() {
            return false;
        }
        if matches!(
            kind,
            BodyKind::Tunnel | BodyKind::Switched | BodyKind::UntilClose
        ) {
            return false;
        }
        let facts = facts_of(&head);
        let empty = empty_body(kind);
        if (wait && !facts.expects) || (facts.expects && empty) {
            return false;
        }
        if facts.coded && !(self.config.peer_known_11 | self.connection.peer11) {
            return false;
        }
        let Some((bytes, asked, traits)) =
            self.encode_request(&head, line, room, kind, wait, context)
        else {
            return false;
        };
        let piped = (self.rules.pending() != 0) | matches!(self.read, Read::Body(_));
        let info = Info {
            asked,
            close: facts.connection.close,
            received: empty,
            work: Work::Waiting,
            upgrade: facts.connection.upgrade,
            error: None,
            traits,
            expect: ExpectState {
                continue_due: false,
                sent100: false,
                expects: facts.expects,
            },
        };
        let kept = if facts.connection.upgrade {
            Some(head)
        } else {
            None
        };
        let Some(number) = self.rules.send_request(info) else {
            self.overrun = true;
            return false;
        };
        if self.insert(number, kept).is_none() {
            return false;
        }
        self.history.pipelined |= piped;
        self.active();
        if !empty {
            self.start_request_body(number, kind, wait, facts.expects);
        }
        self.send(Wire::Octets {
            bytes: Octets::Range(bytes),
            content: false,
        });
        true
    }

    /// Open the sender body state after admitting a request with content.
    const fn start_request_body(&mut self, number: u64, kind: BodyKind, wait: bool, expects: bool) {
        let waiting = if wait {
            later(self.now, self.config.continue_wait)
        } else {
            None
        };
        self.write = Write::Body(Sending {
            number,
            left: match kind {
                BodyKind::Length(length) => Some(length),
                _ => None,
            },
            waiting,
            content_allowed: true,
            expects,
            sent: false,
            close: SendClose {
                to_close: false,
                closing: false,
            },
        });
    }

    /// Encodes a request head before its exchange is entered into the table.
    fn encode_request(
        &mut self,
        head: &H,
        line: RequestLine,
        mut room: B,
        kind: BodyKind,
        wait: bool,
        context: RequestContext,
    ) -> Option<(Piece<B>, Asked, RequestTraits)> {
        let RequestLine {
            method,
            target,
            version,
        } = line;
        let octets = head.octets();
        let name = part(octets, method.start, method.end);
        let (asked, safe, idempotent) = method_facts(name);
        let traits = RequestTraits {
            modern: version.at_least_11(),
            safe,
            idempotent,
        };
        let out = room.as_mut();
        let started =
            self.encoder
                .request_line(out, name, part(octets, target.start, target.end), version);
        let written = match started {
            Ok(()) => write_fields(&mut self.encoder, out, head),
            Err(_) => false,
        };
        if !written {
            return None;
        }
        let Ok(length) = self.encoder.head(
            out,
            proto::SendContext::Request(proto::ClientSendCtx {
                target_uri: part(octets, context.target_uri.start, context.target_uri.end),
                peer_is_11: self.config.peer_known_11 | self.connection.peer11,
                to_proxy: context.to_proxy,
                server_wide: context.server_wide,
                persistent: true,
                waits_for_100: wait,
                server_rejected_higher_version: context.server_rejected_higher_version,
            }),
            kind,
        ) else {
            return None;
        };
        let mut bytes = Piece::new(room);
        bytes.truncate(length);
        Some((bytes, asked, traits))
    }

    /// A response command: which of the server's rules it is.
    fn respond(&mut self, head: &H, response: ResponseMessage, room: B, drain: bool) -> bool {
        let status = response.status;
        if !self.server | !matches!(self.write, Write::Ready) {
            return false;
        }
        let Some(exchange) = self.rules.oldest() else {
            return false;
        };
        let facts = facts_of(head);
        if status == 101 {
            return self.server_upgrade(facts, head, response, room);
        }
        if matches!(status, 100..=199) {
            return self.server_interim(exchange, facts, head, response, room);
        }
        let success = matches!(status, 200..=299);
        if matches!(exchange.asked, Asked::Connect) & success {
            return self.server_tunnel(head, response, room);
        }
        self.server_final(exchange, facts, head, response, room, drain)
    }

    /// Writes a response head into `room` through the encoder and gives
    /// the octets to send. `close` adds the "close" connection option
    /// (`withClose`; RFC 9112 9.6).
    fn encode_response(
        &mut self,
        head: &H,
        response: ResponseMessage,
        mut room: B,
        closes: bool,
    ) -> Option<Octets<B>> {
        let reason = response.reason;
        let octets = head.octets();
        let out = room.as_mut();
        let started = self.encoder.status_line(
            out,
            response.version,
            response.status,
            part(octets, reason.start, reason.end),
        );
        let lines = match started {
            Ok(()) => write_fields(&mut self.encoder, out, head),
            Err(_) => false,
        };
        if !lines {
            return None;
        }
        if closes & !facts_of(head).connection.close {
            let Ok(()) = self.encoder.field(out, b"Connection", b"close") else {
                return None;
            };
        }
        let Some(request) = self.exchanges.get(self.oldest) else {
            return None;
        };
        let Some(exchange) = self.rules.oldest() else {
            return None;
        };
        let date = self.date();
        let ctx = response_context(
            &request.request,
            head.octets(),
            response.context,
            &date,
            closes,
            exchange.received,
        );
        let Ok(length) = self
            .encoder
            .head(out, proto::SendContext::Response(ctx), response.kind)
        else {
            return None;
        };
        let mut bytes = Piece::new(room);
        bytes.truncate(length);
        Some(Octets::Range(bytes))
    }

    /// `Move.serverInterim`: an informational response to the oldest
    /// request, never to an HTTP/1.0 client (RFC 9110 15.2).
    fn server_interim(
        &mut self,
        exchange: Info,
        facts: Facts,
        head: &H,
        response: ResponseMessage,
        room: B,
    ) -> bool {
        if !matches!(response.kind, BodyKind::None) {
            return false;
        }
        if !self.rules.interim_allowed(facts.connection.close) {
            return false;
        }
        let Some(bytes) = self.encode_response(head, response, room, facts.connection.close) else {
            return false;
        };
        // RFC 9110 10.1.1: the 100 a request waits for is immediate, so
        // it goes before any other interim response.
        if exchange.expect.continue_due & (response.status != 100) {
            self.continue_now(exchange);
        }
        self.rules
            .interim_sent(response.status, facts.connection.close);
        self.active();
        self.send(Wire::Octets {
            bytes,
            content: false,
        });
        if facts.connection.close {
            self.half_close();
            self.finish_closure(false);
        }
        true
    }

    /// `Move.serverFinal` (`startResponse`): the final response to the
    /// oldest request. An early response either keeps reading the request
    /// (`drain`) or closes after itself (RFC 9112 9.3).
    fn server_final(
        &mut self,
        exchange: Info,
        facts: Facts,
        head: &H,
        response: ResponseMessage,
        room: B,
        drain: bool,
    ) -> bool {
        let status = response.status;
        let kind = response.kind;
        if matches!(kind, BodyKind::Tunnel | BodyKind::Switched) {
            return false;
        }
        // RFC 9110 15.3.6: a 205 cannot carry content. Starting a
        // nonzero fixed-length body would leave no valid way to finish it.
        if status == 205
            && let BodyKind::Length(length) = kind
            && length != 0
        {
            return false;
        }
        let cl = closes_response(exchange, facts, kind, response.version, drain);
        if !self.rules.final_allowed(cl) {
            return false;
        }
        let Some(bytes) = self.encode_response(head, response, room, cl) else {
            return false;
        };
        let number = self.rules.first();
        self.rules.final_sent(cl);
        self.resume_after_connect(matches!(exchange.asked, Asked::Connect));
        self.drop_oldest();
        self.start_response(number, cl, kind, status != 205, bytes);
        true
    }

    /// `startResponse`: a response that closes stops later processing as
    /// soon as its head is queued (RFC 9112 9.6).
    fn start_response(
        &mut self,
        number: u64,
        cl: bool,
        kind: BodyKind,
        content_allowed: bool,
        bytes: Octets<B>,
    ) {
        self.active();
        if cl {
            self.read = Read::Discard;
        }
        self.send(Wire::Octets {
            bytes,
            content: false,
        });
        if empty_body(kind) {
            if cl {
                self.half_close();
                self.finish_closure(false);
            }
            return;
        }
        self.write = Write::Body(Sending {
            number,
            left: match kind {
                BodyKind::Length(length) => Some(length),
                _ => None,
            },
            waiting: None,
            content_allowed,
            expects: false,
            sent: false,
            close: SendClose {
                to_close: matches!(kind, BodyKind::UntilClose),
                closing: cl,
            },
        });
    }

    /// `resumeAfterConnect`: a CONNECT that gets no tunnel goes back to
    /// HTTP once it is answered.
    const fn resume_after_connect(&mut self, connect: bool) {
        if connect & matches!(self.read, Read::Paused) {
            self.read = if self.rules.stop_requests() {
                Read::Discard
            } else {
                Read::Head
            };
        }
    }

    /// `Move.serverUpgrade` (`UpgradeAllowed`): a 101 to a request that
    /// offered an upgrade, after the 100 it asked for (RFC 9110 7.8). That
    /// the selected protocols honor the request is the application's;
    /// the engine checks them against the retained offer.
    fn server_upgrade(
        &mut self,
        facts: Facts,
        head: &H,
        response: ResponseMessage,
        room: B,
    ) -> bool {
        let asked_for = facts.connection.upgrade & facts.protocols;
        if !asked_for | !matches!(response.kind, BodyKind::Switched) {
            return false;
        }
        if !self.response_selects_offered(head) {
            return false;
        }
        if !self.rules.upgrade_allowed() {
            return false;
        }
        let Some(bytes) = self.encode_response(head, response, room, false) else {
            return false;
        };
        let number = self.rules.first();
        self.rules.switched();
        self.drop_oldest();
        self.send(Wire::Octets {
            bytes,
            content: false,
        });
        self.hand_over(Handoff {
            number,
            tunnel: false,
        });
        true
    }

    /// `Move.serverTunnel`: a 2xx to CONNECT (RFC 9110 9.3.6).
    fn server_tunnel(&mut self, head: &H, response: ResponseMessage, room: B) -> bool {
        if !matches!(response.kind, BodyKind::Tunnel) | !self.rules.tunnel_allowed() {
            return false;
        }
        let Some(bytes) = self.encode_response(head, response, room, false) else {
            return false;
        };
        let number = self.rules.first();
        self.rules.switched();
        self.drop_oldest();
        self.send(Wire::Octets {
            bytes,
            content: false,
        });
        self.hand_over(Handoff {
            number,
            tunnel: true,
        });
        true
    }

    /// `Move.sendData` (`sendContent`): content of the message being
    /// sent. The last octet of a body of a known length completes it.
    fn send_data(&mut self, bytes: Octets<B>) -> bool {
        let Write::Body(w) = self.write else {
            return false;
        };
        let length = bytes.len();
        if !w.content_allowed || (length == 0) || (length > self.config.piece) {
            return false;
        }
        let left = match w.left {
            Some(left) => {
                if (length as u64) > left {
                    return false;
                }
                Some(left - length as u64)
            }
            None => None,
        };
        let mut before = Short::new();
        let Ok(prefix) = self.encoder.content(length, before.room()) else {
            return false;
        };
        if prefix != 0 {
            before.keep(prefix);
            self.send(Wire::Octets {
                bytes: Octets::Short(before),
                content: false,
            });
        }
        self.send(Wire::Octets {
            bytes,
            content: true,
        });
        self.wire_octets += length;
        let mut after = Short::new();
        if let Ok(suffix) = self.encoder.content_end(after.room())
            && suffix != 0
        {
            after.keep(suffix);
            self.send(Wire::Octets {
                bytes: Octets::Short(after),
                content: false,
            });
        }
        let next = Sending {
            left,
            waiting: None,
            sent: true,
            ..w
        };
        self.active();
        self.write = Write::Body(next);
        if matches!(left, Some(0)) {
            let mut end = Short::new();
            let finished = self.encoder.finish(end.room()).is_ok();
            self.overrun |= !finished;
            self.finish_sending(next);
        }
        true
    }

    /// `Move.sendEnd`: the chunked body being sent is complete, with its
    /// trailer fields if any. A client that sent Expect: 100-continue has
    /// sent some content (RFC 9110 10.1.1).
    fn send_end(&mut self, trailers: Option<(H, B)>) -> bool {
        let Write::Body(w) = self.write else {
            return false;
        };
        if w.left.is_some() | w.close.to_close {
            return false;
        }
        if !self.server && w.expects && !w.sent {
            return false;
        }
        let bytes = match trailers {
            None => {
                let mut end = Short::new();
                let Ok(length) = self.encoder.finish(end.room()) else {
                    return false;
                };
                end.keep(length);
                Octets::Short(end)
            }
            Some((trailer, mut room)) => {
                let out = room.as_mut();
                let written = match self.encoder.last_chunk(out) {
                    Ok(()) => write_fields(&mut self.encoder, out, &trailer),
                    Err(_) => return false,
                };
                if !written {
                    return false;
                }
                let Ok(length) = self.encoder.finish(out) else {
                    return false;
                };
                let mut range = Piece::new(room);
                range.truncate(length);
                Octets::Range(range)
            }
        };
        self.send(Wire::Octets {
            bytes,
            content: false,
        });
        self.finish_sending(w);
        true
    }

    /// `finishSending`: the message is sent. An announced close starts; a
    /// client's waiting hand-over completes.
    fn finish_sending(&mut self, w: Sending) {
        self.active();
        if !self.server {
            self.rules.request_sent(w.number);
        }
        if w.close.closing {
            self.half_close();
            self.finish_closure(false);
            return;
        }
        self.write = Write::Ready;
        if let Some(hand) = self.pending_handoff.take() {
            self.hand_over(hand);
        }
    }

    /// `Move.sendCloseDelimitedEnd`: closing ends a response whose body
    /// runs to the close (RFC 9112 6.3 item 8).
    fn send_close_delimited_end(&mut self) -> bool {
        if !self.server {
            return false;
        }
        self.half_close();
        self.finish_closure(false);
        true
    }

    /// `Move.process` (`CanProcess`): the server starts on a request.
    /// Requests overlap only when all of them are safe (RFC 9112 9.3.2).
    const fn process(&mut self, number: u64) -> bool {
        if !self.server {
            return false;
        }
        self.rules.process(number)
    }

    /// `Move.processed`.
    const fn processed(&mut self, number: u64) -> bool {
        if !self.server {
            return false;
        }
        self.rules.processed(number)
    }

    /// `Move.applicationClose`: the application closes. A server first
    /// answers the errors it owes (RFC 9112 3.2, 6.3).
    fn application_close(&mut self) -> bool {
        if !self.may_close_locally() {
            return false;
        }
        self.stop();
        true
    }

    /// Stops writing, or closes when that is done and the peer still has
    /// not: a side that waited for it may close (RFC 9112 9.6).
    fn stop(&mut self) {
        let waited = matches!(self.write, Write::Ended);
        self.abandon_response();
        self.half_close();
        self.finish_closure(waited);
    }

    /// The date now, if the clock gives one that a Date field may hold.
    fn date(&self) -> Option<[u8; 29]> {
        match self.clock.date(Time::from_micros(self.now)) {
            Some(date) if proto::imf_fixdate(&date) => Some(date),
            _ => None,
        }
    }

    // ---- The engine's own work (`Input.drive`, `tick`) ----

    /// The piece of the engine's own work that is enabled and has room,
    /// if there is one.
    const fn own_work(&self) -> Option<Own> {
        if self.room(RULE_EVENTS, RULE_WRITES) {
            if let Write::Body(w) = self.write
                && let Some(deadline) = w.waiting
                && deadline <= self.now
            {
                return Some(Own::Tick);
            }
            if self.server & matches!(self.write, Write::Ready) {
                match self.rules.owed() {
                    Owed::Error => return Some(Own::SendError),
                    Owed::Continue => return Some(Own::ContinueNow),
                    Owed::Idle => {
                        if self.connection.peer_ended | matches!(self.read, Read::Discard) {
                            return Some(Own::FinishServer);
                        }
                    }
                    Owed::Nothing => {}
                }
            }
        }
        if self.timed_out() {
            Some(Own::Timeout)
        } else {
            None
        }
    }

    /// One piece of work that needs no input, when one is enabled.
    fn drive(&mut self) -> bool {
        let Some(work) = self.own_work() else {
            return false;
        };
        match work {
            Own::Tick => self.tick(),
            Own::SendError => {
                if let Some(exchange) = self.rules.oldest() {
                    self.send_error(exchange);
                }
            }
            Own::ContinueNow => {
                if let Some(exchange) = self.rules.oldest() {
                    self.continue_now(exchange);
                }
            }
            Own::FinishServer => self.finish_server(),
            Own::Timeout => self.stop(),
        }
        true
    }

    /// `tick`: the wait for 100 is over (RFC 9110 10.1.1).
    fn tick(&mut self) {
        if let Write::Body(w) = self.write {
            self.write = Write::Body(Sending { waiting: None, ..w });
            self.emit(Event::BodyMayProceed { number: w.number });
        }
    }

    /// `Move.continueNow` (`sendContinue`): 100 for a request that waits
    /// for it, without waiting for the application (RFC 9110 10.1.1).
    fn continue_now(&mut self, exchange: Info) {
        self.rules.interim_sent(100, false);
        let Some(request) = self.exchanges.get(self.oldest) else {
            return;
        };
        let date = self.date();
        let ctx = response_context(
            &request.request,
            &[],
            automatic_context(),
            &date,
            false,
            exchange.received,
        );
        let mut head = Short::new();
        let out = head.room();
        let Ok(()) = self.encoder.status_line(out, Version::HTTP_11, 100, &[]) else {
            self.overrun = true;
            return;
        };
        let Ok(length) = self
            .encoder
            .head(out, proto::SendContext::Response(ctx), BodyKind::None)
        else {
            self.overrun = true;
            return;
        };
        if length == 0 {
            self.overrun = true;
            return;
        }
        head.keep(length);
        self.active();
        self.send(Wire::Octets {
            bytes: Octets::Short(head),
            content: false,
        });
    }

    /// `Move.sendError`: the response to a request the decoder refused,
    /// in its turn: no content, and the connection closes after it (RFC
    /// 9112 3.2, 6.3). Date comes from the connection's UTC service
    /// (RFC 9110 6.6.1), including when the application never saw a head.
    fn send_error(&mut self, exchange: Info) {
        let Some((_, status)) = exchange.error else {
            return;
        };
        let kind = if matches!(exchange.asked, Asked::Head) {
            BodyKind::None
        } else {
            BodyKind::Length(0)
        };
        let Some(request) = self.exchanges.get(self.oldest) else {
            return;
        };
        let date = self.date();
        let Some((prefix, head)) = error_head(
            &mut self.encoder,
            &request.request,
            date,
            exchange.received,
            status,
            kind,
        ) else {
            // Retrying the same mandatory fields cannot repair the
            // response. Close behind any replies already queued.
            self.overrun = true;
            self.close();
            return;
        };
        if !prefix.is_empty() {
            self.send(Wire::Octets {
                bytes: Octets::Short(prefix),
                content: false,
            });
        }
        let number = self.rules.first();
        self.rules.final_sent(true);
        self.resume_after_connect(matches!(exchange.asked, Asked::Connect));
        self.drop_oldest();
        self.start_response(number, true, kind, true, Octets::Short(head));
    }

    /// `Move.finishServer`: every request is answered and the client
    /// sends no more.
    fn finish_server(&mut self) {
        self.half_close();
        self.finish_closure(false);
    }

    /// Recovery and Closed need two places. Only an unfinished
    /// message can add an abandonment notice before them.
    const fn stop_events(&self) -> usize {
        if matches!(self.read, Read::Body(_)) {
            RULE_EVENTS
        } else {
            2
        }
    }

    /// A stop queues one control, or two when both halves can close now.
    const fn stop_writes(&self) -> usize {
        if self.connection.peer_ended && !matches!(self.write, Write::Ended) {
            2
        } else {
            1
        }
    }

    /// The idle deadline while free to close. A server with nothing to
    /// write pauses this deadline while it waits for its application.
    const fn idle_deadline(&self) -> Option<u64> {
        let Some(duration) = self.config.idle_timeout else {
            return None;
        };
        if !self.room(self.stop_events(), self.stop_writes()) {
            return None;
        }
        // A ready error goes first in own_work. An error behind a stalled
        // response cannot suspend the deadline for that response or the
        // wait for the peer to close after we have finished writing.
        if self.server && self.front.is_none() {
            let waiting = match self.write {
                Write::Ended => false,
                Write::Body(_) => true,
                Write::Ready => {
                    !self.rules.may_close()
                        || matches!(self.rules.oldest(), Some(request) if request.received)
                }
            };
            if waiting {
                return None;
            }
        }
        later(self.last_activity, duration)
    }

    /// `Move.timeout`: idle for the configured time (RFC 9112 9.5).
    const fn timed_out(&self) -> bool {
        matches!(self.idle_deadline(), Some(due) if due <= self.now)
    }

    /// `Move.transportFailed`: the connection is lost. Nothing queued can
    /// be written any more.
    fn transport_failed(&mut self) {
        self.abandon_response();
        self.read = Read::Ended;
        let mut left = self.wire.len();
        while left != 0 {
            let _ = self.wire.pop();
            left -= 1;
        }
        self.front = None;
        self.wire_octets = 0;
        self.reading.settled = true;
        self.close();
    }

    // ---- The answers a stack asks for without stepping ----

    /// When to call `step` without new input, on the clock passed to `new`.
    /// Zero means work is ready now. Otherwise this is the earlier of the
    /// idle deadline and the end of the wait for 100 Continue, counting
    /// only rules with room to run. `None` means no timer needs a step.
    /// Check again after giving or taking an item, which can free room.
    pub const fn wake(&self) -> Option<Time> {
        if self.enabled() {
            return Some(Time::ZERO);
        }
        if !self.connection.live {
            return None;
        }
        let waiting = match self.write {
            Write::Body(w) if self.room(RULE_EVENTS, RULE_WRITES) => w.waiting,
            _ => None,
        };
        let idle = self.idle_deadline();
        match (waiting, idle) {
            (Some(a), Some(b)) => Some(Time::from_micros(if a <= b { a } else { b })),
            (Some(a), None) => Some(Time::from_micros(a)),
            (None, Some(b)) => Some(Time::from_micros(b)),
            (None, None) => None,
        }
    }

    /// Whether `take_below` may be called now: the owned segment slot is
    /// free.
    pub const fn room_below(&self) -> bool {
        !self.handed & self.segment.is_none()
    }

    /// Whether `take_above` has room. Live HTTP needs six free places in
    /// each queue. With three to five free it returns `Busy`. A six-place
    /// queue must be empty. A content piece must also fit and a client
    /// ready to start a request needs a free exchange. After HTTP ends,
    /// one event place suffices to report the refusal.
    pub const fn room_above(&self) -> bool {
        self.takes_command()
    }

    /// Whether `give_above` gives the application an event now.
    pub const fn holds_up(&self) -> bool {
        !self.user.is_empty()
    }

    /// Whether `give_below` gives the stream a command now.
    pub const fn holds_down(&self) -> bool {
        self.front.is_some()
    }

    /// Transfer the next range, cutting it without copying to the joint
    /// segment limit. Controls remain ordered after all preceding bytes.
    pub(crate) fn give_down(&mut self) -> Option<StreamCommand<B>> {
        match self.front.take() {
            Some(Wire::Octets { bytes, content }) => {
                let length = bytes.len();
                let count = length.min(self.config.stream_segment);
                if content {
                    self.wire_octets -= count;
                }
                let span = if count < length {
                    let first = bytes.part(0, count);
                    self.front = Some(Wire::Octets {
                        bytes: bytes.part(count, length),
                        content,
                    });
                    first
                } else {
                    self.front = self.wire.pop();
                    bytes
                };
                if self.server {
                    self.active();
                }
                Some(StreamCommand::Write { span })
            }
            Some(Wire::Finish) => {
                self.front = self.wire.pop();
                Some(StreamCommand::FinishWrite)
            }
            Some(Wire::Close) => {
                self.front = self.wire.pop();
                Some(StreamCommand::Close)
            }
            None => None,
        }
    }
}

/// The engine's own work (`Input.drive`, `Input.tick`).
#[derive(Clone, Copy)]
enum Own {
    Tick,
    SendError,
    ContinueNow,
    FinishServer,
    Timeout,
}
