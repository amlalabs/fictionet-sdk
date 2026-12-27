//! Local HEADERS (`sendHeaders`, RFC 9113 sections 5.1, 6.2 and 8.1): the
//! spec's `SendHeaders` on the field list's `classify`, then `FrameError`
//! and `AcceptFrame` for the HEADERS frame sent, then the budget test of
//! `admitted` (`localReady` and `fits`).

use crate::fields::{self, Classified, Declared, Site};
use crate::streams::{Phase, Place, State, Stream};
use crate::{Event, FieldLengths, Http2, MAX_WINDOW, Transmission};

/// The frame a local HEADERS call sends: HEADERS, with END_STREAM or not,
/// or an interim response head with its status (RFC 9113 section 8.1),
/// which never ends the stream.
#[derive(Clone, Copy)]
enum Sent {
    Headers(bool),
    Interim(u32),
}

/// What the call stores in its stream's record beyond the frame's own
/// effects (`SendHeaders`: `send` and the request's `Put`).
#[derive(Clone, Copy)]
enum Head {
    /// An interim response or trailers: nothing.
    Frame,
    /// A request: the content-length sent, and the method.
    Request {
        declared: Declared,
        head: bool,
        connect: bool,
    },
    /// A final response: the content-length sent, whether the response has
    /// no content (RFC 9110 sections 6.4.1 and 9.3.2), and whether it opens
    /// a tunnel (RFC 9113 section 8.5).
    Response {
        declared: Declared,
        empty: bool,
        tunnel: bool,
    },
}

/// RFC 9113 sections 5.1 and 8.1 (`HeadersTransition` on a sent frame,
/// with `Finish`): the state after the frame, if it may be sent.
fn headers_transition(state: State, last: bool) -> Option<State> {
    match state {
        State::Idle | State::Opened => {
            if last {
                Some(State::HalfClosedLocal)
            } else {
                Some(State::Opened)
            }
        }
        State::ReservedLocal | State::HalfClosedRemote => {
            if last {
                Some(State::Closed)
            } else {
                Some(State::HalfClosedRemote)
            }
        }
        _ => None,
    }
}

/// RFC 9113 section 8.1 (`SequenceAllowed`): an interim head only before
/// the final head; HEADERS first, or as trailers that end the message.
fn sequence_allowed(phase: Phase, sent: Sent) -> bool {
    match sent {
        Sent::Interim(_) => phase.initial(),
        Sent::Headers(last) => phase.initial() | (matches!(phase, Phase::Body) & last),
    }
}

/// RFC 9113 section 8.1.1 (`Length declared sent 0 last`): no more content
/// follows, so a message that ends must have sent all it declared. A
/// 64-bit count is below any length at or past 2^64 (`Beyond`).
fn length_ok(declared: Declared, sent: u64, last: bool) -> bool {
    match declared {
        Declared::Exactly(n) => (sent <= n) & (!last | (sent == n)),
        Declared::Beyond => !last,
        Declared::Absent => true,
    }
}

/// RFC 9113 sections 5.1.2 and 6.5.2 (`Room`).
fn room(count: usize, limit: Option<u32>) -> bool {
    match limit {
        Some(n) => (count as u64) < n as u64,
        None => true,
    }
}

/// RFC 9113 section 8.1.1 (`SendHeaders`'s `send`): the content-length the
/// record keeps (`sendDeclared`), or `None` when the call is refused. A
/// response with no content or a tunnel keeps none (`plain` false). A
/// message ended here must declare no content. A length of 2^64 or more
/// is kept as `Beyond` (`capLength`).
fn stored_length(length: Declared, last: bool, plain: bool) -> Option<Declared> {
    if !plain {
        return Some(Declared::Absent);
    }
    match length {
        Declared::Absent => Some(Declared::Absent),
        Declared::Exactly(n) => {
            if last & (n != 0) {
                None
            } else {
                Some(length)
            }
        }
        Declared::Beyond => {
            if last {
                None
            } else {
                Some(length)
            }
        }
    }
}

impl<B> Http2<B> {
    /// RFC 9113 section 8.1: the section a field list sent on a stream in
    /// send phase `phase` is (`sectionSite` for a sent, unpromised list).
    fn send_site(&self, phase: Phase) -> Site {
        if !phase.initial() {
            Site::Trailers
        } else if self.role.server() {
            Site::Response
        } else {
            Site::Request
        }
    }

    /// `SendHeaders` up to its `HandleFrame`: the frame to send and what
    /// the record keeps, or `None` when the call is refused.
    fn plan(&self, s: &Stream, last: bool, classified: Classified) -> Option<(Sent, Head)> {
        match classified {
            Classified::Request {
                head,
                connect,
                length,
            } => {
                let client = !self.role.server();
                if !client | !s.state.idle() | (head & connect) {
                    return None;
                }
                match stored_length(length, last, true) {
                    Some(declared) => Some((
                        Sent::Headers(last),
                        Head::Request {
                            declared,
                            head,
                            connect,
                        },
                    )),
                    None => None,
                }
            }
            Classified::Response { status, length } => self.plan_response(s, last, status, length),
            Classified::Trailers => {
                let phase = s.send_phase;
                if matches!(phase, Phase::Body) & last {
                    Some((Sent::Headers(last), Head::Frame))
                } else {
                    None
                }
            }
            Classified::Malformed => None,
        }
    }

    /// `SendHeaders` on a response head: interim (1xx) or final.
    fn plan_response(
        &self,
        s: &Stream,
        last: bool,
        status: u32,
        length: Declared,
    ) -> Option<(Sent, Head)> {
        let server = self.role.server();
        if !server | !s.send_phase.initial() | (status < 100) | (599 < status) {
            return None;
        }
        if status < 200 {
            if last {
                return None;
            }
            return Some((Sent::Interim(status), Head::Frame));
        }
        let tunnel = s.connect_requested & (status < 300);
        if tunnel & !s.connect_ready {
            return None;
        }
        let empty = !tunnel & (s.head_requested | (status == 204) | (status == 304));
        match stored_length(length, last, !empty & !tunnel) {
            Some(declared) => Some((
                Sent::Headers(last),
                Head::Response {
                    declared,
                    empty,
                    tunnel,
                },
            )),
            None => None,
        }
    }

    /// RFC 9113 sections 5.1.2 and 6.5.3 (`ReceiveRoom`): room under our
    /// limit in effect or under any limit of ours not yet acknowledged.
    pub(crate) fn receive_room(&self, count: usize) -> bool {
        if room(count, self.local.max_concurrent_streams) {
            return true;
        }
        self.unacked_room(count)
    }

    /// Whether any limit of ours not yet acknowledged has room for `count`
    /// more streams; stops at the first that has.
    fn unacked_room(&self, count: usize) -> bool {
        let mut at = 0;
        while at < self.unacked.len() {
            if let Some(values) = self.unacked.get(at) {
                if room(count, values.max_concurrent_streams) {
                    return true;
                }
            }
            at += 1;
        }
        false
    }

    /// `FrameError` for a sent HEADERS or interim head on `id`, whose record
    /// (`Lookup`) is `s`: the state after it, or `None` when it is blocked.
    fn allowed(&self, id: u32, s: &Stream, sent: Sent) -> Option<State> {
        if MAX_WINDOW < id {
            return None;
        }
        let last = match sent {
            Sent::Headers(last) => last,
            Sent::Interim(status) => {
                let bad = (status < 100) | (199 < status) | (status == 101);
                if !self.role.server() | bad | s.state.idle() {
                    return None;
                }
                false
            }
        };
        let state = s.state;
        let opening = matches!(state, State::Idle | State::ReservedLocal);
        if (id == 0) | (self.goaway_received.is_some() & opening) {
            return None;
        }
        let next = match headers_transition(s.state, last) {
            Some(next) => next,
            None => return None,
        };
        let live = !s.state.idle() & !s.state.closed();
        if (s.tunnel & live) | !sequence_allowed(s.send_phase, sent) {
            return None;
        }
        match sent {
            Sent::Headers(_) => {
                if self.headers_allowed(id, s, last) {
                    Some(next)
                } else {
                    None
                }
            }
            Sent::Interim(_) => Some(next),
        }
    }

    /// The HEADERS arm of `FrameError` on a sent frame: a new stream is
    /// fresh and ours, opening leaves room under the peer's limit, and
    /// trailers end a message that sent all it declared.
    fn headers_allowed(&self, id: u32, s: &Stream, last: bool) -> bool {
        if s.state.idle() {
            let client = !self.role.server();
            let fresh = self.local_id(id) & (self.local_high < id);
            if !fresh | !client {
                return false;
            }
        }
        let state = s.state;
        let opening = matches!(
            state,
            State::Idle | State::ReservedLocal | State::ReservedRemote
        );
        if opening {
            let has_room = if self.local_id(id) {
                room(self.streams.active(true), self.peer.max_concurrent_streams)
            } else {
                self.receive_room(self.streams.active(false))
            };
            if !has_room {
                return false;
            }
        }
        let phase = s.send_phase;
        let body = matches!(phase, Phase::Body);
        !body | length_ok(s.send_declared, s.sent_content, last)
    }

    /// A local HEADERS call (`sendHeaders`). False, changing nothing, when
    /// the spec sends no frame for it or its effects do not fit (`admitted`).
    pub(crate) fn send_headers(
        &mut self,
        id: u32,
        last: bool,
        octets: &[u8],
        lengths: &[FieldLengths],
    ) -> bool {
        // `localReady`: the list's `fieldBytes` is at most the output budget.
        let count = lengths.len() as u64;
        if self.limits.output_bytes / 32 < count {
            return false;
        }
        // The octets are compared with what the fields' 32 each leave, so
        // no sum is formed before both are known to be within the budget.
        let end = fields::end(octets, lengths);
        let room = self.limits.output_bytes - 32 * count;
        if (room < end as u64) | self.failure.is_some() | self.transport_closed {
            return false;
        }
        let bytes = end as u64 + 32 * count;
        // The list's octets are what `lengths` covers, within the budget
        // just checked: classification and the stored copy read no more.
        let octets = &octets[..end];
        // One search of the table: classification writes only `scratch`.
        let place = self.streams.find(id);
        let s = self.lookup_at(place, id);
        let site = self.send_site(s.send_phase);
        let classified = fields::classify(octets, lengths, site, &mut self.scratch);
        let (sent, head) = match self.plan(&s, last, classified) {
            Some(plan) => plan,
            None => return false,
        };
        let next = match self.allowed(id, &s, sent) {
            Some(next) => next,
            None => return false,
        };
        let opened = s.state.idle();
        if !self.headers_fit(place, opened, bytes) {
            return false;
        }
        self.accept_headers(place, id, sent, next, head);
        let end_stream = match sent {
            Sent::Headers(last) => last,
            Sent::Interim(_) => false,
        };
        self.queue(Transmission::Headers {
            stream: id,
            end: end_stream,
            fields: count as u32,
            bytes,
        });
        self.wire_fields.push(octets, lengths, end);
        if opened {
            self.notify(Event::Opened(id));
        }
        true
    }

    /// `fits` for the call's result: one more transmission of `bytes`
    /// octets, an `Opened` notice when the stream opens, and a new record
    /// when the stream has none stored (`place`, from `find`).
    fn headers_fit(&self, place: Place, opened: bool, bytes: u64) -> bool {
        let mut candidate = self.current();
        candidate.work += 1;
        if opened {
            candidate.work += 1;
        }
        match place {
            Place::At(_) => {}
            Place::Before(_) => candidate.stored += 1,
        }
        candidate.queued_bytes += bytes;
        self.fits(candidate)
    }

    /// `AcceptFrame` for the sent frame, through `Establish`, then what
    /// `SendHeaders` stores (`Put`). `place` is where `find` put `id`.
    fn accept_headers(&mut self, place: Place, id: u32, sent: Sent, next: State, head: Head) {
        let (at, slot) = match place {
            Place::At(at) => (at, self.edit(at)),
            Place::Before(at) => match self.streams.open(at, id) {
                Some(slot) => (at, slot),
                None => return,
            },
        };
        let mark = self.settings_acked + self.unacked.len() as u64;
        let send_window = self.peer.initial_window_size as i64;
        let recv_window = self.local.initial_window_size as i64;
        let server = self.role.server();
        let record = self.streams.record_mut(slot);
        let opening = record.state.idle();
        record.state = next;
        if opening {
            record.send_window = send_window;
            record.recv_window = recv_window;
        }
        if next.closed() {
            record.closed_at = mark;
        }
        match sent {
            Sent::Headers(last) => {
                record.send_phase = if last { Phase::Ended } else { Phase::Body };
                if opening {
                    record.requested = true;
                } else if server {
                    record.responded = true;
                }
            }
            Sent::Interim(_) => {}
        }
        store_head(record, head);
        self.streams.finish(at, slot);
        self.establish(id);
    }

    /// RFC 9113 section 5.1.1 (`Establish`): opening a stream advances its
    /// initiator's high-water mark.
    fn establish(&mut self, id: u32) {
        if self.local_id(id) {
            if self.local_high < id {
                self.local_high = id;
            }
        } else if self.remote_high < id {
            self.remote_high = id;
        }
    }
}

/// What `SendHeaders` stores in the record after the frame (`send`, and
/// the request's method).
fn store_head(record: &mut Stream, head: Head) {
    match head {
        Head::Frame => {}
        Head::Request {
            declared,
            head,
            connect,
        } => {
            record.send_declared = declared;
            record.send_no_content = false;
            record.tunnel = false;
            record.head_requested = head;
            record.connect_requested = connect;
        }
        Head::Response {
            declared,
            empty,
            tunnel,
        } => {
            record.send_declared = declared;
            record.send_no_content = empty;
            record.tunnel = tunnel;
        }
    }
}
