//! The connection's RFC rule state (RFC 9112 9.2, 9.3, 9.3.2, 9.6; RFC 9110
//! 10.1.1, 15.2): the requests without a final response, in order, what each
//! still owes, and the stop flags. One method per event of `rfc/http1`'s
//! `ServerEvent` and `ClientEvent`; each decides whether the event is allowed
//! now and records it. The engine calls the method and does what it says:
//! it keeps no rule state of its own.

use crate::Error;
use fictionet_proto_http1::http1::Asked;

/// Processing of a request (`Work`).
#[derive(Clone, Copy)]
pub enum Work {
    Waiting,
    Running,
    Finished,
}

/// What later rules read of a request without its final response.
#[derive(Clone, Copy)]
pub struct Info {
    pub asked: Asked,
    /// The connection closes after this exchange (`mustClose`, or the
    /// request's "close" option).
    pub close: bool,
    /// Its content is all received (server) or sent (client).
    pub received: bool,
    pub work: Work,
    /// The request offered an upgrade (`option r.headers "upgrade"`).
    pub upgrade: bool,
    pub error: Option<(Error, u16)>,
    pub traits: RequestTraits,
    pub expect: ExpectState,
}

#[derive(Clone, Copy)]
pub struct RequestTraits {
    /// HTTP/1.1 or later.
    pub modern: bool,
    pub safe: bool,
    pub idempotent: bool,
}

#[derive(Clone, Copy)]
pub struct ExpectState {
    /// An immediate 100 or final response is owed (RFC 9110 10.1.1).
    pub continue_due: bool,
    pub sent100: bool,
    pub expects: bool,
}

impl Info {
    /// The value of a row no request is in.
    pub const IDLE: Self = Self {
        asked: Asked::Other,
        close: false,
        received: false,
        work: Work::Waiting,
        upgrade: false,
        error: None,
        traits: RequestTraits {
            modern: false,
            safe: false,
            idempotent: false,
        },
        expect: ExpectState {
            continue_due: false,
            sent100: false,
            expects: false,
        },
    };

    /// Whether nothing may be sent behind this request before its final
    /// response: it can't be repeated, or what follows may belong to another
    /// protocol.
    const fn is_last(&self) -> bool {
        !self.traits.idempotent | self.upgrade
    }
}

/// What the oldest pending request is owed without an application command.
#[derive(Clone, Copy)]
pub enum Owed {
    /// No request is pending.
    Idle,
    /// Nothing.
    Nothing,
    /// Its error response.
    Error,
    /// An immediate 100 (RFC 9110 10.1.1).
    Continue,
}

/// The requests without a final response, oldest first, in a ring of
/// `PENDING` rows, and the connection's stop flags.
pub struct Rules<const PENDING: usize> {
    rows: [Info; PENDING],
    /// The row of the oldest pending request.
    start: usize,
    pending: usize,
    /// The number of the oldest pending request.
    first: u64,
    next_number: u64,
    /// Pending requests with an error to answer.
    errors: usize,
    /// Pending requests that nothing may be sent behind.
    last: usize,
    /// No request after this one is processed (RFC 9112 9.6).
    process_limit: Option<u64>,
    stop_requests: bool,
    stop_processing: bool,
    /// No second request before the first final response (RFC 9112 9.3.2).
    recovery_gate: bool,
}

impl<const PENDING: usize> Clone for Rules<PENDING> {
    fn clone(&self) -> Self {
        Self {
            rows: self.rows,
            start: self.start,
            pending: self.pending,
            first: self.first,
            next_number: self.next_number,
            errors: self.errors,
            last: self.last,
            process_limit: self.process_limit,
            stop_requests: self.stop_requests,
            stop_processing: self.stop_processing,
            recovery_gate: self.recovery_gate,
        }
    }
}

/// The sum fits when the ring uses at most half the address space.
/// For larger rings, compare the offset with the distance to the end first.
const fn ring_slot<const CAPACITY: usize>(start: usize, offset: usize) -> usize {
    if CAPACITY <= usize::MAX / 2 + 1 {
        let at = start + offset;
        if at < CAPACITY { at } else { at - CAPACITY }
    } else {
        let remaining = CAPACITY - start;
        if offset < remaining {
            start + offset
        } else {
            offset - remaining
        }
    }
}

impl<const PENDING: usize> Rules<PENDING> {
    /// No request yet. `failed_pipeline`: this connection replaces one whose
    /// pipeline failed.
    pub const fn new(failed_pipeline: bool) -> Self {
        Self {
            rows: [Info::IDLE; PENDING],
            start: 0,
            pending: 0,
            first: 0,
            next_number: 0,
            errors: 0,
            last: 0,
            process_limit: None,
            stop_requests: false,
            stop_processing: false,
            recovery_gate: failed_pipeline,
        }
    }

    // ---- Reading ----

    pub const fn pending(&self) -> usize {
        self.pending
    }

    pub const fn first(&self) -> u64 {
        self.first
    }

    /// Every row is in use.
    pub const fn full(&self) -> bool {
        self.pending >= PENDING
    }

    pub const fn stop_requests(&self) -> bool {
        self.stop_requests
    }

    /// The connection may close by a local choice (`MayCloseLocally`): a
    /// server owes every error response first.
    pub const fn may_close(&self) -> bool {
        self.errors == 0
    }

    /// The ring row `offset` places after the oldest.
    const fn slot(&self, offset: usize) -> usize {
        ring_slot::<PENDING>(self.start, offset)
    }

    /// The row of pending request `number`, or `PENDING` when it is not
    /// pending.
    const fn row(&self, number: u64) -> usize {
        let offset = number.wrapping_sub(self.first);
        if offset >= self.pending as u64 {
            return PENDING;
        }
        self.slot(offset as usize)
    }

    /// What the server owes the oldest request on its own, with no
    /// application command: its error response, or the 100 it waits for.
    pub const fn owed(&self) -> Owed {
        if self.pending == 0 {
            return Owed::Idle;
        }
        if self.start >= PENDING {
            return Owed::Idle;
        }
        let row = &self.rows[self.start];
        if row.error.is_some() {
            return Owed::Error;
        }
        if row.expect.continue_due {
            return Owed::Continue;
        }
        Owed::Nothing
    }

    /// Request `number` is pending.
    pub const fn is_pending(&self, number: u64) -> bool {
        number.wrapping_sub(self.first) < self.pending as u64
    }

    /// The oldest request without a final response.
    pub const fn oldest(&self) -> Option<Info> {
        if self.pending == 0 {
            return None;
        }
        if self.start >= PENDING {
            return None;
        }
        Some(self.rows[self.start])
    }

    // ---- A request enters, a final response leaves ----

    /// Records the newest request; its number, or none when every row is
    /// in use.
    const fn insert(&mut self, info: Info) -> Option<u64> {
        if self.pending >= PENDING {
            return None;
        }
        let number = self.next_number;
        let at = self.slot(self.pending);
        if at >= PENDING {
            return None;
        }
        self.rows[at] = info;
        self.pending += 1;
        self.next_number = number.wrapping_add(1);
        if info.is_last() {
            self.last += 1;
        }
        if info.error.is_some() {
            self.errors += 1;
        }
        Some(number)
    }

    /// The oldest request has its final response: it leaves.
    const fn remove_oldest(&mut self) {
        let Some(info) = self.oldest() else {
            return;
        };
        if info.error.is_some() & (self.errors != 0) {
            self.errors -= 1;
        }
        if info.is_last() & (self.last != 0) {
            self.last -= 1;
        }
        self.start = self.slot(1);
        self.pending -= 1;
        self.first = self.first.wrapping_add(1);
    }

    // ---- Server: what arrives (`recvRequest`, `recvContent`) ----

    /// A request arrived (`recvRequest`): its number, or none when every
    /// row is in use or reading has stopped. A request with "close", or
    /// one that is refused, ends reading (RFC 9112 9.6); after one with
    /// "close" no later request is processed.
    pub const fn receive_request(&mut self, info: Info) -> Option<u64> {
        if self.stop_requests {
            return None;
        }
        let Some(number) = self.insert(info) else {
            return None;
        };
        if info.close {
            self.stop_requests = true;
            if info.error.is_none() {
                self.process_limit = Some(number);
            }
        }
        Some(number)
    }

    /// Content of request `number` arrived (`recvContent`): the 100 it
    /// waited for is no longer owed (RFC 9110 10.1.1).
    pub const fn content(&mut self, number: u64) {
        let at = self.row(number);
        if at < PENDING {
            self.rows[at].expect.continue_due = false;
        }
    }

    /// The content of request `number` is all in (`recvContent`): it is
    /// received, and no 100 is owed.
    pub const fn content_end(&mut self, number: u64) {
        let at = self.row(number);
        if at < PENDING {
            self.rows[at].received = true;
            self.rows[at].expect.continue_due = false;
        }
    }

    /// The content of request `number` cannot be read to its end: it is
    /// answered with `status` and the connection closes after it.
    pub const fn content_failed(&mut self, number: u64, reason: Error, status: u16) {
        self.stop_requests = true;
        let at = self.row(number);
        if at >= PENDING {
            return;
        }
        self.rows[at].close = true;
        self.rows[at].expect.continue_due = false;
        if self.rows[at].error.is_none() {
            self.rows[at].error = Some((reason, status));
            self.errors += 1;
        }
    }

    /// No further request is read: the peer ended its side, the
    /// connection was handed over, or a refused request found no row.
    pub const fn end_requests(&mut self) {
        self.stop_requests = true;
    }

    // ---- Server: processing (`process`, `finishProcessing`) ----

    /// Whether pending row `offset` keeps request `number` from being
    /// processed now (`CanProcess`, its last two clauses): it is earlier
    /// and not finished, or it is running, and the two are not both safe.
    const fn blocks(&self, offset: usize, number: u64, safe: bool) -> bool {
        let at = self.slot(offset);
        if at >= PENDING {
            return false;
        }
        let info = self.rows[at];
        if info.traits.safe & safe {
            return false;
        }
        let key = self.first.wrapping_add(offset as u64);
        ((key < number) & !matches!(info.work, Work::Finished)) | matches!(info.work, Work::Running)
    }

    /// The server starts on request `number` (`process`; RFC 9112 9.3.2:
    /// requests overlap only when all of them are safe; 9.6: none after
    /// a "close").
    pub const fn process(&mut self, number: u64) -> bool {
        if self.stop_processing {
            return false;
        }
        if let Some(limit) = self.process_limit
            && number > limit
        {
            return false;
        }
        let at = self.row(number);
        if at >= PENDING {
            return false;
        }
        let wanted = self.rows[at];
        if !matches!(wanted.work, Work::Waiting) | wanted.error.is_some() {
            return false;
        }
        let mut allowed = true;
        let mut offset = 0usize;
        while offset < self.pending {
            allowed &= !self.blocks(offset, number, wanted.traits.safe);
            offset += 1;
        }
        if !allowed {
            return false;
        }
        self.rows[at].work = Work::Running;
        true
    }

    /// The server finished processing request `number`
    /// (`finishProcessing`).
    pub const fn processed(&mut self, number: u64) -> bool {
        if self.stop_processing {
            return false;
        }
        let at = self.row(number);
        if at >= PENDING {
            return false;
        }
        if !matches!(self.rows[at].work, Work::Running) {
            return false;
        }
        self.rows[at].work = Work::Finished;
        true
    }

    // ---- Server: responses (`sendResponse`) ----

    /// An interim response to the oldest request may go: not to an
    /// HTTP/1.0 request (RFC 9110 15.2), not before its error response,
    /// and when it closes, not before any error response.
    pub const fn interim_allowed(&self, closes: bool) -> bool {
        if self.stop_processing {
            return false;
        }
        let Some(info) = self.oldest() else {
            return false;
        };
        if info.error.is_some() | !info.traits.modern {
            return false;
        }
        !closes | self.may_close()
    }

    /// An interim response with `status` went to the oldest request. A
    /// 100 is what a request that waits for it is owed (RFC 9110 10.1.1).
    /// One that closes stops reading and processing (RFC 9112 9.6).
    pub const fn interim_sent(&mut self, status: u16, closes: bool) {
        self.stop_requests |= closes;
        self.stop_processing |= closes;
        if (status != 100) | (self.pending == 0) | (self.start >= PENDING) {
            return;
        }
        self.rows[self.start].expect.sent100 = true;
        self.rows[self.start].expect.continue_due = false;
    }

    /// A final response to the oldest request may go: not before its error
    /// response, and when it closes, not before any error response.
    pub const fn final_allowed(&self, closes: bool) -> bool {
        if self.stop_processing {
            return false;
        }
        let Some(info) = self.oldest() else {
            return false;
        };
        if info.error.is_some() {
            return false;
        }
        !closes | self.may_close()
    }

    /// The final response to the oldest request went (`startResponse`);
    /// one that closes stops reading and processing (RFC 9112 9.6).
    pub const fn final_sent(&mut self, closes: bool) {
        self.remove_oldest();
        self.stop_requests |= closes;
        self.stop_processing |= closes;
    }

    /// A 101 to the oldest request may go (RFC 9110 7.8): it offered the
    /// upgrade, is HTTP/1.1, is all received, got the 100 it asked for, and
    /// no error response is owed.
    pub const fn upgrade_allowed(&self) -> bool {
        if self.stop_processing {
            return false;
        }
        let Some(info) = self.oldest() else {
            return false;
        };
        if info.error.is_some() | !info.received | !info.traits.modern | !info.upgrade {
            return false;
        }
        if info.expect.expects & !info.expect.sent100 {
            return false;
        }
        self.may_close()
    }

    /// A 2xx to the oldest request, a CONNECT, may go once all of it is
    /// received (RFC 9110 9.3.6).
    pub const fn tunnel_allowed(&self) -> bool {
        if self.stop_processing {
            return false;
        }
        let Some(info) = self.oldest() else {
            return false;
        };
        if info.error.is_some() | !info.received {
            return false;
        }
        self.may_close()
    }

    /// The oldest request got the response that hands the connection to
    /// another protocol: HTTP/1.1 is over on it.
    pub const fn switched(&mut self) {
        self.remove_oldest();
        self.stop_requests = true;
        self.stop_processing = true;
    }

    // ---- Closing ----

    /// The server half-closes (RFC 9112 9.6): no further request is read
    /// or processed.
    pub const fn half_close(&mut self) {
        self.stop_requests = true;
        self.stop_processing = true;
    }

    /// HTTP ends on the connection: nothing more is read, processed or
    /// answered.
    pub const fn close(&mut self) {
        self.stop_requests = true;
        self.stop_processing = true;
    }

    // ---- Client (`sendRequest`, `recvResponse`) ----

    /// A request may be sent (`CanSendRequest`): no "close" was sent or
    /// received (RFC 9112 9.3, 9.6), no pipelining on a connection that
    /// retries a failed pipeline until the first final response, none
    /// after a request that is not idempotent (RFC 9112 9.3.2) or offers an
    /// upgrade (RFC 9110 7.8), and a row is free.
    pub const fn request_allowed(&self) -> bool {
        if self.stop_requests {
            return false;
        }
        if self.recovery_gate & (self.pending != 0) {
            return false;
        }
        if self.last != 0 {
            return false;
        }
        self.pending < PENDING
    }

    /// A request was sent (`sendRequest`): its number. One with "close"
    /// is the last (RFC 9112 9.6).
    pub const fn send_request(&mut self, info: Info) -> Option<u64> {
        let Some(number) = self.insert(info) else {
            return None;
        };
        self.stop_requests = info.close;
        Some(number)
    }

    /// The content of request `number` is all sent.
    pub const fn request_sent(&mut self, number: u64) {
        let at = self.row(number);
        if at < PENDING {
            self.rows[at].received = true;
        }
    }

    /// An interim response arrived (`recvResponse`); `stops`: no further
    /// request may follow (RFC 9112 9.3, 9.6).
    pub const fn interim_received(&mut self, stops: bool) {
        self.stop_requests |= stops;
    }

    /// The final response to the oldest request arrived (`recvResponse`);
    /// `closes`: the connection closes after it.
    pub const fn final_received(&mut self, closes: bool) {
        self.remove_oldest();
        self.recovery_gate = false;
        self.stop_requests |= closes;
    }
}

#[test]
fn a_ring_can_wrap_past_the_largest_index() {
    const HALF: usize = usize::MAX / 2 + 1;
    const LARGE: usize = HALF + 1;
    assert_eq!(ring_slot::<HALF>(HALF - 1, HALF), HALF - 1);
    assert_eq!(ring_slot::<LARGE>(HALF, 0), HALF);
    assert_eq!(ring_slot::<LARGE>(HALF, 1), 0);
    assert_eq!(ring_slot::<LARGE>(HALF, HALF - 1), HALF - 2);
    assert_eq!(ring_slot::<LARGE>(HALF, HALF), HALF - 1);
}
