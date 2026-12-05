//! A byte-stream adapter over one TCP socket facade.
//!
//! `SocketStream` implements the byte-stream machine seam (`Command` and
//! `Control` down, `Event` up) against a minimal TCP socket facade
//! (`TcpSocketFacade`). Both directions hold bounded queues of owned ranges
//! (`Buffers`), preserving partial-write backpressure, receive backpressure,
//! half-close ordering, graceful close, immediate abort, and peer reset
//! reporting without heap allocation or dynamic dispatch.

// Explicit matches translate cleanly to Lean without library axioms.
#![allow(clippy::question_mark, clippy::redundant_pattern_matching)]

use crate::{Buffers, Command, Control, Event, Failure, Octets, ReceiveEnd};
use fictionet_codec::{Down, Holds, Room, SM, Source, Up, Wake};
use fictionet_core::Time;

/// Result of pulling received octets from a TCP socket into a caller buffer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RecvOutcome {
    /// Copied `n` octets (`n > 0`) into the prefix of the buffer.
    Data(usize),
    /// No received octets are ready yet (including while connecting).
    Empty,
    /// The peer sent FIN and every received octet has been read.
    Finished,
    /// The connection was reset or closed unexpectedly.
    Reset,
}

/// Result of pushing outgoing octets into a TCP socket's send buffer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SendOutcome {
    /// Accepted `n` octets (`n > 0`) from the prefix of the slice.
    Sent(usize),
    /// The socket cannot accept bytes right now (buffer full or connecting).
    Full,
    /// The socket can no longer accept bytes (closed or reset).
    Closed,
}

/// Minimal public facade of one TCP socket used by [`SocketStream`].
///
/// The `fictionet-net` crate implements this trait for its TCP socket using
/// only that socket's public methods.
pub trait TcpSocketFacade {
    /// Number of received octets currently buffered in the socket.
    fn recv_ready(&self) -> usize;
    /// Copies received octets into `buf`.
    fn recv_data(&mut self, buf: &mut [u8]) -> RecvOutcome;
    /// Copies outgoing octets from `data` into the socket's send buffer.
    fn send_data(&mut self, data: &[u8]) -> SendOutcome;
    /// Requests a graceful FIN after every octet already handed to `send_data`.
    fn close(&mut self);
    /// Immediately aborts the connection (sending RST when active).
    fn abort(&mut self);
    /// Whether the underlying TCP socket is in the closed state.
    fn is_closed(&self) -> bool;
}

/// Allocates one owned mutable backing buffer for incoming TCP octets.
///
/// `len` is at least `1` and at most the stream's configured segment limit.
/// Returned buffers whose `as_mut().len()` is `0` or whose `as_ref().len()`
/// exceeds the configured backing limit are not read into.
pub trait MakeBuffer<B> {
    /// Allocates a mutable backing buffer of up to `len` octets, or `None`
    /// when no buffer is available right now.
    fn alloc(&mut self, len: usize) -> Option<B>;
}

/// Which event the stream gives next, chosen without mutating state.
#[derive(Clone, Copy)]
enum Give {
    /// No event is ready.
    Nothing,
    /// `Event::Failed` with this cause.
    Failure(Failure),
    /// `Event::WriteFinished`.
    Finish,
    /// `Event::Closed`.
    Close,
    /// `Event::Data` with the oldest received range.
    Data,
    /// `Event::Ended(ReceiveEnd::Normal)`.
    End,
}

/// One direction of the stream: its bounded queue of ranges and its
/// completion/failure flags.
struct Way<B, const N: usize> {
    buffers: Buffers<B, N>,
    sealed: bool,
    ended: bool,
    failed: bool,
}

impl<B: AsRef<[u8]>, const N: usize> Way<B, N> {
    fn new(capacity: usize, segment: usize, backing: usize) -> Option<Self> {
        let Some(buffers) = Buffers::new(capacity, segment, backing) else {
            return None;
        };
        Some(Self {
            buffers,
            sealed: false,
            ended: false,
            failed: false,
        })
    }

    fn clear(&mut self) {
        while self.buffers.pop().is_some() {}
    }
}

/// Lifecycle notices shared across both directions of the stream.
struct Notices {
    failure: Option<Failure>,
    write_reported: bool,
    closing: bool,
    closed: bool,
}

impl Notices {
    const fn new() -> Self {
        Self {
            failure: None,
            write_reported: false,
            closing: false,
            closed: false,
        }
    }
}

/// Core state machine of one socket-backed byte stream.
///
/// Every rule of the stream lives here; [`SocketStream`] adds the cached next
/// event so `Source::front` and `Source::octets` can inspect it by reference.
struct State<B, const N: usize> {
    send: Way<B, N>,
    recv: Way<B, N>,
    notices: Notices,
    send_offset: usize,
    segment: usize,
    backing: usize,
    abort_pending: bool,
    invalid_input: bool,
}

impl<B: AsRef<[u8]>, const N: usize> State<B, N> {
    fn new(capacity: usize, segment: usize, backing: usize) -> Option<Self> {
        if (capacity == 0) | (segment == 0) | (N == 0) {
            return None;
        }
        let Some(send) = Way::new(capacity, segment, backing) else {
            return None;
        };
        let Some(recv) = Way::new(capacity, segment, backing) else {
            return None;
        };
        Some(Self {
            send,
            recv,
            notices: Notices::new(),
            send_offset: 0,
            segment,
            backing,
            abort_pending: false,
            invalid_input: false,
        })
    }

    const fn charged_send(&self) -> usize {
        self.send.buffers.charged()
    }

    const fn charged_recv(&self) -> usize {
        self.recv.buffers.charged()
    }

    const fn room(&self) -> bool {
        !self.notices.closed & !self.send.failed & !self.send.sealed & self.send.buffers.room()
    }

    const fn command_room(&self) -> bool {
        self.notices.closed | self.send.failed | self.send.sealed | self.send.buffers.room()
    }

    fn clear_send(&mut self) {
        self.send.clear();
        self.send_offset = 0;
    }

    fn fail(&mut self, cause: Failure) {
        if self.notices.closed {
            return;
        }
        let already_both = self.send.failed & self.recv.failed;
        self.send.failed = true;
        self.recv.failed = true;
        self.clear_send();
        self.recv.clear();
        if !already_both {
            self.notices.failure = Some(cause);
        }
    }

    fn take(&mut self, c: Command<B>) -> Result<(), Command<B>> {
        match c {
            Command::Write { span } => {
                if self.notices.closed | self.send.failed | self.send.sealed {
                    return Err(Command::Write { span });
                }
                match self.send.buffers.push(span) {
                    Ok(()) => Ok(()),
                    Err(span) => Err(Command::Write { span }),
                }
            }
            Command::FinishWrite => {
                if !self.notices.closed {
                    self.send.sealed = true;
                }
                Ok(())
            }
            Command::Close => {
                if !self.notices.closed {
                    self.send.sealed = true;
                    self.notices.closing = true;
                }
                Ok(())
            }
            Command::Abort => {
                if !self.notices.closed {
                    self.send.failed = true;
                    self.recv.failed = true;
                    self.clear_send();
                    self.recv.clear();
                    self.notices.closing = true;
                    self.abort_pending = true;
                }
                Ok(())
            }
        }
    }

    fn control(&mut self, c: Control) {
        let command = match c {
            Control::FinishWrite => Command::FinishWrite,
            Control::Close => Command::Close,
            Control::Abort => Command::Abort,
        };
        let _ = self.take(command);
    }

    const fn choose(&self) -> Give {
        if self.notices.closed {
            return Give::Nothing;
        }
        if let Some(f) = self.notices.failure {
            return Give::Failure(f);
        }
        if self.send.ended & !self.send.failed & !self.notices.write_reported {
            return Give::Finish;
        }
        if self.notices.closing & (self.send.ended | self.send.failed) {
            return Give::Close;
        }
        if !self.recv.failed {
            if !self.recv.buffers.is_empty() {
                return Give::Data;
            }
            if self.recv.sealed & !self.recv.ended {
                return Give::End;
            }
        }
        Give::Nothing
    }

    const fn holds(&self) -> bool {
        match self.choose() {
            Give::Nothing => false,
            Give::Failure(_) | Give::Finish | Give::Close | Give::Data | Give::End => true,
        }
    }

    fn apply(&mut self, g: Give) -> Option<Event<B>> {
        match g {
            Give::Nothing => None,
            Give::Failure(f) => {
                self.notices.failure = None;
                Some(Event::Failed(f))
            }
            Give::Finish => {
                self.notices.write_reported = true;
                Some(Event::WriteFinished)
            }
            Give::Close => {
                self.recv.failed = true;
                self.recv.clear();
                self.notices.closed = true;
                Some(Event::Closed)
            }
            Give::Data => match self.recv.buffers.pop() {
                Some(span) => Some(Event::Data { span }),
                None => None,
            },
            Give::End => {
                self.recv.ended = true;
                Some(Event::Ended(ReceiveEnd::Normal))
            }
        }
    }

    fn give(&mut self) -> Option<Event<B>> {
        let g = self.choose();
        self.apply(g)
    }

    fn step_commands<I: Source<Down<Command<B>>>>(
        &mut self,
        now: Time,
        input: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        let mut remaining = N;
        while remaining > 0 && self.command_room() {
            let Some(Down(command)) = input.next() else {
                break;
            };
            if let Err(_) = self.take(command) {
                self.invalid_input = true;
                self.fail(Failure { code: 3 });
            }
            did = true;
            remaining -= 1;
        }
        if did { Some(now) } else { None }
    }

    fn drive_abort<S: TcpSocketFacade>(&mut self, tcp: &mut S) -> bool {
        if self.abort_pending {
            tcp.abort();
            self.abort_pending = false;
            return true;
        }
        false
    }

    fn send_one<S: TcpSocketFacade>(&mut self, tcp: &mut S) -> StepOutcome {
        let Some(span) = self.send.buffers.front() else {
            self.send_offset = 0;
            return StepOutcome::StopIdle;
        };
        let bytes = span.bytes();
        let Some(tail) = bytes.get(self.send_offset..) else {
            let _ = self.send.buffers.pop();
            self.send_offset = 0;
            return StepOutcome::More;
        };
        if tail.is_empty() {
            let _ = self.send.buffers.pop();
            self.send_offset = 0;
            return StepOutcome::More;
        }
        let tail_len = tail.len();
        match tcp.send_data(tail) {
            SendOutcome::Sent(n) => {
                if n == 0 {
                    StepOutcome::StopIdle
                } else if n >= tail_len {
                    let _ = self.send.buffers.pop();
                    self.send_offset = 0;
                    StepOutcome::More
                } else {
                    self.send_offset += n;
                    StepOutcome::StopChanged
                }
            }
            SendOutcome::Full => StepOutcome::StopIdle,
            SendOutcome::Closed => {
                self.fail(Failure { code: 1 });
                StepOutcome::StopChanged
            }
        }
    }

    fn drive_send<S: TcpSocketFacade>(&mut self, tcp: &mut S) -> bool {
        if self.notices.closed | self.send.failed | self.send.ended {
            return false;
        }
        let mut moved = false;
        let mut remaining = N;
        while remaining > 0 {
            match self.send_one(tcp) {
                StepOutcome::More => moved = true,
                StepOutcome::StopChanged => {
                    moved = true;
                    break;
                }
                StepOutcome::StopIdle => break,
            }
            remaining -= 1;
        }
        if !self.send.failed & self.send.sealed & !self.send.ended & self.send.buffers.is_empty() {
            tcp.close();
            self.send.ended = true;
            moved = true;
        }
        moved
    }

    fn probe_recv_end<S: TcpSocketFacade>(&mut self, tcp: &mut S) -> bool {
        let mut empty = [0u8; 0];
        match tcp.recv_data(&mut empty) {
            RecvOutcome::Finished => {
                self.recv.sealed = true;
                true
            }
            RecvOutcome::Reset => {
                self.fail(Failure { code: 1 });
                true
            }
            RecvOutcome::Empty | RecvOutcome::Data(_) => false,
        }
    }

    fn drive_reset<S: TcpSocketFacade>(&mut self, tcp: &S) -> bool {
        if self.notices.closed {
            return false;
        }
        let done = self.send.ended & (self.recv.sealed | self.notices.closing);
        if !done & tcp.is_closed() {
            let already_both = self.send.failed & self.recv.failed;
            self.fail(Failure { code: 1 });
            return !already_both;
        }
        false
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> State<B, N> {
    fn shown(&self) -> Option<Event<B>> {
        match self.choose() {
            Give::Nothing => None,
            Give::Failure(f) => Some(Event::Failed(f)),
            Give::Finish => Some(Event::WriteFinished),
            Give::Close => Some(Event::Closed),
            Give::Data => match self.recv.buffers.front() {
                Some(span) => Some(Event::Data { span: span.clone() }),
                None => None,
            },
            Give::End => Some(Event::Ended(ReceiveEnd::Normal)),
        }
    }
}

/// Outcome of one single-step send or receive attempt against the socket.
#[derive(Clone, Copy)]
enum StepOutcome {
    /// Completed one chunk; caller may keep looping.
    More,
    /// Recorded partial progress, end-of-stream, or reset; stop looping.
    StopChanged,
    /// No progress made; stop looping.
    StopIdle,
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, const N: usize> State<B, N> {
    fn recv_one<S: TcpSocketFacade, M: MakeBuffer<B>>(
        &mut self,
        tcp: &mut S,
        make: &mut M,
        ready: usize,
    ) -> StepOutcome {
        let want = if ready > self.segment {
            self.segment
        } else {
            ready
        };
        let Some(mut buf) = make.alloc(want) else {
            return StepOutcome::StopIdle;
        };
        let backing_len = buf.as_ref().len();
        let buf_len = buf.as_mut().len();
        if (buf_len == 0) | (backing_len > self.backing) {
            return StepOutcome::StopIdle;
        }
        let cap = if buf_len > self.segment {
            self.segment
        } else {
            buf_len
        };
        let outcome = match buf.as_mut().get_mut(..cap) {
            Some(dst) => tcp.recv_data(dst),
            None => return StepOutcome::StopIdle,
        };
        match outcome {
            RecvOutcome::Data(n) => {
                if n == 0 {
                    return StepOutcome::StopIdle;
                }
                let taken = if n > cap { cap } else { n };
                let span = Octets::new(buf).part(0, taken);
                match self.recv.buffers.push(span) {
                    Ok(()) => StepOutcome::More,
                    Err(_) => StepOutcome::StopIdle,
                }
            }
            RecvOutcome::Empty => StepOutcome::StopIdle,
            RecvOutcome::Finished => {
                self.recv.sealed = true;
                StepOutcome::StopChanged
            }
            RecvOutcome::Reset => {
                self.fail(Failure { code: 1 });
                StepOutcome::StopChanged
            }
        }
    }

    fn drive_recv<S: TcpSocketFacade, M: MakeBuffer<B>>(
        &mut self,
        tcp: &mut S,
        make: &mut M,
    ) -> bool {
        if self.notices.closed
            | self.recv.failed
            | self.recv.sealed
            | (self.notices.closing & self.send.ended)
        {
            return false;
        }
        let mut moved = false;
        let mut remaining = N;
        while remaining > 0 {
            let ready = tcp.recv_ready();
            if ready == 0 {
                if self.probe_recv_end(tcp) {
                    moved = true;
                }
                break;
            }
            if !self.recv.buffers.room() {
                break;
            }
            match self.recv_one(tcp, make, ready) {
                StepOutcome::More => moved = true,
                StepOutcome::StopChanged => {
                    moved = true;
                    break;
                }
                StepOutcome::StopIdle => break,
            }
            remaining -= 1;
        }
        if !self.notices.closed & !self.recv.failed & !self.recv.sealed & (tcp.recv_ready() == 0)
            && self.probe_recv_end(tcp)
        {
            moved = true;
        }
        moved
    }
}

/// One byte stream backed by a TCP socket facade.
///
/// Applications and protocol engines (such as HTTP/1) interact with this type
/// through the standard byte-stream `SM`, `Room`, `Source`, `Holds`, and
/// `Wake` traits. The host drives socket I/O by calling [`Self::drive`] with
/// its TCP socket and buffer allocator.
pub struct SocketStream<B, const N: usize> {
    state: State<B, N>,
    shown: Option<Up<Event<B>>>,
}

impl<B: AsRef<[u8]> + Clone, const N: usize> SocketStream<B, N> {
    /// Creates an open byte stream with send and receive queues bounded by
    /// `capacity` visible octets, `segment` octets per span, `backing`
    /// retained backing octets per span, and `N` descriptors per direction.
    ///
    /// Returns `None` if `capacity == 0`, `segment == 0`, `N == 0`, or
    /// `segment > capacity`.
    #[must_use]
    pub fn new(capacity: usize, segment: usize, backing: usize) -> Option<Self> {
        let Some(state) = State::new(capacity, segment, backing) else {
            return None;
        };
        Some(Self { state, shown: None })
    }

    fn refresh(&mut self) {
        self.shown = match self.state.shown() {
            Some(event) => Some(Up(event)),
            None => None,
        };
    }

    /// Visible octets currently queued for sending to the socket.
    pub const fn charged_send(&self) -> usize {
        self.state.charged_send()
    }

    /// Visible octets currently buffered from the socket awaiting delivery.
    pub const fn charged_recv(&self) -> usize {
        self.state.charged_recv()
    }

    /// Whether a maximum-size write span can be accepted now.
    pub const fn room(&self) -> bool {
        self.state.room()
    }

    /// Whether the ordered `Command` input can step now.
    pub const fn command_room(&self) -> bool {
        self.state.command_room()
    }

    /// Whether `give` currently holds an event for the stream user.
    pub const fn holds(&self) -> bool {
        self.state.holds()
    }

    /// Whether `Event::Closed` has been delivered (terminal state).
    pub const fn is_closed(&self) -> bool {
        self.state.notices.closed
    }

    /// Whether a stepped `Command` violated the stream's seam contract.
    pub const fn invalid_input(&self) -> bool {
        self.state.invalid_input
    }

    /// Applies one ordered command directly.
    ///
    /// # Errors
    ///
    /// Returns an unaccepted `Command::Write` unchanged without modifying
    /// state when the stream is closed, failed, or send-sealed, or when the
    /// send queue refuses the span.
    pub fn take(&mut self, c: Command<B>) -> Result<(), Command<B>> {
        let result = self.state.take(c);
        self.refresh();
        result
    }

    /// Applies one control command without consuming a data descriptor.
    pub fn control(&mut self, c: Control) {
        self.state.control(c);
        self.refresh();
    }

    /// Delivers the next event to the stream user, if one is ready.
    pub fn give(&mut self) -> Option<Event<B>> {
        let event = self.state.give();
        self.refresh();
        event
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, const N: usize> SocketStream<B, N> {
    /// Transfers queued writes to `tcp`, pulls ready incoming octets into
    /// buffers from `make`, and forwards pending graceful close or abort
    /// transitions to `tcp`.
    ///
    /// Returns `true` if any state changed or bytes moved.
    pub fn drive<S: TcpSocketFacade, M: MakeBuffer<B>>(
        &mut self,
        tcp: &mut S,
        make: &mut M,
    ) -> bool {
        let aborted = self.state.drive_abort(tcp);
        let sent = self.state.drive_send(tcp);
        let recvd = self.state.drive_recv(tcp, make);
        let reset = self.state.drive_reset(tcp);
        self.refresh();
        aborted | sent | recvd | reset
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> Wake for SocketStream<B, N> {
    fn wake(&self) -> Option<Time> {
        None
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> Room<Down<Command<B>>> for SocketStream<B, N> {
    fn room(&self) -> bool {
        self.command_room()
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> Room<Down<Control>> for SocketStream<B, N> {
    fn room(&self) -> bool {
        true
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> SM<Down<Command<B>>> for SocketStream<B, N> {
    fn step<I: Source<Down<Command<B>>>>(&mut self, now: Time, input: &mut I) -> Option<Time> {
        let woke = self.state.step_commands(now, input);
        self.refresh();
        woke
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> SM<Down<Control>> for SocketStream<B, N> {
    fn step<I: Source<Down<Control>>>(&mut self, now: Time, input: &mut I) -> Option<Time> {
        if let Some(Down(control)) = input.next() {
            self.control(control);
            Some(now)
        } else {
            None
        }
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> Source<Up<Event<B>>> for SocketStream<B, N> {
    fn next(&mut self) -> Option<Up<Event<B>>> {
        match self.give() {
            Some(event) => Some(Up(event)),
            None => None,
        }
    }

    fn front(&self) -> Option<&Up<Event<B>>> {
        match &self.shown {
            Some(event) => Some(event),
            None => None,
        }
    }

    fn discard(&mut self) {
        let _ = self.give();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        match &self.shown {
            Some(Up(Event::Data { span })) => (span.bytes(), &[]),
            _ => (&[], &[]),
        }
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> Holds<Up<Event<B>>> for SocketStream<B, N> {
    fn holds(&self) -> bool {
        self.holds()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{collections::VecDeque, vec, vec::Vec};

    struct VecMake;

    impl MakeBuffer<Vec<u8>> for VecMake {
        fn alloc(&mut self, len: usize) -> Option<Vec<u8>> {
            Some(vec![0u8; len])
        }
    }

    struct MockSocket {
        tx: Vec<u8>,
        tx_limit: usize,
        rx: VecDeque<u8>,
        peer_fin: bool,
        local_close_calls: usize,
        abort_calls: usize,
        closed: bool,
        send_closed: bool,
    }

    impl MockSocket {
        fn open(tx_limit: usize) -> Self {
            Self {
                tx: Vec::new(),
                tx_limit,
                rx: VecDeque::new(),
                peer_fin: false,
                local_close_calls: 0,
                abort_calls: 0,
                closed: false,
                send_closed: false,
            }
        }
    }

    impl TcpSocketFacade for MockSocket {
        fn recv_ready(&self) -> usize {
            if self.closed { 0 } else { self.rx.len() }
        }

        fn recv_data(&mut self, buf: &mut [u8]) -> RecvOutcome {
            if self.closed {
                return RecvOutcome::Reset;
            }
            if !self.rx.is_empty() {
                let n = buf.len().min(self.rx.len());
                for slot in &mut buf[..n] {
                    *slot = self.rx.pop_front().unwrap();
                }
                return RecvOutcome::Data(n);
            }
            if self.peer_fin {
                RecvOutcome::Finished
            } else {
                RecvOutcome::Empty
            }
        }

        fn send_data(&mut self, data: &[u8]) -> SendOutcome {
            if self.closed | self.send_closed {
                return SendOutcome::Closed;
            }
            if self.tx_limit == 0 {
                return SendOutcome::Full;
            }
            let n = data.len().min(self.tx_limit);
            self.tx.extend_from_slice(&data[..n]);
            self.tx_limit -= n;
            SendOutcome::Sent(n)
        }

        fn close(&mut self) {
            self.local_close_calls += 1;
            self.send_closed = true;
        }

        fn abort(&mut self) {
            self.abort_calls += 1;
            self.closed = true;
            self.send_closed = true;
        }

        fn is_closed(&self) -> bool {
            self.closed
        }
    }

    fn span(bytes: &[u8]) -> Octets<Vec<u8>> {
        Octets::new(bytes.to_vec())
    }

    #[test]
    fn write_and_partial_send_preserve_every_byte_under_backpressure() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 8, 16).unwrap();
        let mut sock = MockSocket::open(3);
        let mut make = VecMake;

        assert!(
            stream
                .take(Command::Write {
                    span: span(b"abcdefgh")
                })
                .is_ok()
        );
        assert_eq!(stream.charged_send(), 8);

        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(sock.tx, b"abc");
        assert_eq!(stream.charged_send(), 8);

        assert!(!stream.drive(&mut sock, &mut make));
        assert_eq!(sock.tx, b"abc");

        sock.tx_limit = 2;
        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(sock.tx, b"abcde");
        assert_eq!(stream.charged_send(), 8);

        sock.tx_limit = 10;
        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(sock.tx, b"abcdefgh");
        assert_eq!(stream.charged_send(), 0);
    }

    #[test]
    fn finish_write_waits_for_all_writes_and_close_before_write_finished() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 8, 16).unwrap();
        let mut sock = MockSocket::open(2);
        let mut make = VecMake;

        assert!(
            stream
                .take(Command::Write {
                    span: span(b"hello")
                })
                .is_ok()
        );
        assert!(stream.take(Command::FinishWrite).is_ok());
        assert!(stream.give().is_none());

        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(sock.tx, b"he");
        assert_eq!(sock.local_close_calls, 0);
        assert!(stream.give().is_none());

        sock.tx_limit = 10;
        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(sock.tx, b"hello");
        assert_eq!(sock.local_close_calls, 1);
        assert!(matches!(stream.give(), Some(Event::WriteFinished)));
        assert!(stream.give().is_none());
        assert!(!stream.is_closed());
    }

    #[test]
    fn close_emits_write_finished_then_closed_and_becomes_terminal() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 8, 16).unwrap();
        let mut sock = MockSocket::open(16);
        let mut make = VecMake;

        assert!(stream.take(Command::Write { span: span(b"bye") }).is_ok());
        assert!(stream.take(Command::Close).is_ok());
        assert!(stream.give().is_none());

        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(sock.tx, b"bye");
        assert_eq!(sock.local_close_calls, 1);
        assert_eq!(sock.abort_calls, 0);

        assert!(matches!(stream.give(), Some(Event::WriteFinished)));
        assert!(!stream.is_closed());
        assert!(matches!(stream.give(), Some(Event::Closed)));
        assert!(stream.is_closed());
        assert!(stream.give().is_none());

        sock.closed = true;
        assert!(!stream.drive(&mut sock, &mut make));
        assert!(stream.give().is_none());
    }

    #[test]
    fn abort_calls_socket_abort_and_emits_closed_without_write_finished() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 8, 16).unwrap();
        let mut sock = MockSocket::open(0);
        let mut make = VecMake;

        assert!(
            stream
                .take(Command::Write {
                    span: span(b"unsent")
                })
                .is_ok()
        );
        assert!(stream.take(Command::Abort).is_ok());
        assert_eq!(stream.charged_send(), 0);

        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(sock.abort_calls, 1);
        assert_eq!(sock.local_close_calls, 0);
        assert!(matches!(stream.give(), Some(Event::Closed)));
        assert!(stream.is_closed());
        assert!(stream.give().is_none());
    }

    #[test]
    fn peer_fin_delivers_all_buffered_data_before_ended_normal() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 4, 16).unwrap();
        let mut sock = MockSocket::open(16);
        let mut make = VecMake;

        sock.rx.extend(b"abcdef");
        sock.peer_fin = true;
        assert!(stream.drive(&mut sock, &mut make));

        let mut got = Vec::new();
        while let Some(event) = stream.give() {
            match event {
                Event::Data { span } => got.extend_from_slice(span.bytes()),
                Event::Ended(ReceiveEnd::Normal) => {
                    assert_eq!(got, b"abcdef");
                    assert!(stream.give().is_none());
                    return;
                }
                _ => panic!("unexpected event"),
            }
        }
        panic!("expected Ended(Normal)");
    }

    #[test]
    fn peer_reset_emits_failed_and_clears_queues() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 8, 16).unwrap();
        let mut sock = MockSocket::open(0);
        let mut make = VecMake;

        assert!(
            stream
                .take(Command::Write {
                    span: span(b"data")
                })
                .is_ok()
        );
        sock.closed = true;
        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(stream.charged_send(), 0);
        assert!(matches!(stream.give(), Some(Event::Failed(_))));
        assert!(stream.give().is_none());

        assert!(stream.take(Command::Close).is_ok());
        assert!(matches!(stream.give(), Some(Event::Closed)));
        assert!(stream.is_closed());
    }

    #[test]
    fn normal_bidirectional_close_to_socket_closed_does_not_fail() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 8, 16).unwrap();
        let mut sock = MockSocket::open(16);
        let mut make = VecMake;

        sock.peer_fin = true;
        assert!(stream.drive(&mut sock, &mut make));
        assert!(stream.take(Command::FinishWrite).is_ok());
        assert!(stream.drive(&mut sock, &mut make));

        // Peer ACKs our FIN and TCP moves from LAST-ACK to CLOSED.
        sock.closed = true;
        assert!(!stream.drive(&mut sock, &mut make));

        assert!(matches!(stream.give(), Some(Event::WriteFinished)));
        assert!(matches!(
            stream.give(),
            Some(Event::Ended(ReceiveEnd::Normal))
        ));
        assert!(stream.give().is_none());
    }

    #[test]
    fn close_while_peer_closes_to_socket_closed_does_not_fail() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 8, 16).unwrap();
        let mut sock = MockSocket::open(16);
        let mut make = VecMake;

        assert!(stream.take(Command::Write { span: span(b"ok") }).is_ok());
        assert!(stream.take(Command::Close).is_ok());
        assert!(stream.drive(&mut sock, &mut make));

        // Even if TCP reaches CLOSED before WriteFinished/Closed are pulled,
        // graceful close does not turn into a failure.
        sock.closed = true;
        assert!(!stream.drive(&mut sock, &mut make));
        assert!(matches!(stream.give(), Some(Event::WriteFinished)));
        assert!(matches!(stream.give(), Some(Event::Closed)));
        assert!(stream.give().is_none());
    }

    #[test]
    fn receive_backpressure_leaves_bytes_in_socket_until_drained() {
        let mut stream: SocketStream<Vec<u8>, 2> = SocketStream::new(8, 4, 8).unwrap();
        let mut sock = MockSocket::open(16);
        let mut make = VecMake;

        sock.rx.extend(b"0123456789ab");
        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(stream.charged_recv(), 8);
        assert_eq!(sock.rx.len(), 4);

        assert!(!stream.drive(&mut sock, &mut make));
        assert_eq!(sock.rx.len(), 4);

        let Some(Event::Data { span: first }) = stream.give() else {
            panic!("first chunk");
        };
        assert_eq!(first.bytes(), b"0123");
        assert!(stream.drive(&mut sock, &mut make));
        assert!(sock.rx.is_empty());

        let Some(Event::Data { span: second }) = stream.give() else {
            panic!("second chunk");
        };
        let Some(Event::Data { span: third }) = stream.give() else {
            panic!("third chunk");
        };
        assert_eq!(second.bytes(), b"4567");
        assert_eq!(third.bytes(), b"89ab");
    }

    #[test]
    fn control_is_accepted_even_when_send_queue_is_full() {
        let mut stream: SocketStream<Vec<u8>, 1> = SocketStream::new(4, 4, 4).unwrap();
        let mut sock = MockSocket::open(0);
        let mut make = VecMake;

        assert!(
            stream
                .take(Command::Write {
                    span: span(b"1234")
                })
                .is_ok()
        );
        assert!(!stream.room());
        assert!(Room::<Down<Control>>::room(&stream));

        let mut controls = fictionet_codec::FromIter(core::iter::once(Down(Control::FinishWrite)));
        assert!(SM::<Down<Control>>::step(&mut stream, Time(1), &mut controls).is_some());

        sock.tx_limit = 4;
        assert!(stream.drive(&mut sock, &mut make));
        assert_eq!(sock.tx, b"1234");
        assert_eq!(sock.local_close_calls, 1);
        assert!(matches!(stream.give(), Some(Event::WriteFinished)));
    }

    #[test]
    fn refused_write_returns_span_without_changing_state() {
        let mut stream: SocketStream<Vec<u8>, 1> = SocketStream::new(4, 4, 4).unwrap();
        assert!(stream.take(Command::FinishWrite).is_ok());

        let Err(Command::Write { span: back }) = stream.take(Command::Write { span: span(b"xy") })
        else {
            panic!("write after FinishWrite must be refused");
        };
        assert_eq!(back.bytes(), b"xy");
        assert!(!stream.invalid_input());
        assert!(stream.give().is_none());
    }

    #[test]
    fn sm_invalid_write_marks_invalid_input_and_fails() {
        let mut stream: SocketStream<Vec<u8>, 2> = SocketStream::new(8, 4, 8).unwrap();
        let mut cmds = fictionet_codec::FromIter(core::iter::once(Down(Command::Write {
            span: span(b"oversized"),
        })));
        assert!(SM::<Down<Command<Vec<u8>>>>::step(&mut stream, Time(1), &mut cmds).is_some());
        assert!(stream.invalid_input());
        assert!(matches!(
            stream.give(),
            Some(Event::Failed(Failure { code: 3 }))
        ));
    }

    #[test]
    fn source_front_octets_and_discard_match_next() {
        let mut stream: SocketStream<Vec<u8>, 4> = SocketStream::new(16, 4, 16).unwrap();
        let mut sock = MockSocket::open(16);
        let mut make = VecMake;

        sock.rx.extend(b"xyz");
        sock.peer_fin = true;
        assert!(stream.drive(&mut sock, &mut make));

        assert!(Holds::<Up<Event<Vec<u8>>>>::holds(&stream));
        assert!(matches!(
            Source::<Up<Event<Vec<u8>>>>::front(&stream),
            Some(Up(Event::Data { .. }))
        ));
        assert_eq!(
            Source::<Up<Event<Vec<u8>>>>::octets(&stream),
            (&b"xyz"[..], &[][..])
        );
        Source::<Up<Event<Vec<u8>>>>::discard(&mut stream);

        assert!(matches!(
            Source::<Up<Event<Vec<u8>>>>::front(&stream),
            Some(Up(Event::Ended(ReceiveEnd::Normal)))
        ));
        assert_eq!(
            Source::<Up<Event<Vec<u8>>>>::octets(&stream),
            (&[][..], &[][..])
        );
        let Some(Up(Event::Ended(ReceiveEnd::Normal))) =
            Source::<Up<Event<Vec<u8>>>>::next(&mut stream)
        else {
            panic!("expected Ended(Normal)");
        };
        assert!(!Holds::<Up<Event<Vec<u8>>>>::holds(&stream));
        assert!(Source::<Up<Event<Vec<u8>>>>::front(&stream).is_none());
    }
}
