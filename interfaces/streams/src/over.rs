//! One stream of this interface under a user of the byte-stream interface
//! (`fictionet-interface-byte-stream`): HTTP/1, TLS, SSH, Modbus, DNS over
//! TCP.
//!
//! The user is any machine of the byte-stream interface: it takes
//! [`Event`]s from below (`SM<Up<Event<B>>>`, with `Room` for one more)
//! and gives [`Command`]s down (`Source<Down<Command<B>>>`). The stream is
//! any provider of [`InPlace`] and [`Calls`] on the slot [`Over`] names: a
//! TCP connection, a TLS connection's plaintext, a QUIC stream, a test
//! [`Pipe`](crate::pipe::Pipe).
//!
//! [`Over::poll`] moves what is ready:
//! - Up, one piece at a time while the user has room: the ready octets,
//!   read where they sit, at most `segment` of them, copied once into a
//!   buffer the world makes ([`Make`]); RECEIVE of exactly those octets;
//!   once the provider took it, the piece goes up as [`Event::Data`]. So the
//!   user is handed exactly the octets the provider took RECEIVEs of, in
//!   order.
//! - The end: once STATUS says the receiving direction ended
//!   ([`Ending::ended`]) and no octet is ready, [`Event::Ended`], once.
//! - What became of the stream: once the user's finish left the send
//!   buffer, [`Event::WriteFinished`]; once the slot names no stream,
//!   [`Event::Closed`] after the user's close, [`Event::Failed`] otherwise.
//! - Down, in order, while the provider takes them: a write is copied once
//!   into the front of the send buffer's free room and SENT; `FinishWrite`
//!   and `Close` are CLOSE (RFC 9293 3.9.1.4); `Abort` is ABORT (3.9.1.6).

use crate::{Call, Called, Calls, InPlace};
use fictionet_codec::{Down, Room, SM, Source, Up};
use fictionet_core::Time;
use fictionet_interface_byte_stream::{Command, Event, Failure, Octets, ReceiveEnd};

/// The world's buffers.
pub trait Make<B> {
    /// A buffer holding `first` then `second`; `None` when the world has
    /// none.
    fn make(&mut self, first: &[u8], second: &[u8]) -> Option<B>;
}

/// What [`Over`] reads of STATUS's answer.
pub trait Ending {
    /// The receiving direction ended: no octet follows those ready now.
    fn ended(&self) -> bool;
    /// How many octets the user sent that are still in the send buffer.
    fn queued(&self) -> u64;
}

/// One item for a machine's `step`.
struct One<T>(Option<T>);

impl<T> Source<T> for One<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }
}

/// What the user asked of the sending half.
#[derive(Clone, Copy)]
pub enum Sending {
    /// Writes go on.
    Open,
    /// The user finished writing; CLOSE was called.
    Finished,
    /// The user closed or aborted the stream.
    Closed,
}

/// What the user was told of the stream's end.
#[derive(Clone, Copy)]
pub enum Told {
    /// Nothing yet.
    Nothing,
    /// The receiving direction ended.
    Ended,
    /// The stream is gone.
    Gone,
}

/// Whether the user was told its finish left the send buffer.
#[derive(Clone, Copy)]
pub enum Finish {
    /// Not yet.
    Untold,
    /// `WriteFinished` went up.
    Told,
}

/// One stream, on slot `S`, under a user whose buffers are `B`.
pub struct Over<S, B> {
    slot: S,
    out: Option<Octets<B>>,
    done: usize,
    segment: usize,
    sending: Sending,
    told: Told,
    finish: Finish,
}

impl<S, B: AsRef<[u8]> + Clone> Over<S, B> {
    /// The stream on `slot`, handing the user pieces of at most `segment`
    /// octets (the segment limit both sides agreed).
    #[must_use]
    pub const fn new(slot: S, segment: usize) -> Self {
        Self {
            slot,
            out: None,
            done: 0,
            segment,
            sending: Sending::Open,
            told: Told::Nothing,
            finish: Finish::Untold,
        }
    }

    /// The stream's slot.
    pub const fn slot(&self) -> &S {
        &self.slot
    }

    /// One poll: the ready octets up, the end, what became of the stream,
    /// and the user's writes and controls down. Answers how many octets
    /// went up.
    pub fn poll<E, P, M, N, T, I, C>(
        &mut self,
        user: &mut E,
        provider: &mut P,
        make: &mut M,
        now: Time,
    ) -> u64
    where
        E: SM<Up<Event<B>>> + Room<Up<Event<B>>> + Source<Down<Command<B>>>,
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
        N: Ending,
        M: Make<B>,
    {
        let taken = self.up(user, provider, make, now);
        self.end(user, provider, now);
        self.report(user, provider, now);
        self.down(user, provider, now);
        taken
    }

    /// The ready octets up, one piece at a time while the user has room.
    fn up<E, P, M, N, T, I, C>(
        &self,
        user: &mut E,
        provider: &mut P,
        make: &mut M,
        now: Time,
    ) -> u64
    where
        E: SM<Up<Event<B>>> + Room<Up<Event<B>>>,
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
        M: Make<B>,
    {
        let mut taken: u64 = 0;
        let mut going = true;
        while going {
            let count = self.piece(user, provider, make, now);
            taken += count;
            going = count != 0;
        }
        taken
    }

    /// One piece: the first ready octets, at most `segment`, in the
    /// world's buffer; RECEIVE of them; once taken, up. Answers how many.
    fn piece<E, P, M, N, T, I, C>(
        &self,
        user: &mut E,
        provider: &mut P,
        make: &mut M,
        now: Time,
    ) -> u64
    where
        E: SM<Up<Event<B>>> + Room<Up<Event<B>>>,
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
        M: Make<B>,
    {
        if !user.room() {
            return 0;
        }
        let Some((bytes, count)) = self.cut(provider, make) else {
            return 0;
        };
        let call = Call::Receive {
            count: count as u64,
        };
        let answer = provider.call(now, &self.slot, call);
        if !matches!(answer, Called::Taken) {
            return 0;
        }
        let event = Event::Data {
            span: Octets::new(bytes),
        };
        let _ = user.step(now, &mut One(Some(Up(event))));
        count as u64
    }

    /// The first ready octets, at most `segment`, copied into a buffer of
    /// the world's, with how many; `None` when none are ready or the world
    /// has no buffer.
    fn cut<P, M, N>(&self, provider: &P, make: &mut M) -> Option<(B, usize)>
    where
        P: InPlace<S, Info = N>,
        M: Make<B>,
    {
        let (first, second) = provider.readable(&self.slot);
        let total = first.len() + second.len();
        let count = if total < self.segment {
            total
        } else {
            self.segment
        };
        if count == 0 {
            return None;
        }
        let buffer = if count <= first.len() {
            make.make(&first[..count], &second[..0])
        } else {
            make.make(first, &second[..count - first.len()])
        };
        match buffer {
            Some(bytes) => Some((bytes, count)),
            None => None,
        }
    }

    /// Tells the user once that the receiving direction ended, when STATUS
    /// says so and no octet is ready.
    fn end<E, P, N>(&mut self, user: &mut E, provider: &P, now: Time)
    where
        E: SM<Up<Event<B>>> + Room<Up<Event<B>>>,
        P: InPlace<S, Info = N>,
        N: Ending,
    {
        let told = self.told;
        if !matches!(told, Told::Nothing) {
            return;
        }
        let ended = match provider.status(&self.slot) {
            Some(info) => info.ended(),
            None => false,
        };
        if !ended {
            return;
        }
        let (first, second) = provider.readable(&self.slot);
        if first.len() + second.len() != 0 {
            return;
        }
        if !user.room() {
            return;
        }
        let _ = user.step(now, &mut One(Some(Up(Event::Ended(ReceiveEnd::Normal)))));
        self.told = Told::Ended;
    }

    /// Tells the user what became of the stream: its finish left the send
    /// buffer, or the slot names no stream.
    fn report<E, P, N>(&mut self, user: &mut E, provider: &P, now: Time)
    where
        E: SM<Up<Event<B>>> + Room<Up<Event<B>>>,
        P: InPlace<S, Info = N>,
        N: Ending,
    {
        match provider.status(&self.slot) {
            Some(info) => self.report_finish(user, now, info.queued()),
            None => self.report_gone(user, now),
        }
    }

    /// `WriteFinished` once the user's finish left the send buffer.
    fn report_finish<E>(&mut self, user: &mut E, now: Time, queued: u64)
    where
        E: SM<Up<Event<B>>> + Room<Up<Event<B>>>,
    {
        let sending = self.sending;
        let finish = self.finish;
        if !matches!(sending, Sending::Finished) {
            return;
        }
        if matches!(finish, Finish::Told) {
            return;
        }
        if queued != 0 {
            return;
        }
        if !user.room() {
            return;
        }
        let _ = user.step(now, &mut One(Some(Up(Event::WriteFinished))));
        self.finish = Finish::Told;
    }

    /// The slot names no stream: `Closed` after the user's close, `Failed`
    /// otherwise (a reset, RFC 9293 3.10.7.4: "connection reset").
    fn report_gone<E>(&mut self, user: &mut E, now: Time)
    where
        E: SM<Up<Event<B>>> + Room<Up<Event<B>>>,
    {
        let told = self.told;
        if matches!(told, Told::Gone) {
            return;
        }
        if !user.room() {
            return;
        }
        let sending = self.sending;
        let event = if matches!(sending, Sending::Closed) {
            Event::Closed
        } else {
            Event::Failed(Failure { code: 0 })
        };
        let _ = user.step(now, &mut One(Some(Up(event))));
        self.told = Told::Gone;
    }

    /// The user's writes and controls down, in order, while the provider
    /// takes them.
    fn down<E, P, N, T, I, C>(&mut self, user: &mut E, provider: &mut P, now: Time)
    where
        E: Source<Down<Command<B>>>,
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
    {
        let mut going = true;
        while going {
            going = if self.out.is_none() {
                self.next_command(user, provider, now)
            } else {
                self.write_some(provider, now)
            };
        }
    }

    /// Takes the user's next command: a write is kept to copy, a control is
    /// called. Whether another may follow now.
    fn next_command<E, P, N, T, I, C>(&mut self, user: &mut E, provider: &mut P, now: Time) -> bool
    where
        E: Source<Down<Command<B>>>,
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
    {
        let Some(Down(command)) = user.next() else {
            return false;
        };
        match command {
            Command::Write { span } => {
                self.out = Some(span);
                self.done = 0;
            }
            Command::FinishWrite => {
                let _ = provider.call(now, &self.slot, Call::Close);
                self.sending = Sending::Finished;
            }
            Command::Close => {
                let _ = provider.call(now, &self.slot, Call::Close);
                self.sending = Sending::Closed;
            }
            Command::Abort => {
                let _ = provider.call(now, &self.slot, Call::Abort);
                self.sending = Sending::Closed;
            }
        }
        true
    }

    /// Copies as much of the held write as the front of the free room
    /// takes, and SENDs it. Whether more may follow now.
    fn write_some<P, N, T, I, C>(&mut self, provider: &mut P, now: Time) -> bool
    where
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
    {
        let count = match &self.out {
            Some(out) => match provider.writable_front_mut(&self.slot) {
                Some(room) => copy_part(room, out.bytes(), self.done),
                None => 0,
            },
            None => 0,
        };
        if count == 0 {
            return false;
        }
        let call = Call::Send {
            count: count as u64,
            params: (),
        };
        let sent = provider.call(now, &self.slot, call);
        if !matches!(sent, Called::Taken) {
            self.out = None;
            return false;
        }
        self.done += count;
        let length = match &self.out {
            Some(out) => out.len(),
            None => 0,
        };
        if self.done >= length {
            self.out = None;
        }
        true
    }
}

/// Copies `bytes` from `done` into the front of `room`, as many as fit.
/// Answers how many.
fn copy_part(room: &mut [u8], bytes: &[u8], done: usize) -> usize {
    if done >= bytes.len() {
        return 0;
    }
    let left = bytes.len() - done;
    let count = if left < room.len() { left } else { room.len() };
    room[..count].copy_from_slice(&bytes[done..done + count]);
    count
}
