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
use fictionet_interface_byte_stream::{Command, Control, Event, Failure, Octets, ReceiveEnd};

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
    control: Option<Control>,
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
            control: None,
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
    /// takes them. A command the provider cannot take now (`Waits`) is held
    /// and tried again at the next poll; nothing after it goes down first.
    fn down<E, P, N, T, I, C>(&mut self, user: &mut E, provider: &mut P, now: Time)
    where
        E: Source<Down<Command<B>>>,
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
    {
        let mut going = true;
        while going {
            going = if self.out.is_some() {
                self.write_some(provider, now)
            } else if self.control.is_some() {
                self.carry_control(provider, now)
            } else {
                self.next_command(user)
            };
        }
    }

    /// Takes the user's next command and holds it. Whether there was one.
    fn next_command<E>(&mut self, user: &mut E) -> bool
    where
        E: Source<Down<Command<B>>>,
    {
        let Some(Down(command)) = user.next() else {
            return false;
        };
        match command {
            Command::Write { span } => {
                self.out = Some(span);
                self.done = 0;
            }
            Command::FinishWrite => self.control = Some(Control::FinishWrite),
            Command::Close => self.control = Some(Control::Close),
            Command::Abort => self.control = Some(Control::Abort),
        }
        true
    }

    /// Calls the held control: CLOSE for a finish or a close (RFC 9293
    /// 3.9.1.4), ABORT for an abort (3.9.1.6). Taken, it is done; waiting,
    /// it stays held; refused, or on a slot that names no stream, it is
    /// done and the stream is over for the user. Whether more may follow
    /// now.
    fn carry_control<P, N, T, I, C>(&mut self, provider: &mut P, now: Time) -> bool
    where
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
    {
        let Some(control) = self.control else {
            return false;
        };
        let call = match control {
            Control::FinishWrite | Control::Close => Call::Close,
            Control::Abort => Call::Abort,
        };
        match provider.call(now, &self.slot, call) {
            Called::Taken => {
                self.sending = match control {
                    Control::FinishWrite => Sending::Finished,
                    Control::Close | Control::Abort => Sending::Closed,
                };
                self.control = None;
                true
            }
            Called::Waits(_) => false,
            Called::Gone(_) | Called::Refused(_) => {
                self.sending = Sending::Closed;
                self.control = None;
                false
            }
        }
    }

    /// Copies as much of the held write as the front of the free room
    /// takes, and SENDs it. A write with nothing left to send is done. A
    /// SEND the provider cannot take now leaves the write held; a refused
    /// SEND, or one on a slot that names no stream, drops it. Whether more
    /// may follow now.
    fn write_some<P, N, T, I, C>(&mut self, provider: &mut P, now: Time) -> bool
    where
        P: InPlace<S, Info = N> + Calls<S, (), T, I, C>,
    {
        let left = match &self.out {
            Some(out) => out.bytes().len().saturating_sub(self.done),
            None => 0,
        };
        if left == 0 {
            self.out = None;
            return true;
        }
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
        match provider.call(now, &self.slot, call) {
            Called::Taken => {}
            Called::Waits(_) => return false,
            Called::Gone(_) | Called::Refused(_) => {
                self.out = None;
                return false;
            }
        }
        self.done += count;
        if count >= left {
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

#[cfg(test)]
mod tests {
    extern crate std;
    use std::vec::Vec;

    use super::{Make, Over};
    use crate::pipe::{End, Ending, Error, Pipe, Status};
    use crate::{Call, Called, Calls, InPlace};
    use fictionet_codec::{Down, Room, SM, Source, Up};
    use fictionet_core::Time;
    use fictionet_interface_byte_stream::{Command, Event, Octets};

    #[derive(Clone)]
    struct Buf(Vec<u8>);

    impl AsRef<[u8]> for Buf {
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }

    struct Heap;

    impl Make<Buf> for Heap {
        fn make(&mut self, first: &[u8], second: &[u8]) -> Option<Buf> {
            let mut all = first.to_vec();
            all.extend_from_slice(second);
            Some(Buf(all))
        }
    }

    /// A user that gives `commands` down and keeps what comes up.
    struct User {
        commands: Vec<Command<Buf>>,
        data: Vec<u8>,
        ended: bool,
    }

    impl SM<Up<Event<Buf>>> for User {
        fn step<I: Source<Up<Event<Buf>>>>(&mut self, _: Time, inputs: &mut I) -> Option<Time> {
            while let Some(Up(event)) = inputs.next() {
                match event {
                    Event::Data { span } => self.data.extend_from_slice(span.bytes()),
                    Event::Ended(_) => self.ended = true,
                    _ => {}
                }
            }
            None
        }
    }

    impl Room<Up<Event<Buf>>> for User {
        fn room(&self) -> bool {
            true
        }
    }

    impl Source<Down<Command<Buf>>> for User {
        fn next(&mut self) -> Option<Down<Command<Buf>>> {
            if self.commands.is_empty() {
                None
            } else {
                Some(Down(self.commands.remove(0)))
            }
        }
    }

    /// The pipe, answering the first `waits` calls on end `A` with `Waits`.
    struct Slow {
        pipe: Pipe<16>,
        waits: usize,
    }

    impl InPlace<End> for Slow {
        type Info = Status;
        fn readable(&self, slot: &End) -> (&[u8], &[u8]) {
            self.pipe.readable(slot)
        }
        fn readable_front_mut(&mut self, slot: &End) -> Option<&mut [u8]> {
            self.pipe.readable_front_mut(slot)
        }
        fn writable_front_mut(&mut self, slot: &End) -> Option<&mut [u8]> {
            self.pipe.writable_front_mut(slot)
        }
        fn room(&self, slot: &End) -> usize {
            InPlace::room(&self.pipe, slot)
        }
        fn ready(&self, slot: &End) -> u64 {
            self.pipe.ready(slot)
        }
        fn status(&self, slot: &End) -> Option<Status> {
            InPlace::status(&self.pipe, slot)
        }
    }

    impl Calls<End, (), (), Status, Error> for Slow {
        fn takes(&self, slot: &End, call: &Call<()>) -> bool {
            self.pipe.takes(slot, call)
        }
        fn call(&mut self, now: Time, slot: &End, call: Call<()>) -> Called<Call<()>, Error> {
            if matches!(slot, End::A) && self.waits > 0 {
                self.waits -= 1;
                return Called::Waits(call);
            }
            self.pipe.call(now, slot, call)
        }
        fn set(&mut self, now: Time, slot: &End, settings: ()) -> Called<(), Error> {
            self.pipe.set(now, slot, settings)
        }
        fn status(&mut self, now: Time, slot: &End) -> Result<Status, Error> {
            Calls::status(&mut self.pipe, now, slot)
        }
    }

    fn user(commands: Vec<Command<Buf>>) -> User {
        User {
            commands,
            data: Vec::new(),
            ended: false,
        }
    }

    fn write(octets: &[u8]) -> Command<Buf> {
        Command::Write {
            span: Octets::new(Buf(octets.to_vec())),
        }
    }

    #[test]
    fn a_waiting_write_and_close_are_held_not_lost() {
        let mut slow = Slow {
            pipe: Pipe::new(),
            waits: 2,
        };
        let mut writer = user(std::vec![write(b"abc"), Command::FinishWrite]);
        let mut reader = user(Vec::new());
        let mut a = Over::<End, Buf>::new(End::A, 8);
        let mut b = Over::<End, Buf>::new(End::B, 8);
        for now in 0..4 {
            a.poll(&mut writer, &mut slow, &mut Heap, Time(now));
            b.poll(&mut reader, &mut slow, &mut Heap, Time(now));
        }
        assert_eq!(reader.data, b"abc");
        assert!(reader.ended);
        let ending = InPlace::status(&slow.pipe, &End::B).map(|s| s.ending);
        assert!(matches!(ending, Some(Ending::Ended)));
    }

    #[test]
    fn an_empty_write_does_not_stop_what_follows() {
        let mut pipe = Pipe::<16>::new();
        let mut writer = user(std::vec![write(b""), write(b"x"), Command::FinishWrite]);
        let mut reader = user(Vec::new());
        let mut a = Over::<End, Buf>::new(End::A, 8);
        let mut b = Over::<End, Buf>::new(End::B, 8);
        a.poll(&mut writer, &mut pipe, &mut Heap, Time(0));
        b.poll(&mut reader, &mut pipe, &mut Heap, Time(0));
        assert_eq!(reader.data, b"x");
        assert!(reader.ended);
    }
}
