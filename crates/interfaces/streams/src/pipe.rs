//! An in-memory pipe: one stream with two ends, a provider of [`InPlace`]
//! and [`Calls`] on each.
//!
//! What end `A` sends, end `B` reads, and the other way round: each
//! direction is a ring of `N` octets. Octets are read and written in place,
//! as the interface has them. RECEIVE frees the octets the reader took;
//! SEND makes the octets the writer put in the free room ready at the other
//! end, after the octets ready there. CLOSE ends the writer's direction:
//! once the reader has taken every octet, STATUS says the direction ended.
//! ABORT ends the stream for both ends; every later call is answered as on
//! a slot that names no stream.
//!
//! It is the test provider the proofs run engines over: it keeps the stream
//! promises, in order, with nothing lost and nothing twice.

// The proofs are `crates/interfaces/streams/verification/StreamsPipe.lean`.

use crate::over::Ending as Ends;
use crate::{Call, Called, Calls, InPlace};
use fictionet_core::Time;

/// One end of a [`Pipe`]: the slot its calls name.
#[derive(Clone, Copy)]
pub enum End {
    /// The first end.
    A,
    /// The second end.
    B,
}

/// Whether a direction's writer has closed it.
#[derive(Clone, Copy)]
pub enum Writing {
    /// Writes go on.
    Open,
    /// The writer gave CLOSE: it sends nothing more.
    Closed,
}

/// Whether the stream is there.
#[derive(Clone, Copy)]
pub enum Life {
    /// Both ends may call.
    Open,
    /// An end gave ABORT: the stream is gone.
    Aborted,
}

/// Whether a direction ended, as STATUS reads it.
#[derive(Clone, Copy, Debug)]
pub enum Ending {
    /// The writer may send more.
    Open,
    /// The writer closed: what is ready now is all that will come.
    Ended,
}

/// STATUS's answer on one end.
#[derive(Clone, Copy, Debug)]
pub struct Status {
    /// Octets ready to read at this end.
    pub ready: u64,
    /// Octets this end sent that the other end has not taken.
    pub queued: u64,
    /// Whether the direction toward this end ended.
    pub ending: Ending,
}

impl Ends for Status {
    fn ended(&self) -> bool {
        matches!(self.ending, Ending::Ended)
    }

    fn queued(&self) -> u64 {
        self.queued
    }
}

/// Why a call was not carried out.
#[derive(Clone, Copy, Debug)]
pub enum Error {
    /// The stream was aborted: the slot names no stream.
    Gone,
    /// SEND or CLOSE after this end closed (RFC 9293 3.10: "error:
    /// connection closing").
    Closing,
    /// SEND of more octets than the free room the writer was shown.
    Room,
    /// RECEIVE of more octets than are ready.
    Ready,
}

/// One direction: a ring of `N` octets, `held` of them ready from `start`.
pub struct Ring<const N: usize> {
    octets: [u8; N],
    start: usize,
    held: usize,
    writing: Writing,
}

impl<const N: usize> Ring<N> {
    /// An empty, open direction.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            octets: [0; N],
            start: 0,
            held: 0,
            writing: Writing::Open,
        }
    }

    /// The ready octets: from `start` to the ring's end, then from its
    /// start.
    fn readable(&self) -> (&[u8], &[u8]) {
        let to_end = N - self.start;
        if self.held <= to_end {
            let stop = self.start + self.held;
            return (&self.octets[self.start..stop], &self.octets[..0]);
        }
        let wrapped = self.held - to_end;
        (&self.octets[self.start..N], &self.octets[..wrapped])
    }

    /// The first part of the ready octets, to change in place.
    fn readable_front_mut(&mut self) -> Option<&mut [u8]> {
        if self.held == 0 {
            return None;
        }
        let to_end = N - self.start;
        if self.held <= to_end {
            let stop = self.start + self.held;
            return Some(&mut self.octets[self.start..stop]);
        }
        Some(&mut self.octets[self.start..N])
    }

    /// Where the free room starts after the ready octets, and how long it
    /// runs before the ring's end or the ready octets.
    const fn free_front(&self) -> (usize, usize) {
        let to_end = N - self.start;
        if self.held < to_end {
            let tail = self.start + self.held;
            return (tail, N - tail);
        }
        let tail = self.held - to_end;
        (tail, self.start - tail)
    }

    /// The front of the free room, where the writer puts its next SEND's
    /// octets.
    fn writable_front_mut(&mut self) -> Option<&mut [u8]> {
        if self.held == 0 {
            self.start = 0;
        }
        if self.held >= N {
            return None;
        }
        let (tail, length) = self.free_front();
        let stop = tail + length;
        Some(&mut self.octets[tail..stop])
    }

    /// SEND of the first `count` octets of the free room's front.
    const fn send(&mut self, count: u64) -> Option<Error> {
        if matches!(self.writing, Writing::Closed) {
            return Some(Error::Closing);
        }
        if self.held >= N {
            return Some(Error::Room);
        }
        let (_, length) = self.free_front();
        if count > length as u64 {
            return Some(Error::Room);
        }
        self.held += count as usize;
        None
    }

    /// RECEIVE of the first `count` ready octets.
    const fn receive(&mut self, count: u64) -> Option<Error> {
        if count > self.held as u64 {
            return Some(Error::Ready);
        }
        let taken = count as usize;
        let to_end = N - self.start;
        if taken < to_end {
            self.start += taken;
        } else {
            self.start = taken - to_end;
        }
        self.held -= taken;
        None
    }

    /// CLOSE: the writer sends nothing more.
    const fn close(&mut self) -> Option<Error> {
        if matches!(self.writing, Writing::Closed) {
            return Some(Error::Closing);
        }
        self.writing = Writing::Closed;
        None
    }

    /// Empties the ring (ABORT).
    const fn clear(&mut self) {
        self.start = 0;
        self.held = 0;
    }
}

impl<const N: usize> Default for Ring<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// The direction `end` writes into.
const fn outgoing(end: End) -> usize {
    match end {
        End::A => 0,
        End::B => 1,
    }
}

/// The direction `end` reads from.
const fn incoming(end: End) -> usize {
    match end {
        End::A => 1,
        End::B => 0,
    }
}

/// An in-memory stream: what end `A` sends goes to end `B`, and the other
/// way, each direction a ring of `N` octets.
pub struct Pipe<const N: usize> {
    rings: [Ring<N>; 2],
    life: Life,
}

impl<const N: usize> Pipe<N> {
    /// An open pipe with both directions empty.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            rings: [Ring::new(), Ring::new()],
            life: Life::Open,
        }
    }

    /// Whether the stream was aborted.
    const fn aborted(&self) -> bool {
        matches!(self.life, Life::Aborted)
    }

    /// STATUS's answer on `end`.
    const fn info(&self, end: End) -> Status {
        let held = self.rings[incoming(end)].held;
        let queued = self.rings[outgoing(end)].held;
        let ending = match self.rings[incoming(end)].writing {
            Writing::Open => Ending::Open,
            Writing::Closed => Ending::Ended,
        };
        Status {
            ready: held as u64,
            queued: queued as u64,
            ending,
        }
    }

    /// Carries out `call` on `end` of a stream that is there.
    const fn serve(&mut self, end: End, call: &Call<()>) -> Option<Error> {
        match call {
            Call::Send { count, .. } => self.rings[outgoing(end)].send(*count),
            Call::Receive { count } => self.rings[incoming(end)].receive(*count),
            Call::Close => self.rings[outgoing(end)].close(),
            Call::Abort => {
                self.rings[0].clear();
                self.rings[1].clear();
                self.life = Life::Aborted;
                None
            }
        }
    }
}

impl<const N: usize> Default for Pipe<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> InPlace<End> for Pipe<N> {
    type Info = Status;

    fn readable(&self, slot: &End) -> (&[u8], &[u8]) {
        let end = *slot;
        if self.aborted() {
            return (&self.rings[0].octets[..0], &self.rings[0].octets[..0]);
        }
        self.rings[incoming(end)].readable()
    }

    fn readable_front_mut(&mut self, slot: &End) -> Option<&mut [u8]> {
        let end = *slot;
        if self.aborted() {
            return None;
        }
        self.rings[incoming(end)].readable_front_mut()
    }

    fn writable_front_mut(&mut self, slot: &End) -> Option<&mut [u8]> {
        let end = *slot;
        if self.aborted() {
            return None;
        }
        self.rings[outgoing(end)].writable_front_mut()
    }

    fn room(&self, slot: &End) -> usize {
        let end = *slot;
        if self.aborted() {
            return 0;
        }
        N - self.rings[outgoing(end)].held
    }

    fn ready(&self, slot: &End) -> u64 {
        let end = *slot;
        if self.aborted() {
            return 0;
        }
        self.rings[incoming(end)].held as u64
    }

    fn status(&self, slot: &End) -> Option<Status> {
        let end = *slot;
        if self.aborted() {
            return None;
        }
        Some(self.info(end))
    }
}

impl<const N: usize> Calls<End, (), (), Status, Error> for Pipe<N> {
    fn takes(&self, _slot: &End, _call: &Call<()>) -> bool {
        true
    }

    fn call(&mut self, _now: Time, slot: &End, call: Call<()>) -> Called<Call<()>, Error> {
        let end = *slot;
        if self.aborted() {
            return Called::Gone(Error::Gone);
        }
        match self.serve(end, &call) {
            None => Called::Taken,
            Some(error) => Called::Refused(error),
        }
    }

    fn set(&mut self, _now: Time, _slot: &End, _settings: ()) -> Called<(), Error> {
        if self.aborted() {
            return Called::Gone(Error::Gone);
        }
        Called::Taken
    }

    fn status(&mut self, _now: Time, slot: &End) -> Result<Status, Error> {
        let end = *slot;
        if self.aborted() {
            return Err(Error::Gone);
        }
        Ok(self.info(end))
    }
}

#[cfg(test)]
mod tests {
    use super::{End, Ending, Pipe};
    use crate::{Call, Called, Calls, InPlace};
    use fictionet_core::Time;

    fn write(pipe: &mut Pipe<8>, end: End, octets: &[u8]) -> bool {
        let Some(room) = pipe.writable_front_mut(&end) else {
            return false;
        };
        if room.len() < octets.len() {
            return false;
        }
        room[..octets.len()].copy_from_slice(octets);
        let count = octets.len() as u64;
        matches!(
            pipe.call(Time::ZERO, &end, Call::Send { count, params: () }),
            Called::Taken
        )
    }

    fn read(pipe: &mut Pipe<8>, end: End, count: usize, out: &mut [u8; 16]) -> usize {
        let (first, second) = pipe.readable(&end);
        let mut all = [0u8; 16];
        all[..first.len()].copy_from_slice(first);
        all[first.len()..first.len() + second.len()].copy_from_slice(second);
        let ready = first.len() + second.len();
        let taken = count.min(ready);
        out[..taken].copy_from_slice(&all[..taken]);
        let answer = pipe.call(
            Time::ZERO,
            &end,
            Call::Receive {
                count: taken as u64,
            },
        );
        assert!(matches!(answer, Called::Taken));
        taken
    }

    #[test]
    fn octets_cross_in_order_and_wrap() {
        let mut pipe = Pipe::<8>::new();
        let mut out = [0u8; 16];
        assert!(write(&mut pipe, End::A, b"abcde"));
        assert_eq!(read(&mut pipe, End::B, 3, &mut out), 3);
        assert_eq!(&out[..3], b"abc");
        assert!(write(&mut pipe, End::A, b"fgh"));
        // The free room's front now runs from the ring's start.
        assert!(write(&mut pipe, End::A, b"ij"));
        assert_eq!(pipe.ready(&End::B), 7);
        let (first, second) = pipe.readable(&End::B);
        assert_eq!(first, b"defgh");
        assert_eq!(second, b"ij");
        assert_eq!(read(&mut pipe, End::B, 16, &mut out), 7);
        assert_eq!(&out[..7], b"defghij");
        assert_eq!(pipe.ready(&End::A), 0);
    }

    #[test]
    fn refuses_what_breaks_the_stream() {
        let mut pipe = Pipe::<8>::new();
        assert!(matches!(
            pipe.call(Time::ZERO, &End::B, Call::Receive { count: 1 }),
            Called::Refused(super::Error::Ready)
        ));
        assert!(matches!(
            pipe.call(
                Time::ZERO,
                &End::A,
                Call::Send {
                    count: 9,
                    params: ()
                }
            ),
            Called::Refused(super::Error::Room)
        ));
        assert!(write(&mut pipe, End::A, b"x"));
        assert!(matches!(
            pipe.call(Time::ZERO, &End::A, Call::Close),
            Called::Taken
        ));
        assert!(!write(&mut pipe, End::A, b"y"));
        let status = InPlace::status(&pipe, &End::B).map(|s| s.ending);
        assert!(matches!(status, Some(Ending::Ended)));
        assert!(matches!(
            pipe.call(Time::ZERO, &End::B, Call::Abort),
            Called::Taken
        ));
        assert!(InPlace::status(&pipe, &End::A).is_none());
        assert!(matches!(
            pipe.call(Time::ZERO, &End::A, Call::Receive { count: 0 }),
            Called::Gone(super::Error::Gone)
        ));
    }
}
