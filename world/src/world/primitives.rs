//! The core primitives: [`sleep`], [`recv`], [`send`] and [`charge`].
//! Each is a [`Step`] for any world, holds ids and owned values and no
//! borrow, and is [`Fork`].

use std::task::Poll;
use std::time::Duration;

use fictionet_buf::Fork;

use super::{Charge, Closed, Env, LinkEnd, Step};
use crate::Packet;
use crate::time::Instant;

/// Waits until `duration` has passed from the time it is first stepped.
/// A zero duration is done at once.
pub fn sleep(duration: Duration) -> Sleep {
    Sleep {
        until: Until::Start(duration),
    }
}

/// The step [`sleep`] makes.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Sleep {
    until: Until,
}

/// How long a [`Sleep`] waits: from its first step, then until a time.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
enum Until {
    Start(Duration),
    Time(Instant),
}

impl<S, P> Step<S, P> for Sleep {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let at = match self.until {
            Until::Start(duration) => {
                // A time past the clock's range is one that never comes.
                let since_start = env.now().since_start().saturating_add(duration);
                Instant::from_since_start(since_start)
            }
            Until::Time(at) => at,
        };
        self.until = Until::Time(at);
        match env.wake_at(at) {
            Ok(()) => Poll::Pending,
            // Not later than now: the time has come.
            Err(_) => Poll::Ready(()),
        }
    }
}

/// A sleep that has started holds the time it waits for; one that has
/// not holds only its duration.
/// A sleep holds a time, and nothing of a budget.
impl fictionet_buf::Audit for Sleep {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

/// A receive holds the name of an end.
impl fictionet_buf::Audit for Recv {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

/// A send holds its packet until the link takes it.
impl fictionet_buf::Audit for SendPacket {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        fictionet_buf::Audit::audit(&self.packet, held);
    }
}

/// A charge under way holds a count of bytes it has not charged yet.
impl fictionet_buf::Audit for Charging {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

impl super::Rebase for Sleep {
    fn rebase(&mut self, basis: &mut super::Basis) {
        if let Until::Time(at) = &mut self.until {
            basis.time(at);
        }
    }
}

/// Waits for the next packet sent to `end`, or for the link to close.
pub fn recv(end: LinkEnd) -> Recv {
    Recv { end }
}

/// The step [`recv`] makes.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Recv {
    end: LinkEnd,
}

impl<S, P> Step<S, P> for Recv {
    type Output = Result<Packet, Closed>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<Packet, Closed>> {
        match env.recv(self.end) {
            Ok(Some(packet)) => Poll::Ready(Ok(packet)),
            Ok(None) => Poll::Pending,
            Err(closed) => Poll::Ready(Err(closed)),
        }
    }
}

/// Sends `packet` from `end`, waiting while the other end's queue has no
/// room for it. A packet sent into a closed link is dropped, and the send
/// is done.
pub fn send(end: LinkEnd, packet: Packet) -> SendPacket {
    SendPacket {
        end,
        packet: Some(packet),
    }
}

/// The step [`send`] makes. It holds the packet until it is sent.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct SendPacket {
    end: LinkEnd,
    packet: Option<Packet>,
}

impl<S, P> Step<S, P> for SendPacket {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let packet = self
            .packet
            .take()
            .expect("a send is not stepped after it is done");
        match env.send(self.end, packet) {
            Ok(()) => Poll::Ready(()),
            Err(packet) => {
                self.packet = Some(packet);
                Poll::Pending
            }
        }
    }
}

/// Waits until `bytes` fit in the proc's budget node, and ends with the
/// [`Charge`] for them: the allocator that waits. A charge larger than
/// the node's whole limit waits until something else, such as the
/// caller's own timer, ends the wait. A cancelled wait holds nothing, so
/// it gives nothing back.
pub fn charge(bytes: usize) -> Charging {
    Charging { bytes }
}

/// The step [`charge`] makes.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Charging {
    bytes: usize,
}

impl<S, P> Step<S, P> for Charging {
    type Output = Charge;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Charge> {
        match env.charge(self.bytes) {
            Some(charge) => Poll::Ready(charge),
            None => Poll::Pending,
        }
    }
}

/// A read names the end it reads.
impl super::Rebase for Recv {
    fn rebase(&mut self, basis: &mut super::Basis) {
        basis.end(&mut self.end);
    }
}

/// A send names the end it sends from.
impl super::Rebase for SendPacket {
    fn rebase(&mut self, basis: &mut super::Basis) {
        basis.end(&mut self.end);
    }
}
