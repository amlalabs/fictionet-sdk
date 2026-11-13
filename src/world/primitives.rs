//! The core primitives: [`sleep`], [`recv`] and [`send`]. Each is a
//! [`Step`] for any kind of world, holds ids and owned values and no
//! borrow, and is [`Fork`] and [`Audit`].

use std::task::Poll;
use std::time::Duration;

use fictionet_buf::{Audit, Fork};

use super::{Closed, Env, Kind, LinkEnd, Step};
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
#[derive(Debug, Audit, Fork)]
pub struct Sleep {
    until: Until,
}

/// How long a [`Sleep`] waits: from its first step, then until a time.
#[derive(Debug, Audit, Fork)]
enum Until {
    Start(Duration),
    Time(Instant),
}

impl<K: Kind> Step<K> for Sleep {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<()> {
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

/// Waits for the next packet sent to `end`, or for the link to close.
pub fn recv(end: LinkEnd) -> Recv {
    Recv { end }
}

/// The step [`recv`] makes.
#[derive(Debug, Audit, Fork)]
pub struct Recv {
    end: LinkEnd,
}

impl<K: Kind> Step<K> for Recv {
    type Output = Result<Packet, Closed>;

    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<Result<Packet, Closed>> {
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
#[derive(Debug, Audit, Fork)]
pub struct SendPacket {
    end: LinkEnd,
    packet: Option<Packet>,
}

impl<K: Kind> Step<K> for SendPacket {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<()> {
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
