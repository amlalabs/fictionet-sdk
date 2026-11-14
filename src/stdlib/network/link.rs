//! Packet delays, rate limits, and filters.
//!
//! [`Shaper`] is an element of a [`Fabric`](super::net::Fabric) that
//! delays packets or limits their rate between two ends. The rest of this
//! module starts tasks that forward packets between link ends with
//! caller-selected filtering. None of it parses or writes protocol
//! messages, implements sessions or services, or encrypts traffic.

use std::collections::VecDeque;

use fictionet::PACKET_COST;
use fictionet::time::{Duration, Instant};
use fictionet::Packet;

use super::net::{Element, Ending, Out, Plug, Role, TURN};
use fictionet::world::{Charge, Room};
use fictionet_buf::Fork;

/// A link with fixed latency, or a slow link with a queue, between two
/// ends of a fabric: an element whose end in [`Role::Attachment`] is the
/// inner side, such as a sandbox, and whose end in [`Role::Gateway`] is
/// the way out. A packet that comes in at one side leaves at the other
/// once the shaper lets it go. Each direction has its own queue, and,
/// for a bottleneck, its own rate.
///
/// A [`delay`](Shaper::delay) makes every destination feel far away. Each
/// packet is delayed on its own: ten packets sent together all arrive
/// `by` later, together. So a round trip through a delay of 50 ms takes
/// 100 ms. A delay also caps how fast one TCP connection can go, as it
/// does on a real long link: a connection carries at most one buffer of
/// data per round trip. With the stdlib's default 256 KiB buffers, a
/// 100 ms round trip allows about 2.6 MB/s.
/// [`fictionet::stdlib::network::tcp::Options::buffer`] sets larger ones.
///
/// A [`bottleneck`](Shaper::bottleneck) models a slow link, and the way a
/// real slow link loses packets. Packets that arrive faster than the rate
/// wait in the queue. When the queue already holds `queue` packets, a new
/// packet is dropped. This is called tail drop. The queue counts every
/// packet that has not left yet, including the one being sent. A packet
/// leaves when its last bit has been sent: a 1,000-byte packet on a
/// 1 Mbit/s link leaves 8 ms after the link started sending it. So with
/// `queue` 10, a burst of 11 packets loses the 11th. A rate of 0 sends
/// nothing: the queue fills and every later packet is dropped.
///
/// Either way, a direction holds at most 32 MiB of packets, counting each
/// packet's buffer, its capacity rather than its length, plus
/// [`PACKET_COST`](fictionet::PACKET_COST), and the queue's places. A
/// packet that arrives while its direction is full is dropped, as a real
/// link drops what its buffer cannot hold. That is about 20,000 full-size
/// packets: with a 100 ms delay, a direction fills only above about
/// 300 MB/s. Without the limit, a sandbox that sends without pause would
/// grow the world's memory without end. Packets still waiting when the
/// shaper goes are lost.
///
/// In an async run, [`fabric::add`](fictionet::fabric::add) puts one in
/// the run's fabric:
///
/// ```
/// # use fictionet::{Attachment, Cx, End, stdlib};
/// # use fictionet::stdlib::network::{Shaper, net::Role};
/// # fn wire(fcx: Cx, sandbox: Attachment) -> End {
/// let (link, mine) = fictionet::pair_with_limit(stdlib::network::LINK_OUTPUT);
/// fictionet::fabric::add(
///     &fcx,
///     Shaper::delay(fictionet::time::ms(50)),
///     vec![(sandbox.into(), Role::Attachment), (mine, Role::Gateway)],
/// );
/// link
/// # }
/// ```
#[derive(Fork)]
pub struct Shaper {
    /// When each packet leaves.
    admit: Admit,
    /// The packets waiting, by the side they came in at: 0 for the inner
    /// side, 1 for the way out.
    queues: [Queue; 2],
    /// The plug of each side, once it is wired.
    plugs: [Option<Plug>; 2],
}

/// When a [`Shaper`] lets each packet leave.
#[derive(Fork)]
enum Admit {
    /// `.0` after it came.
    Delay(Duration),
    /// Once the link has sent the packets before it at its rate, with
    /// room for `queue` packets waiting.
    Rate { bits_per_second: u64, queue: usize },
}

impl Shaper {
    /// Delays every packet by `by`, in both directions, as a link with
    /// fixed latency does.
    pub fn delay(by: Duration) -> Shaper {
        Shaper::new(Admit::Delay(by))
    }

    /// Limits packets to `bits_per_second`, with a queue of at most
    /// `queue` packets in each direction.
    pub fn bottleneck(bits_per_second: u64, queue: usize) -> Shaper {
        Shaper::new(Admit::Rate {
            bits_per_second,
            queue,
        })
    }

    fn new(admit: Admit) -> Shaper {
        Shaper {
            admit,
            queues: [Queue::default(), Queue::default()],
            plugs: [None, None],
        }
    }

    /// When a packet of `len` bytes that comes at `now` to a direction
    /// whose queue is `waiting` leaves, or `None` to drop it. Leaving
    /// times do not go down within a direction.
    fn leaves(&self, waiting: &Queue, now: Instant, len: usize) -> Option<Instant> {
        match self.admit {
            // The queue stays in leaving order because `by` is fixed.
            Admit::Delay(by) => Some(later(now, by)),
            Admit::Rate {
                bits_per_second,
                queue,
            } => {
                if waiting.len() >= queue {
                    return None;
                }
                // The link starts on this packet when the one before it
                // has left.
                let start = match waiting.last() {
                    Some(leaves) if leaves > now => leaves,
                    _ => now,
                };
                Some(later(start, send_time(len, bits_per_second)))
            }
        }
    }

    /// Asks to be woken when the first waiting packet leaves.
    fn wake(&self, out: &mut Out) {
        if let Some(at) = self.queues.iter().filter_map(Queue::first).min() {
            out.wake_at(at);
        }
    }
}

impl Element for Shaper {
    fn forward(
        &mut self,
        now: Instant,
        from: Plug,
        packet: Packet,
        room: &mut Room<'_>,
        out: &mut Out,
    ) {
        let Some(side) = self.plugs.iter().position(|&p| p == Some(from)) else {
            return;
        };
        if let Some(leaves) = self.leaves(&self.queues[side], now, packet.len()) {
            // Past the store, or with no room in the fabric's node, the packet
            // is dropped.
            let _ = self.queues[side].push(room, leaves, packet);
        }
        self.wake(out);
    }

    /// Lets go of at most [`TURN`] due packets in one call. When more are
    /// due, the wake it asks for has come already, so the fabric calls it
    /// again in the same turn, after the rest of the world has had a step.
    fn on_wake(&mut self, now: Instant, room: &mut Room<'_>, out: &mut Out) {
        // The two directions take turns, so a busy one does not hold back
        // the other.
        let mut sent = 0;
        let mut moved = true;
        while moved && sent < TURN {
            moved = false;
            for (side, queue) in self.queues.iter_mut().enumerate() {
                if sent == TURN || !queue.first().is_some_and(|leaves| leaves <= now) {
                    continue;
                }
                let packet = queue.pop(room).expect("a first packet");
                sent += 1;
                moved = true;
                // A side not wired drops what leaves toward it.
                if let Some(to) = self.plugs[1 - side] {
                    out.send(to, packet);
                }
            }
        }
        self.wake(out);
    }

    fn plug(&mut self, plug: Plug, role: Role, _: &mut Out) -> bool {
        let side = match role {
            Role::Attachment => 0,
            Role::Gateway => 1,
            _ => return false,
        };
        if self.plugs[side].is_some() {
            return false;
        }
        self.plugs[side] = Some(plug);
        true
    }

    fn closed(&mut self, _: Instant, plug: Plug, _: &Ending) {
        for side in &mut self.plugs {
            if *side == Some(plug) {
                *side = None;
            }
        }
    }

    /// Drops what still waits, which is lost, and gives back its charges.
    fn retire(&mut self, _now: fictionet::time::Instant, room: &mut Room<'_>) {
        for queue in &mut self.queues {
            queue.clear(room);
        }
    }
}

/// Which way a packet is going through a [`filter`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    /// Out of `inner`, toward the returned end. When `inner` is an
    /// [`Attachment`](fictionet::Attachment), these are the packets the
    /// sandbox sends.
    FromInner,
    /// Into `inner`, from the returned end. When `inner` is an
    /// `Attachment`, these are the packets the sandbox receives.
    ToInner,
}

/// A fabric element that inspects packets without retaining them.
/// The callback decides whether each packet passes to the opposite plug.
#[derive(Fork)]
pub struct Filter<F> {
    keep: F,
    plugs: [Option<Plug>; 2],
}

impl<F> Filter<F> {
    /// Creates an unwired filter. Attachment is the inner side and gateway
    /// is the outer side.
    pub fn new(keep: F) -> Self {
        Self {
            keep,
            plugs: [None; 2],
        }
    }
}

impl<F: FnMut(Direction, &Packet) -> bool> Element for Filter<F> {
    fn forward(&mut self, _: Instant, from: Plug, packet: Packet, _: &mut Room<'_>, out: &mut Out) {
        let Some(side) = self.plugs.iter().position(|&plug| plug == Some(from)) else {
            return;
        };
        let direction = if side == 0 {
            Direction::FromInner
        } else {
            Direction::ToInner
        };
        if (self.keep)(direction, &packet)
            && let Some(to) = self.plugs[1 - side]
        {
            out.send(to, packet);
        }
    }

    fn plug(&mut self, plug: Plug, role: Role, _: &mut Out) -> bool {
        let side = match role {
            Role::Attachment => 0,
            Role::Gateway => 1,
            _ => return false,
        };
        if self.plugs[side].is_some() {
            return false;
        }
        self.plugs[side] = Some(plug);
        true
    }

    fn closed(&mut self, _: Instant, plug: Plug, _: &Ending) {
        for side in &mut self.plugs {
            if *side == Some(plug) {
                *side = None;
            }
        }
    }
}

/// How long `len` bytes take at `bits_per_second`, rounded up to the next
/// nanosecond. `Duration::MAX` for a rate of 0.
fn send_time(len: usize, bits_per_second: u64) -> Duration {
    if bits_per_second == 0 {
        return Duration::MAX;
    }
    let nanos = (len as u128 * 8 * 1_000_000_000).div_ceil(bits_per_second as u128);
    match u64::try_from(nanos) {
        Ok(n) => Duration::from_nanos(n),
        Err(_) => Duration::MAX,
    }
}

/// `at + d`, or a time so far away it never comes if that overflows.
fn later(at: Instant, d: Duration) -> Instant {
    match at.since_start().checked_add(d) {
        Some(t) => Instant::from_since_start(t),
        None => Instant::from_since_start(Duration::MAX),
    }
}

/// One packet waiting in a [`Queue`].
#[derive(Fork)]
struct Waiting {
    /// When it leaves.
    leaves: Instant,
    packet: Packet,
    /// What it is charged to the fabric's node.
    charge: Charge,
}

/// The packets waiting in one direction of a [`Shaper`], each with the
/// time it leaves. Always in leaving order. Each packet is charged to the
/// fabric's budget node as a limited cable counts it, and so are the
/// queue's places, as it grows. The node's limit bounds both.
#[derive(Default, Fork)]
struct Queue {
    packets: VecDeque<Waiting>,
    /// The queue's reserved places, paid before it grows.
    places: Option<Charge>,
}

impl Queue {
    /// The packets waiting.
    fn len(&self) -> usize {
        self.packets.len()
    }

    /// When the first packet leaves.
    fn first(&self) -> Option<Instant> {
        self.packets.front().map(|waiting| waiting.leaves)
    }

    /// When the last packet leaves.
    fn last(&self) -> Option<Instant> {
        self.packets.back().map(|waiting| waiting.leaves)
    }

    /// Queues `packet` to leave at `leaves`, charging `room` for it and,
    /// when the queue is full, for the places it grows by. False, with
    /// nothing charged, when `room` has no room: the packet is dropped.
    fn push(&mut self, room: &mut Room<'_>, leaves: Instant, packet: Packet) -> bool {
        let Some(cost) = packet.chunk().capacity().checked_add(PACKET_COST) else {
            return false;
        };
        // A full queue doubles its places, and at least one.
        let grow = if self.packets.len() == self.packets.capacity() {
            self.packets.capacity().max(1)
        } else {
            0
        };
        let Some(grow_bytes) = grow.checked_mul(size_of::<Waiting>()) else {
            return false;
        };
        let Some(charge) = room.try_charge(cost) else {
            return false;
        };
        if grow > 0 {
            let Some(places) = room.try_charge(grow_bytes) else {
                room.release(charge);
                return false;
            };
            self.packets.reserve_exact(grow);
            match &mut self.places {
                Some(held) => room
                    .absorb(held, places)
                    .expect("the queue owns both charges"),
                None => self.places = Some(places),
            }
        }
        self.packets.push_back(Waiting {
            leaves,
            packet,
            charge,
        });
        true
    }

    /// Takes out the first packet, and gives its charge back to `room`.
    /// An emptied queue gives back its places.
    fn pop(&mut self, room: &mut Room<'_>) -> Option<Packet> {
        let waiting = self.packets.pop_front()?;
        room.release(waiting.charge);
        if self.packets.is_empty() {
            self.give_back_places(room);
        }
        Some(waiting.packet)
    }

    /// Drops every packet waiting, and gives back to `room` all it holds.
    fn clear(&mut self, room: &mut Room<'_>) {
        for waiting in self.packets.drain(..) {
            room.release(waiting.charge);
        }
        self.give_back_places(room);
    }

    /// Gives the places of an empty queue back to `room`.
    fn give_back_places(&mut self, room: &mut Room<'_>) {
        self.packets.shrink_to(0);
        if let Some(places) = self.places.take() {
            room.release(places);
        }
    }
}

/// The most each direction of an end that carries a link holds while it
/// waits to be read, such as the one [`filter`] returns, each
/// packet counted as its buffer's capacity plus
/// [`PACKET_COST`](fictionet::PACKET_COST). Past that, packets sent into
/// it are dropped. TCP puts up to a window of packets into it at once, so
/// it is as large as the windows of a hundred connections with the default
/// buffers.
pub const LINK_OUTPUT: usize = 32 << 20;

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::{pair, run};
    use std::task::Poll;

    /// How many 1,500-byte packets fit in 32 MiB, at [`PACKET_COST`] more
    /// each.
    const FIT: usize = (32 << 20) / (1500 + PACKET_COST);

    /// A delay queue's place for one packet.
    const PLACE: usize = size_of::<Waiting>();

}

