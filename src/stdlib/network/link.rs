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
use fictionet::{Cx, End, Packet};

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

/// Calls `keep` for every packet that passes, in both directions, and
/// passes on only the packets it returns `true` for.
///
/// Use it to watch packets, or to drop some of them. It
/// starts a background task and returns immediately with a new [`End`] to
/// use in place of `inner`. Packets that `keep` lets through pass
/// unchanged and without delay, in the order they came. The
/// returned end holds at most [`LINK_OUTPUT`], 32 MiB, each way while it
/// waits to be read, and drops what is sent past that.
///
/// This one drops 2% of the packets in each direction at random, as a
/// lossy link does:
///
/// ```
/// # use fictionet::{Attachment, Cx, stdlib};
/// # fn wire(fcx: Cx, sandbox: Attachment) {
/// let lossy = stdlib::network::filter(&fcx, sandbox, |fcx, _direction, _packet| fcx.random_f64() >= 0.02);
/// # drop(lossy);
/// # }
/// ```
///
/// `keep` runs inside the task, once per packet, so it must return quickly
/// and must not block. Every task of a world shares one thread, so a slow
/// `keep` slows the whole world. To write packets to a file, hand them to
/// a channel that never waits, and write them on another thread.
///
/// The task stops when either side closes, or when the caller's
/// [region](Cx#regions) is cancelled.
#[track_caller]
pub fn filter<F>(fcx: &Cx, inner: impl Into<End>, mut keep: F) -> End
where
    F: FnMut(&Cx, Direction, &Packet) -> bool + Send + 'static,
{
    let inner = inner.into();
    let (outer, mine) = link_pair();
    let cx = fcx.clone();
    let keep: Box<dyn FnMut(Direction, &Packet) -> bool + Send> =
        Box::new(move |direction, packet| keep(&cx, direction, packet));
    fictionet::fabric::add(
        fcx,
        fictionet::stdlib::world::net::WorldElem::Filter(Filter::new(keep)),
        vec![(inner, Role::Attachment), (mine, Role::Gateway)],
    );
    outer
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

/// The two ends that [`filter`] makes, with a size limit.
fn link_pair() -> (End, End) {
    fictionet::pair_with_limit(LINK_OUTPUT)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::{block_on, pair, run};
    use std::future::poll_fn;
    use std::task::Poll;

    /// How many 1,500-byte packets fit in 32 MiB, at [`PACKET_COST`] more
    /// each.
    const FIT: usize = (32 << 20) / (1500 + PACKET_COST);

    /// A delay queue's place for one packet.
    const PLACE: usize = size_of::<Waiting>();

    /// Puts `shaper` in the run's fabric between `inner` and a new end,
    /// which holds at most [`LINK_OUTPUT`] each way, and returns that end.
    fn shaped(fcx: &Cx, shaper: Shaper, inner: End) -> End {
        let (link, mine) = fictionet::pair_with_limit(LINK_OUTPUT);
        fictionet::fabric::add(
            fcx,
            shaper,
            vec![(inner, Role::Attachment), (mine, Role::Gateway)],
        );
        link
    }

    /// Sends `n` 1,500-byte packets into `into`, giving the fabric turns
    /// as it goes.
    async fn flood(fcx: &Cx, into: &mut End, n: usize) -> fictionet::Result {
        for i in 0..n {
            into.send(Packet::new(vec![0x45; 1500]));
            if i % 32 == 31 {
                fcx.yield_now().await?;
            }
        }
        for _ in 0..1000 {
            fcx.yield_now().await?;
        }
        Ok(())
    }

    /// Takes every packet that is ready on `end` now.
    async fn drain(fcx: &Cx, end: &mut End) -> usize {
        let mut n = 0;
        while let Poll::Ready(Ok(_)) = poll_fn(|t| Poll::Ready(fcx.poll_recv(end, t))).await {
            n += 1;
        }
        n
    }

    #[test]
    fn a_delay_drops_what_does_not_fit() {
        block_on(fictionet::lab(
            fictionet::Seed::from_u64(0),
            |fcx| async move {
                let (mut sandbox, inner) = pair();
                let mut fabric = fictionet::fabric::RunFabric::new();
                let shaper = fabric.add(Shaper::delay(Duration::from_secs(1)));
                let id = fcx
                    .run
                    .lend
                    .borrow(|env| {
                        use fictionet::world::Step;
                        let node = env.child_budget(32 << 20);
                        let Poll::Ready(id) =
                            super::super::net::Start::new(fabric).within(node).step(env)
                        else {
                            unreachable!("a fabric starts in one step")
                        };
                        id
                    })
                    .unwrap();
                let (mut far, mine) = fictionet::pair_with_limit(LINK_OUTPUT);
                fictionet::fabric::wire(&fcx, id, shaper, inner, Role::Attachment);
                fictionet::fabric::wire(&fcx, id, shaper, mine, Role::Gateway);
                flood(&fcx, &mut sandbox, FIT + 500).await?;
                assert_eq!(
                    drain(&fcx, &mut far).await,
                    0,
                    "nothing leaves before the delay"
                );
                fcx.sleep(Duration::from_secs(1)).await?;
                // Turns for the fabric to send all that is due.
                for _ in 0..FIT {
                    fcx.yield_now().await?;
                }
                let kept = drain(&fcx, &mut far).await;
                // The store pays for the packets and the queue's places:
                // never more packets than fit alone, and no fewer than fit
                // with three places each (twice the places a doubling
                // leaves, and the old ones while they move).
                assert!(kept <= FIT, "{kept} packets kept, past 32 MiB");
                assert!(
                    kept >= (32 << 20) / (1500 + PACKET_COST + 3 * PLACE),
                    "{kept} packets kept, far less than 32 MiB"
                );
                assert_eq!(fcx.now().since_start(), Duration::from_secs(1));
                // Room again, once the queue has emptied.
                sandbox.send(Packet::new(vec![1; 100]));
                assert_eq!(fcx.recv(&mut far).await?, Packet::new(vec![1; 100]));
                assert_eq!(fcx.now().since_start(), Duration::from_secs(2));
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A delay with more packets due at once than a turn's worth lets the
    /// rest of the world run between them. The 1,000 packets sent at once
    /// all come due 1 ms later. From then, the world's own task runs every
    /// turn and takes every packet that has come out since its last turn:
    /// no batch is over [`TURN`].
    #[test]
    fn a_delay_sends_at_most_a_turn_of_due_packets_in_a_row() {
        block_on(fictionet::lab(
            fictionet::Seed::from_u64(0),
            |fcx| async move {
                let (mut sandbox, inner) = pair();
                for _ in 0..1000 {
                    sandbox.send(Packet::new(vec![0x45; 100]));
                }
                let mut far = shaped(&fcx, Shaper::delay(Duration::from_millis(1)), inner);
                fcx.sleep(Duration::from_millis(1)).await?;
                let mut batches = Vec::new();
                let mut total = 0;
                while total < 1000 {
                    let n = drain(&fcx, &mut far).await;
                    batches.push(n);
                    total += n;
                    fcx.yield_now().await?;
                }
                assert_eq!(fcx.now().since_start(), Duration::from_millis(1));
                assert_eq!(total, 1000);
                let largest = batches.iter().copied().max().unwrap_or(0);
                assert!(largest <= TURN, "{largest} packets sent on in a row");
                assert!(largest >= 16, "the test did not load the delay ({largest})");
                Ok(())
            },
        ))
        .unwrap();
    }

    /// Shapers that all have more than a turn's worth of packets due at
    /// once leave room for the rest of the world in the same turn: the
    /// fabric stops calling due wakes once a turn's worth has gone, so the
    /// world's own task sees at most about a turn's worth between its
    /// steps, across all of them.
    #[test]
    fn many_due_shapers_leave_room_for_another_task_in_the_same_turn() {
        const SHAPERS: usize = 8;
        block_on(fictionet::lab(
            fictionet::Seed::from_u64(3),
            |fcx| async move {
                let mut fars = Vec::new();
                let mut sandboxes = Vec::new();
                for _ in 0..SHAPERS {
                    let (mut sandbox, inner) = pair();
                    for _ in 0..200 {
                        sandbox.send(Packet::new(vec![0x45; 100]));
                    }
                    fars.push(shaped(&fcx, Shaper::delay(Duration::from_millis(1)), inner));
                    sandboxes.push(sandbox);
                }
                fcx.sleep(Duration::from_millis(1)).await?;
                let mut largest = 0;
                let mut total = 0;
                while total < SHAPERS * 200 {
                    let mut n = 0;
                    for far in &mut fars {
                        n += drain(&fcx, far).await;
                    }
                    largest = largest.max(n);
                    total += n;
                    fcx.yield_now().await?;
                }
                assert_eq!(fcx.now().since_start(), Duration::from_millis(1));
                // A step's wakes stop once they have handed on a turn's
                // worth; the last shaper called may add up to a turn more.
                assert!(
                    largest <= 2 * TURN,
                    "{largest} packets sent on between two steps of the task"
                );
                Ok(())
            },
        ))
        .unwrap();
    }

    /// One direction of a delay keeps its time while the other is flooded
    /// past what it holds: the quiet direction's packet leaves exactly
    /// the delay after it came, and the flooded direction drops what does
    /// not fit and delivers the rest.
    #[test]
    fn a_quiet_direction_keeps_its_time_while_the_other_overflows() {
        block_on(fictionet::lab(
            fictionet::Seed::from_u64(1),
            |fcx| async move {
                let by = Duration::from_millis(10);
                let (mut sandbox, inner) = pair();
                let mut far = shaped(&fcx, Shaper::delay(by), inner);
                flood(&fcx, &mut far, FIT + 500).await?;
                let sent = fcx.now();
                sandbox.send(Packet::new(vec![7; 100]));
                assert_eq!(fcx.recv(&mut far).await?, Packet::new(vec![7; 100]));
                assert_eq!(fcx.now(), later(sent, by), "it left at its time");
                let came = drain(&fcx, &mut sandbox).await;
                assert!(came > 0, "the flooded direction delivered");
                assert!(came < FIT + 500, "the flooded direction dropped");
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn a_ten_packet_queue_drops_the_eleventh_packet_of_a_burst() {
        block_on(fictionet::lab(
            fictionet::Seed::from_u64(0),
            |fcx| async move {
                let (mut sandbox, inner) = pair();
                let mut far = shaped(&fcx, Shaper::bottleneck(1_000_000, 10), inner);
                for byte in 0..11 {
                    sandbox.send(Packet::new(vec![byte; 1250]));
                }
                for byte in 0..10 {
                    assert_eq!(fcx.recv(&mut far).await?, Packet::new(vec![byte; 1250]));
                    assert_eq!(
                        fcx.now().since_start(),
                        Duration::from_millis(10 * (u64::from(byte) + 1))
                    );
                }
                assert_eq!(drain(&fcx, &mut far).await, 0);
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn an_unread_bottleneck_output_stops_growing() {
        block_on(run(fictionet::Seed::random(), |fcx| async move {
            let (mut sandbox, inner) = pair();
            let mut far = shaped(&fcx, Shaper::bottleneck(u64::MAX, 64), inner);
            flood(&fcx, &mut sandbox, FIT + 500).await?;
            assert_eq!(
                drain(&fcx, &mut far).await,
                FIT,
                "the output kept 32 MiB and dropped the rest"
            );
            Ok(())
        }))
        .unwrap();
    }

    /// When one side closes, the shaper goes, and so does the other side:
    /// a reader of the other side sees the link close.
    #[test]
    fn a_shaper_goes_when_either_side_closes() {
        block_on(fictionet::lab(
            fictionet::Seed::from_u64(2),
            |fcx| async move {
                for close_inner in [true, false] {
                    let (sandbox, inner) = pair();
                    let far = shaped(&fcx, Shaper::delay(Duration::from_millis(1)), inner);
                    let (gone, mut left) = if close_inner {
                        (sandbox, far)
                    } else {
                        (far, sandbox)
                    };
                    drop(gone);
                    assert!(
                        fcx.recv(&mut left).await.is_err(),
                        "the other side closed (inner closed first: {close_inner})"
                    );
                }
                Ok(())
            },
        ))
        .unwrap();
    }
}

/// Copies packets in both directions to a bounded channel chosen by the world.
/// A full or closed channel drops the copy and leaves forwarding unaffected.
///
/// It is a [`filter`] that keeps every packet: it starts a background task
/// and returns immediately with a new [`End`] to use in place of `inner`.
/// A packet out of `inner` is copied as [`Direction::FromInner`], and a
/// packet sent into the returned end as [`Direction::ToInner`], when the
/// task passes it on. The task stops, and drops the channel's sender,
/// when either side closes, or when the caller's [region](Cx#regions) is
/// cancelled.
#[track_caller]
pub fn tap(
    fcx: &Cx,
    inner: impl Into<End>,
    packets: std::sync::mpsc::SyncSender<(Direction, Packet)>,
) -> End {
    filter(fcx, inner, move |_, direction, packet| {
        let _ = packets.try_send((direction, packet.clone()));
        true
    })
}

#[cfg(test)]
mod tap_tests {
    use super::*;

    #[test]
    fn packet_copies_never_hold_up_forwarding() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(1),
            |cx| async move {
                let (inner, mut peer) = fictionet::pair();
                let (send, receive) = std::sync::mpsc::sync_channel(1);
                let mut tapped = tap(&cx, inner, send);
                let outbound = Packet::new(vec![1, 2, 3]);
                peer.send(outbound.clone());
                assert_eq!(cx.recv(&mut tapped).await?, outbound);
                let inbound = Packet::new(vec![4, 5, 6]);
                tapped.send(inbound.clone());
                assert_eq!(cx.recv(&mut peer).await?, inbound);
                assert_eq!(
                    receive.try_recv().unwrap(),
                    (Direction::FromInner, outbound)
                );
                tapped.send(inbound.clone());
                // The copy is made when the tap's task passes the packet on.
                assert_eq!(cx.recv(&mut peer).await?, inbound);
                assert_eq!(
                    receive.try_recv().unwrap(),
                    (Direction::ToInner, inbound.clone())
                );
                drop(receive);
                tapped.send(Packet::new(vec![7]));
                assert_eq!(cx.recv(&mut peer).await?, Packet::new(vec![7]));
                Ok(())
            },
        ))
        .unwrap();
    }
}
