//! Waiting on many link ends at once, with deadlines and extra sources.
//!
//! `Ports` waits for packets, closures, a deadline, or a caller-supplied extra
//! source, with bounded work before yielding. It does not read or write
//! protocol values or implement sessions or services. Packet processing belongs
//! to the task that calls it.

use std::collections::BTreeSet;
use std::future::{Future, poll_fn};
use std::pin::pin;
use std::task::{Context, Poll};

use fictionet::time::Instant;
use fictionet::{Cancelled, Cx, End, Packet, RecvError};

/// How many packets a stdlib task handles in a row before it yields.
pub const BUDGET: usize = 64;

/// What [`Ports::next`] saw.
#[derive(Debug)]
pub enum Event {
    /// A packet arrived on port `.0`.
    Packet(usize, Packet),
    /// Port `.0` closed. [`Ports`] has already dropped it.
    Closed(usize),
    /// The deadline passed.
    Timer,
    /// The extra source given to `next` is ready.
    Extra,
}

/// The link ends one task serves, and the waiting that is common to all
/// of them. The stdlib's routers, filters and links are built on it, and
/// so can a world's own. It waits for the first packet on any end, a
/// deadline, or one extra source. It takes ends in turn, so that a busy
/// one cannot starve the others. It yields after 64 packets in a row.
///
/// The wait is the world's: one step of the task looks at its ends in
/// turn, from after the one served last, and takes the first packet or
/// close it finds. When none has anything, the task waits at every one of
/// them at once, and the world readies it when a packet comes to any of
/// them or any closes.
pub struct Ports {
    ports: Vec<Option<End>>,
    /// Where the next look for a packet starts: after the port served
    /// last.
    cursor: usize,
    /// Closed slots, for reuse.
    free: BTreeSet<usize>,
    /// How many slots hold a port.
    open: usize,
    /// Packets handled since the task last waited or yielded.
    run: usize,
}

/// What one look at the ports found.
enum Found {
    Packet(usize, Packet),
    Closed(usize),
}

impl Ports {
    /// Serves `ports`, numbered from 0 in order.
    pub fn new(ports: Vec<End>) -> Ports {
        let mut p = Ports {
            ports: Vec::new(),
            cursor: 0,
            free: BTreeSet::new(),
            open: 0,
            run: 0,
        };
        for port in ports {
            p.add(port);
        }
        p
    }

    /// How many ports are still open.
    pub fn open(&self) -> usize {
        self.open
    }

    /// Whether port `i` is open.
    pub fn is_open(&self, i: usize) -> bool {
        matches!(self.ports.get(i), Some(Some(_)))
    }

    /// Adds a port and returns its index. Reuses a closed slot, the lowest
    /// one first.
    pub fn add(&mut self, port: End) -> usize {
        let i = match self.free.pop_first() {
            Some(i) => i,
            None => {
                self.ports.push(None);
                self.ports.len() - 1
            }
        };
        self.ports[i] = Some(port);
        self.open += 1;
        i
    }

    /// Puts `port` at `i`, dropping what was there, which closes its link.
    pub fn replace(&mut self, i: usize, port: End) {
        let old = self.ports[i].replace(port);
        if old.is_none() {
            self.open += 1;
            self.free.remove(&i);
        }
        drop(old);
    }

    /// Drops port `i`, which closes its link.
    pub fn close(&mut self, i: usize) {
        if let Some(p) = self.ports.get_mut(i)
            && p.take().is_some()
        {
            self.open -= 1;
            self.free.insert(i);
        }
    }

    /// Sends a packet out on port `i`. Lost if the port is closed.
    #[inline]
    pub fn send(&mut self, i: usize, packet: Packet) {
        if let Some(Some(p)) = self.ports.get_mut(i) {
            p.send(packet);
        }
    }

    /// Counts `n` packets handled outside [`next`](Ports::next), such as
    /// packets released by a timer, toward the budget.
    #[inline]
    pub fn spend(&mut self, n: usize) {
        self.run += n;
    }

    /// Looks at the ports in turn, from after the one served last, in one
    /// step of the task polled with `cx`, until one has a packet or a
    /// close. Pending once none has: the task then waits at all of them.
    fn serve(&mut self, fcx: &Cx, cx: &Context<'_>) -> Poll<Found> {
        let slots = self.ports.len();
        let from = self.cursor;
        let run = &fcx.run;
        let ports = &mut self.ports;
        let found = run.step_in(cx, |env| {
            for at in (from..slots).chain(0..from.min(slots)) {
                let Some(port) = ports[at].as_mut() else {
                    continue;
                };
                match port.take(run, env) {
                    Ok(Some(packet)) => return Poll::Ready(Found::Packet(at, packet)),
                    Ok(None) => {}
                    Err(RecvError::Closed | RecvError::Cancelled) => {
                        return Poll::Ready(Found::Closed(at));
                    }
                }
            }
            Poll::Pending
        });
        if let Poll::Ready(Found::Packet(at, _) | Found::Closed(at)) = &found {
            // The next look starts after it, so the others that are ready
            // each get their turn first.
            self.cursor = at + 1;
        }
        found
    }

    /// Waits for the next event: a packet or a close on any port, the
    /// deadline, or `extra` being ready. Yields first if the budget is
    /// spent. Returns early with [`Cancelled`] if `fcx`'s
    /// [region](Cx#regions) is cancelled.
    pub async fn next(
        &mut self,
        fcx: &Cx,
        deadline: Option<Instant>,
        mut extra: impl FnMut(&mut Context<'_>) -> Poll<()>,
    ) -> Result<Event, Cancelled> {
        if self.run >= BUDGET {
            self.run = 0;
            fcx.yield_now().await?;
        }
        if fcx.is_cancelled() {
            return Err(Cancelled);
        }
        if let Some(d) = deadline
            && d <= fcx.now()
        {
            self.run += 1;
            return Ok(Event::Timer);
        }
        let mut sleep = pin!(deadline.map(|d| fcx.sleep_until(d)));
        let mut waited = false;
        let event = poll_fn(|cx| {
            if fcx.is_cancelled() {
                return Poll::Ready(Err(Cancelled));
            }
            // The extra source first: a router takes new routes before it
            // forwards packets sent after they were added.
            if extra(cx).is_ready() {
                return Poll::Ready(Ok(Event::Extra));
            }
            match self.serve(fcx, cx) {
                Poll::Ready(Found::Packet(at, packet)) => {
                    return Poll::Ready(Ok(Event::Packet(at, packet)));
                }
                Poll::Ready(Found::Closed(at)) => {
                    self.close(at);
                    return Poll::Ready(Ok(Event::Closed(at)));
                }
                Poll::Pending => {}
            }
            if let Some(sleep) = sleep.as_mut().as_pin_mut() {
                match sleep.poll(cx) {
                    Poll::Ready(Ok(())) => return Poll::Ready(Ok(Event::Timer)),
                    Poll::Ready(Err(Cancelled)) => return Poll::Ready(Err(Cancelled)),
                    Poll::Pending => {}
                }
            }
            waited = true;
            Poll::Pending
        })
        .await?;
        if waited {
            self.run = 0;
        }
        self.run += 1;
        Ok(event)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::task::Waker;

    #[test]
    fn concrete_ports_reuse_slots_and_keep_event_priority() {
        fictionet::block_on(fictionet::run(fictionet::Seed::random(), |fcx| async move {
            let (a, mut peer) = fictionet::pair();
            let (b, _peer_b) = fictionet::pair();
            let (c, _peer_c) = fictionet::pair();
            let mut ports = Ports::new(vec![a, b, c]);
            peer.send(Packet::new(vec![1]));
            let now = fcx.now();
            assert!(matches!(ports.next(&fcx, Some(now), |_| Poll::Ready(())).await?, Event::Timer));
            assert!(matches!(ports.next(&fcx, None, |_| Poll::Ready(())).await?, Event::Extra));
            assert!(matches!(ports.next(&fcx, None, |_| Poll::Pending).await?, Event::Packet(0, p) if p == [1]));
            ports.close(2);
            ports.close(0);
            let (a, _peer_a) = fictionet::pair();
            let (c, _peer_c) = fictionet::pair();
            assert_eq!(ports.add(a), 0);
            assert_eq!(ports.add(c), 2);
            assert_eq!(ports.open(), 3);
            drop(_peer_a);
            assert!(matches!(ports.next(&fcx, None, |_| Poll::Pending).await?, Event::Closed(0)));
            assert!(!ports.is_open(0));
            Ok(())
        })).unwrap();
    }

    /// A splitmix64 step.
    fn next(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Polls `ports.next` with no waker to speak of. `None` when it waits.
    fn poll_next(ports: &mut Ports, fcx: &Cx) -> Option<Event> {
        // A first Pending can be the budget's yield; a fresh call does not
        // yield again.
        for _ in 0..2 {
            let mut next = pin!(ports.next(fcx, None, |_| Poll::Pending));
            if let Poll::Ready(event) = next.as_mut().poll(&mut Context::from_waker(Waker::noop()))
            {
                return Some(event.unwrap());
            }
        }
        None
    }

    /// Packets sent at random to ports at random, against a model of what
    /// each port holds: each packet comes out once, in its port's order; a
    /// port with a packet waiting sees at most one turn of every other open
    /// port before its own; and `next` waits only when no port holds
    /// anything. Port counts cross a word (64) and a summary word (4,096).
    #[test]
    fn every_waiting_port_is_served_within_one_turn_of_the_others() {
        for (seed, n) in [
            (1u64, 1usize),
            (2, 3),
            (3, 64),
            (4, 65),
            (5, 130),
            (6, 4100),
        ] {
            fictionet::block_on(fictionet::lab(
                fictionet::Seed::from_u64(seed),
                move |fcx| async move {
                    let mut peers = Vec::new();
                    let mut ends = Vec::new();
                    for _ in 0..n {
                        let (end, peer) = fictionet::pair();
                        ends.push(end);
                        peers.push(peer);
                    }
                    let mut ports = Ports::new(ends);
                    let mut state = seed;
                    let mut sent = vec![0u32; n];
                    let mut taken = vec![0u32; n];
                    // Other ports served since this one last was, while it held
                    // a packet.
                    let mut passed = vec![0usize; n];
                    for _ in 0..20_000 {
                        let r = next(&mut state);
                        if !r.is_multiple_of(3) {
                            let p = (r >> 8) as usize % n;
                            peers[p].send(Packet::new(sent[p].to_le_bytes().to_vec()));
                            sent[p] += 1;
                            continue;
                        }
                        match poll_next(&mut ports, &fcx) {
                            Some(Event::Packet(p, packet)) => {
                                assert_eq!(packet, taken[p].to_le_bytes(), "port {p}");
                                taken[p] += 1;
                                passed[p] = 0;
                                for q in (0..n).filter(|&q| q != p && sent[q] > taken[q]) {
                                    passed[q] += 1;
                                    assert!(passed[q] < n, "port {q} waited past a turn of {n}");
                                }
                            }
                            Some(other) => panic!("only packets were sent: {other:?}"),
                            None => assert_eq!(sent, taken, "next waited with packets queued"),
                        }
                    }
                    Ok(())
                },
            ))
            .unwrap();
        }
    }
}
