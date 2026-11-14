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
/// one cannot starve the others. Each end gets its own budget of 64
/// packets between yields, so that what comes in at one, such as the
/// answers to a sandbox, does not take the share of another, such as the
/// sandbox's own packets: it yields when the end it would take from next
/// has had its 64 and has another waiting, or after 64 deadlines, extra
/// events and packets counted with [`spend`](Ports::spend). It leaves
/// that packet at its end while it yields, so a call dropped while it
/// yields loses nothing, and closing, replacing or reusing a slot
/// meanwhile leaves nothing of the old end to act on the new one.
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
    /// Packets taken from each slot since the task last waited or
    /// yielded.
    taken: Vec<usize>,
    /// Deadlines, extra events and packets counted with `spend` since the task
    /// last waited or yielded.
    run: usize,
}

/// What one look at the ports found.
enum Found {
    Packet(usize, Packet),
    Closed(usize),
}

/// How one look at the ports ended.
enum Look {
    /// It took a packet or a close.
    Found(Found),
    /// The port it came to first with a packet waiting has had its
    /// budget. It took nothing.
    Spent,
}

impl Ports {
    /// Serves `ports`, numbered from 0 in order.
    pub fn new(ports: Vec<End>) -> Ports {
        let mut p = Ports {
            ports: Vec::new(),
            cursor: 0,
            free: BTreeSet::new(),
            open: 0,
            taken: Vec::new(),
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
                self.taken.push(0);
                self.ports.len() - 1
            }
        };
        self.ports[i] = Some(port);
        self.taken[i] = 0;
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
    /// close. A port that has had its budget and has a packet waiting ends
    /// the look with nothing taken. Pending once none has anything: the
    /// task then waits at all of them.
    fn serve(&mut self, fcx: &Cx, cx: &Context<'_>) -> Poll<Look> {
        let slots = self.ports.len();
        let from = self.cursor;
        let run = &fcx.run;
        let ports = &mut self.ports;
        let taken = &self.taken;
        let look = run.step_in(cx, |env| {
            for at in (from..slots).chain(0..from.min(slots)) {
                let Some(port) = ports[at].as_mut() else {
                    continue;
                };
                if taken[at] >= BUDGET && port.waiting(run, env) > 0 {
                    return Poll::Ready(Look::Spent);
                }
                return Poll::Ready(Look::Found(match port.take(run, env) {
                    Ok(Some(packet)) => Found::Packet(at, packet),
                    Ok(None) => continue,
                    Err(RecvError::Closed | RecvError::Cancelled) => Found::Closed(at),
                }));
            }
            Poll::Pending
        });
        if let Poll::Ready(Look::Found(Found::Packet(at, _) | Found::Closed(at))) = &look {
            // The next look starts after it, so the others that are ready
            // each get their turn first.
            self.cursor = at + 1;
        }
        look
    }

    /// Starts every budget afresh, as the task waits or yields.
    fn refill(&mut self) {
        self.run = 0;
        self.taken.fill(0);
    }

    /// Waits for the next event: a packet or a close on any port, the
    /// deadline, or `extra` being ready. Yields first if the budget it
    /// would come out of is spent: the port's for a packet, the shared one
    /// for the rest. Returns early with [`Cancelled`] if `fcx`'s
    /// [region](Cx#regions) is cancelled.
    pub async fn next(
        &mut self,
        fcx: &Cx,
        deadline: Option<Instant>,
        mut extra: impl FnMut(&mut Context<'_>) -> Poll<()>,
    ) -> Result<Event, Cancelled> {
        if self.run >= BUDGET {
            self.refill();
            fcx.yield_now().await?;
        }
        loop {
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
            let seen = poll_fn(|cx| {
                if fcx.is_cancelled() {
                    return Poll::Ready(Err(Cancelled));
                }
                // The extra source first: a router takes new routes before
                // it forwards packets sent after they were added.
                if extra(cx).is_ready() {
                    return Poll::Ready(Ok(Err(Event::Extra)));
                }
                if let Poll::Ready(look) = self.serve(fcx, cx) {
                    return Poll::Ready(Ok(Ok(look)));
                }
                if let Some(sleep) = sleep.as_mut().as_pin_mut() {
                    match sleep.poll(cx) {
                        Poll::Ready(Ok(())) => return Poll::Ready(Ok(Err(Event::Timer))),
                        Poll::Ready(Err(Cancelled)) => return Poll::Ready(Err(Cancelled)),
                        Poll::Pending => {}
                    }
                }
                waited = true;
                Poll::Pending
            })
            .await?;
            if waited {
                self.refill();
            }
            match seen {
                Ok(Look::Found(found)) => return Ok(self.hand_on(found)),
                // The packet stays at its port while the task yields, and
                // the look starts again from the same place, with every
                // budget afresh.
                Ok(Look::Spent) => {
                    self.refill();
                    fcx.yield_now().await?;
                }
                Err(event) => {
                    self.run += 1;
                    return Ok(event);
                }
            }
        }
    }

    /// The event for what a look found, counted against its port's budget.
    fn hand_on(&mut self, found: Found) -> Event {
        match found {
            Found::Packet(at, packet) => {
                self.taken[at] += 1;
                Event::Packet(at, packet)
            }
            Found::Closed(at) => {
                self.close(at);
                Event::Closed(at)
            }
        }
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

    /// A port that gets one packet while another is saturated is served
    /// within a turn of the busy one, not after the busy one's backlog.
    #[test]
    fn a_quiet_port_is_served_while_another_is_saturated() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(3),
            |fcx| async move {
                let (busy, mut busy_peer) = fictionet::pair();
                let (quiet, mut quiet_peer) = fictionet::pair();
                let mut ports = Ports::new(vec![busy, quiet]);
                for _ in 0..4 * BUDGET {
                    busy_peer.send(Packet::new(vec![0]));
                }
                assert!(matches!(
                    poll_next(&mut ports, &fcx),
                    Some(Event::Packet(0, _))
                ));
                quiet_peer.send(Packet::new(vec![1]));
                let mut busy_before = 0;
                loop {
                    match poll_next(&mut ports, &fcx) {
                        Some(Event::Packet(1, _)) => break,
                        Some(Event::Packet(0, _)) => busy_before += 1,
                        other => panic!("only packets were sent: {other:?}"),
                    }
                }
                assert!(
                    busy_before <= 1,
                    "the quiet port waited {busy_before} busy packets"
                );
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A call that comes to a port that has had its budget, with a packet
    /// waiting, yields and leaves the packet there. A call dropped while it
    /// yields loses nothing: the next call hands the packet on, in its
    /// place in its port's order. Dropping the ports closes their links.
    #[test]
    fn a_call_dropped_while_it_yields_loses_nothing_and_the_ports_close_their_links() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(4),
            |fcx| async move {
                let (end, mut peer) = fictionet::pair();
                let mut ports = Ports::new(vec![end]);
                for n in 0..3 * BUDGET as u32 + 2 {
                    peer.send(Packet::new(n.to_le_bytes().to_vec()));
                }
                let mut next_expected = 0u32;
                let take = |ports: &mut Ports| {
                    let mut call = pin!(ports.next(&fcx, None, |_| Poll::Pending));
                    match call.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
                        Poll::Ready(event) => Some(event.unwrap()),
                        // The call yields, and is dropped.
                        Poll::Pending => None,
                    }
                };
                let mut dropped = 0;
                while next_expected < 2 * BUDGET as u32 + 1 {
                    match take(&mut ports) {
                        Some(Event::Packet(0, packet)) => {
                            assert_eq!(packet, next_expected.to_le_bytes(), "in order, none lost");
                            next_expected += 1;
                        }
                        Some(other) => panic!("only packets were sent: {other:?}"),
                        None => dropped += 1,
                    }
                }
                assert!(dropped > 0, "a call was dropped while it yielded");
                drop(ports);
                assert!(
                    fcx.recv(&mut peer).await.is_err(),
                    "the ports' link closed with them"
                );
                Ok(())
            },
        ))
        .unwrap();
    }

    /// Polls one call of `ports.next` once, with no waker to speak of, and
    /// drops it. `None` when the call did not finish in that poll.
    fn poll_once(ports: &mut Ports, fcx: &Cx) -> Option<Event> {
        let mut call = pin!(ports.next(fcx, None, |_| Poll::Pending));
        match call.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
            Poll::Ready(event) => Some(event.unwrap()),
            Poll::Pending => None,
        }
    }

    /// A port spends its budget and its peer closes. The call that comes
    /// to the close either hands it on or yields and is dropped. A new port
    /// then takes the slot with `replace`. The old port's close must not
    /// close the new one: the next event at the slot is the new port's
    /// packet.
    #[test]
    fn a_close_seen_before_a_replace_does_not_close_the_new_port() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(5),
            |fcx| async move {
                let (old, mut old_peer) = fictionet::pair();
                let mut ports = Ports::new(vec![old]);
                for _ in 0..BUDGET {
                    old_peer.send(Packet::new(vec![0]));
                }
                drop(old_peer);
                for _ in 0..BUDGET {
                    assert!(matches!(
                        poll_once(&mut ports, &fcx),
                        Some(Event::Packet(0, _))
                    ));
                }
                let at_close = poll_once(&mut ports, &fcx);
                assert!(
                    matches!(at_close, None | Some(Event::Closed(0))),
                    "the call that comes to the close: {at_close:?}"
                );
                let (new, mut new_peer) = fictionet::pair();
                ports.replace(0, new);
                new_peer.send(Packet::new(vec![1]));
                match poll_next(&mut ports, &fcx) {
                    Some(Event::Packet(0, packet)) => assert_eq!(packet, [1]),
                    other => panic!("the new port's packet comes next, not {other:?}"),
                }
                assert!(ports.is_open(0), "the new port is still open");
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A port spends its budget with a packet still queued, and the call
    /// that comes to it is dropped while it yields. The port is closed and
    /// its slot reused by a new port. The old port's packet must not come
    /// out as the new port's.
    #[test]
    fn a_packet_seen_before_a_slot_is_reused_does_not_arrive_from_the_new_port() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(6),
            |fcx| async move {
                let (old, mut old_peer) = fictionet::pair();
                let mut ports = Ports::new(vec![old]);
                for _ in 0..=BUDGET {
                    old_peer.send(Packet::new(vec![0]));
                }
                for _ in 0..BUDGET {
                    assert!(matches!(
                        poll_once(&mut ports, &fcx),
                        Some(Event::Packet(0, _))
                    ));
                }
                assert!(
                    poll_once(&mut ports, &fcx).is_none(),
                    "the call after a spent budget yields, and is dropped"
                );
                ports.close(0);
                let (new, mut new_peer) = fictionet::pair();
                assert_eq!(ports.add(new), 0, "the new port reuses the slot");
                new_peer.send(Packet::new(vec![1]));
                match poll_next(&mut ports, &fcx) {
                    Some(Event::Packet(0, packet)) => {
                        assert_eq!(packet, [1], "the packet came from the old port")
                    }
                    other => panic!("the new port's packet comes next, not {other:?}"),
                }
                Ok(())
            },
        ))
        .unwrap();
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

    /// A task that serves two ports, each fed a full budget of packets a
    /// turn, as a sandbox's filter is fed by its sandbox and by the
    /// answers coming back, keeps up with both: what one port is sent
    /// never waits behind what the other is sent, and its backlog stays
    /// within one turn's packets, until every packet is taken.
    #[test]
    fn a_port_fed_a_budget_a_turn_keeps_up_beside_another_as_busy() {
        const TURNS: usize = 32;
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(7),
            |fcx| async move {
                let (a, mut a_peer) = fictionet::pair();
                let (b, mut b_peer) = fictionet::pair();
                let taken = std::sync::Arc::new(fictionet::sync::Mutex::new([0usize; 2]));
                let counted = taken.clone();
                let server = fcx.spawn(move |fcx| async move {
                    let mut ports = Ports::new(vec![a, b]);
                    while ports.open() > 0 {
                        if let Event::Packet(i, _) =
                            ports.next(&fcx, None, |_| Poll::Pending).await?
                        {
                            counted.lock()[i] += 1;
                        }
                    }
                    Ok(())
                });
                let mut sent = 0;
                for _ in 0..TURNS {
                    for _ in 0..BUDGET {
                        a_peer.send(Packet::new(vec![0]));
                        b_peer.send(Packet::new(vec![1]));
                    }
                    sent += BUDGET;
                    fcx.yield_now().await?;
                    let now = *taken.lock();
                    for (port, &got) in now.iter().enumerate() {
                        assert!(
                            sent - got <= BUDGET,
                            "port {port} fell behind: {got} of {sent} taken"
                        );
                    }
                }
                drop((a_peer, b_peer));
                server.join(&fcx).await?;
                assert_eq!(*taken.lock(), [sent, sent], "every packet was taken");
                Ok(())
            },
        ))
        .unwrap();
    }
}
