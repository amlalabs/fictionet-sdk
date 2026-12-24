//! Liveness and timer timing over whole connection lifetimes: two hosts on
//! a lossy wire with a one-way delay, driven only by the wakes they report.
//! Each run checks that no host asks to be polled at a time it then does
//! nothing at (a busy poll), and the tests check that the connection makes
//! progress or ends when the RFCs say it must.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use crate::common::row_receive;
use crate::common::row_set;
use fictionet_layer_tcp::{
    ACK, Arenas, Built, Config, Conn, Ends, FAR, Fin, Memory, NO_RESET, Owed, Plan, Prepared,
    RESETS, Recovery, Run, Stamps, State, Syns, Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(receive_bytes: usize, send_bytes: usize, seed: u32) -> Host {
    let runs = runs_for(receive_bytes.max(send_bytes));
    let config = Config {
        connections: 1,
        receive_bytes,
        send_bytes,
        runs,
        early_runs: runs,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

#[test]
fn timeout_refusal_clears_persist_when_leaving_una() {
    let mut host = made(64, 64, 1);
    let row = &mut host.rows[0];
    row.incarnation.state = State::Established;
    row.incarnation.congestion.recovery = Recovery::Timeout;
    row.incarnation.send.una = 100;
    row.incarnation.send.next = 100;
    row.incarnation.send.max = 120;
    row.incarnation.send.window = 0;
    row.incarnation.timers.persist = 200;
    row.incarnation.timers.retransmit = 300;
    row.incarnation.timers.ack = 250;
    row.incarnation.timers.settle();

    let mut expected = row.incarnation.timers;
    expected.persist = FAR;
    expected.wake = 250;
    row.refused_after_sent(&DATA);
    assert_eq!(row.incarnation.send.next, 120);
    assert_eq!(row.incarnation.timers, expected);

    row.incarnation.agreed.stamps = Stamps::On;
    row.incarnation.send.next = 110;
    row.incarnation.timers.persist = 201;
    row.incarnation.timers.settle();
    let retry = row.incarnation.timers;
    row.refused_after_sent(&DATA);
    assert_eq!(row.incarnation.send.next, 120);
    assert_eq!(row.incarnation.timers, retry);
}

/// A refused segment of text in timeout recovery.
const DATA: Plan = Plan {
    seq: 100,
    text: 10,
    flags: ACK,
};

/// A refused acknowledgment alone, sent while a resend of SND.UNA waits:
/// nothing of the flight went, so SND.NXT stays at SND.UNA.
#[test]
fn timeout_refusal_of_an_empty_ack_keeps_the_cursor() {
    let mut host = made(64, 64, 1);
    {
        let row = &mut host.rows[0];
        row.incarnation.state = State::Established;
        row.incarnation.congestion.recovery = Recovery::Timeout;
        row.incarnation.send.una = 100;
        row.incarnation.send.next = 100;
        row.incarnation.send.max = 120;
        row.incarnation.timers.retransmit = 300;
        row.incarnation.timers.settle();
    }
    host.prepared = Prepared::Row(0);
    host.built = Built {
        plan: Plan {
            seq: 120,
            text: 0,
            flags: ACK,
        },
        ..Built::NONE
    };
    host.unsent_chosen(0);
    assert_eq!(host.rows[0].incarnation.send.next, 100);
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const AB: Network = Network::V4 {
    source: A,
    destination: B,
};
const BA: Network = Network::V4 {
    source: B,
    destination: A,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Dir {
    AtoB,
    BtoA,
}

/// A segment as seen on the wire.
#[derive(Clone, Debug)]
struct Seen {
    t: u64,
    dir: Dir,
    flags: u8,
    seq: u32,
    ack: u32,
    window: u16,
    len: usize,
    dropped: bool,
}

impl Seen {
    fn of(t: u64, dir: Dir, bytes: &[u8]) -> Self {
        let off = (bytes[12] >> 4) as usize * 4;
        Self {
            t,
            dir,
            flags: bytes[13],
            seq: u32::from_be_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]),
            ack: u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]),
            window: u16::from_be_bytes([bytes[14], bytes[15]]),
            len: bytes.len() - off,
            dropped: false,
        }
    }
    fn syn(&self) -> bool {
        self.flags & 0x02 != 0
    }
    fn fin(&self) -> bool {
        self.flags & 0x01 != 0
    }
    fn rst(&self) -> bool {
        self.flags & 0x04 != 0
    }
}

/// Two hosts, a wire with a fixed one-way delay, and what crossed it.
struct World {
    a: Host,
    b: Host,
    now: u64,
    delay: u64,
    flight: Vec<(u64, Dir, Vec<u8>)>,
    log: Vec<Seen>,
    /// Every wake a host reported, with the time it was reported at.
    wakes: Vec<(u64, u64, u64)>,
    /// Extra delay up to this, drawn per segment (reordering).
    jitter: u64,
    /// Percent of segments delivered twice.
    dup: u64,
    /// Percent of delivered segments marked CE.
    ce: u64,
    /// When set, CE marks only segments going this way.
    ce_only: Option<Dir>,
    rng: Rng,
    /// Clock jumps to a host's wake after which nothing moved.
    spurious: u64,
    jumps: u64,
    /// Which timer a spurious jump was for.
    spurious_kind: std::collections::BTreeMap<String, u64>,
    /// Segments delivered: (time, direction, seq, length incl. SYN/FIN).
    delivered: Vec<(u64, Dir, u32, u32)>,
}

#[derive(Debug)]
enum Stop {
    /// Nothing left to happen: both wakes FAR and nothing in flight.
    Quiet(u64),
    /// Reached the end time.
    End,
    /// A host asked for a poll at or before `now` and a poll at `now` did nothing.
    Busy(u64, u64, u64),
}

impl World {
    fn new(receive_bytes: usize, send_bytes: usize, delay: u64) -> Self {
        Self {
            a: made(receive_bytes, send_bytes, 1000),
            b: made(receive_bytes, send_bytes, 900_000),
            now: 0,
            delay,
            flight: Vec::new(),
            log: Vec::new(),
            wakes: Vec::new(),
            jitter: 0,
            dup: 0,
            ce: 0,
            ce_only: None,
            rng: Rng(7),
            spurious: 0,
            jumps: 0,
            spurious_kind: Default::default(),
            delivered: Vec::new(),
        }
    }

    fn when(&mut self) -> u64 {
        let j = if self.jitter > 0 {
            self.rng.below(self.jitter + 1)
        } else {
            0
        };
        self.now + self.delay + j
    }

    fn put(&mut self, dir: Dir, bytes: &[u8]) {
        let t = self.when();
        self.flight.push((t, dir, bytes.to_vec()));
        if self.dup > 0 && self.rng.below(100) < self.dup {
            let t = self.when();
            self.flight.push((t, dir, bytes.to_vec()));
        }
    }

    /// B listens on 80, A opens to it at `now`.
    fn open(&mut self) {
        self.b.rows[0]
            .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
            .unwrap();
        let ends = Ends {
            network: AB,
            local_port: 10000,
            remote_port: 80,
        };
        self.a.connect(0, ends, self.now).unwrap();
    }

    /// Pulls everything both hosts owe at `self.now`, putting it in flight
    /// unless `drop` says it is lost, and delivers everything due by now.
    /// Answers whether anything moved.
    fn pass(&mut self, drop: &mut dyn FnMut(&Seen, &World) -> bool) -> bool {
        let mut moved = false;
        let mut out = vec![0u8; 70000];
        loop {
            let mut any = false;
            // Deliveries due.
            let now = self.now;
            let mut i = 0;
            while i < self.flight.len() {
                if self.flight[i].0 <= now {
                    let (_, dir, bytes) = self.flight.remove(i);
                    let ce = self.ce > 0
                        && self.ce_only.is_none_or(|d| d == dir)
                        && self.rng.below(100) < self.ce;
                    {
                        let sn = Seen::of(now, dir, &bytes);
                        let l = sn.len as u32 + u32::from(sn.syn()) + u32::from(sn.fin());
                        self.delivered.push((now, dir, sn.seq, l));
                    }
                    match dir {
                        Dir::AtoB => {
                            let _ = self.b.take_with_ce(&AB, &bytes, Syns::Taken, ce, now);
                        }
                        Dir::BtoA => {
                            let _ = self.a.take_with_ce(&BA, &bytes, Syns::Taken, ce, now);
                        }
                    }
                    any = true;
                } else {
                    i += 1;
                }
            }
            while let Some((n, net)) = crate::common::pull(&mut self.a, &mut out, now) {
                assert_eq!(net, AB);
                let mut s = Seen::of(now, Dir::AtoB, &out[..n]);
                s.dropped = drop(&s, self);
                if !s.dropped {
                    self.put(Dir::AtoB, &out[..n]);
                }
                self.log.push(s);
                any = true;
            }
            while let Some((n, net)) = crate::common::pull(&mut self.b, &mut out, now) {
                assert_eq!(net, BA);
                let mut s = Seen::of(now, Dir::BtoA, &out[..n]);
                s.dropped = drop(&s, self);
                if !s.dropped {
                    self.put(Dir::BtoA, &out[..n]);
                }
                self.log.push(s);
                any = true;
            }
            if !any {
                return moved;
            }
            moved = true;
        }
    }

    /// Runs until `end`, moving the clock only to the next wake or delivery.
    fn run(&mut self, end: u64, drop: &mut dyn FnMut(&Seen, &World) -> bool) -> Stop {
        self.run_observed(end, drop, |_| {})
    }

    fn run_observed(
        &mut self,
        end: u64,
        drop: &mut dyn FnMut(&Seen, &World) -> bool,
        mut observe: impl FnMut(&World),
    ) -> Stop {
        let mut idle_passes = 0;
        let mut jumped_to_host = false;
        let mut kind = String::new();
        let mut kind_a = false;
        loop {
            let moved = self.pass(drop);
            observe(self);
            if jumped_to_host {
                self.jumps += 1;
                if !moved {
                    self.spurious += 1;
                    *self.spurious_kind.entry(kind.clone()).or_default() += 1;
                    if kind.contains("unsent=true hold=true wnd0=false")
                        && std::env::var("SPUR").is_ok()
                    {
                        let r = if kind_a {
                            &self.a.rows[0]
                        } else {
                            &self.b.rows[0]
                        };
                        eprintln!("spurdump {}", dump(r));
                    }
                }
            }
            jumped_to_host = false;
            let wa = self.a.earliest();
            let wb = self.b.earliest();
            self.wakes.push((self.now, wa, wb));
            let wf = self.flight.iter().map(|f| f.0).min().unwrap_or(FAR);
            let w = wa.min(wb).min(wf);
            if w <= self.now {
                if moved {
                    idle_passes = 0;
                } else {
                    idle_passes += 1;
                    if idle_passes > 3 {
                        return Stop::Busy(self.now, wa, wb);
                    }
                }
                continue;
            }
            idle_passes = 0;
            if w == FAR {
                return Stop::Quiet(self.now);
            }
            if w > end {
                self.now = end;
                return Stop::End;
            }
            jumped_to_host = wa.min(wb) == w && wf > w;
            if jumped_to_host {
                kind_a = wa == w;
                let r = if wa == w {
                    &self.a.rows[0]
                } else {
                    &self.b.rows[0]
                };
                let t = r.incarnation.timers;
                kind = format!(
                    "{:?}:{}{}{}{}{} ka_owed={:?} outst={} unsent={} hold={} wnd0={} nagle={:?}",
                    r.incarnation.state,
                    if t.retransmit == w { "rtx " } else { "" },
                    if t.persist == w { "persist " } else { "" },
                    if t.ack == w { "ack " } else { "" },
                    if t.idle == w {
                        if r.incarnation.keep_alive_at == w {
                            "keepalive "
                        } else {
                            "usertimeout "
                        }
                    } else {
                        ""
                    },
                    if t.time_wait == w { "tw " } else { "" },
                    r.incarnation.keep_alive_owed,
                    r.incarnation.send.max > r.incarnation.send.una,
                    r.unsent() > 0,
                    r.incarnation.ecn.timer_hold,
                    r.incarnation.send.window == 0,
                    r.settings.nagle
                );
            }
            self.now = w;
        }
    }

    fn last_delivery(&self, dir: Dir) -> u64 {
        self.delivered
            .iter()
            .filter(|d| d.1 == dir)
            .map(|d| d.0)
            .max()
            .unwrap()
    }

    fn sent(&self, dir: Dir) -> impl Iterator<Item = &Seen> {
        self.log.iter().filter(move |s| s.dir == dir)
    }
}

fn never(_: &Seen, _: &World) -> bool {
    false
}

/// A connected pair at time 1000, with a one-way delay of 10 ms.
fn connected(receive_bytes: usize, send_bytes: usize) -> World {
    let mut w = World::new(receive_bytes, send_bytes, 10);
    w.now = 1000;
    w.open();
    let stop = w.run(1100, &mut never);
    assert!(
        !matches!(stop, Stop::Busy(..)),
        "busy during handshake: {stop:?}"
    );
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
    assert_eq!(w.b.rows[0].incarnation.state, State::Established);
    w
}

fn timeline(w: &World, dir: Dir) -> String {
    w.sent(dir)
        .map(|s| {
            format!(
                "t={} f={:02x} seq={} ack={} win={} len={}{}",
                s.t,
                s.flags,
                s.seq,
                s.ack,
                s.window,
                s.len,
                if s.dropped { " DROPPED" } else { "" }
            )
        })
        .collect::<Vec<_>>()
        .join("\n")
}

// ---------------------------------------------------------------------------
// Baselines: things the RFCs fix, which the stack should already meet.
// ---------------------------------------------------------------------------

/// RFC 6298 (2.1), (5.5), (5.7) and RFC 9293 MUST-23: SYN retransmissions
/// at 1 s, then doubling; data after a SYN timeout starts at RTO 3 s.
#[test]
fn lost_syns_back_off_and_data_starts_at_three_seconds() {
    let mut w = World::new(4096, 4096, 10);
    w.now = 1000;
    w.open();
    let mut syns = 0;
    let stop = w.run(20_000, &mut |s: &Seen, _| {
        if s.dir == Dir::AtoB && s.syn() {
            syns += 1;
            syns <= 2
        } else {
            false
        }
    });
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let times: Vec<u64> = w.sent(Dir::AtoB).filter(|s| s.syn()).map(|s| s.t).collect();
    assert_eq!(times, vec![1000, 2000, 4000], "{}", timeline(&w, Dir::AtoB));
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
    assert_eq!(w.a.rows[0].rto_ms(), 3000, "RFC 6298 (5.7)");
}

/// A peer that goes silent with data outstanding: retransmissions back off
/// to the cap, never earlier than one RTO, and R2 (180 s) ends it.
#[test]
fn silent_peer_with_data_outstanding_is_closed_by_r2() {
    let mut w = connected(4096, 4096);
    let t0 = w.now;
    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let stop = w.run(t0 + 3_600_000, &mut |s: &Seen, _| s.dir == Dir::AtoB);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    let times: Vec<u64> = w
        .sent(Dir::AtoB)
        .filter(|s| s.len > 0)
        .map(|s| s.t)
        .collect();
    let gaps: Vec<u64> = times.windows(2).map(|p| p[1] - p[0]).collect();
    for g in &gaps {
        assert!(*g >= 1000 && *g <= 60_000, "gap {g}: {gaps:?}");
    }
    let closed_at = w.wakes.iter().rev().find(|x| x.1 == FAR).map(|x| x.0);
    eprintln!("data times {times:?} gaps {gaps:?} closed by {closed_at:?}");
}

/// Lost FIN and lost final ACK: LAST-ACK retransmits its FIN, the TIME-WAIT
/// side answers it and restarts 2 MSL; both end.
#[test]
fn lost_fin_and_lost_last_ack_both_end() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].close().unwrap();
    let mut dropped_fin = false;
    let mut dropped_last_ack = 0;
    let stop = w.run(w.now + 50, &mut |s: &Seen, _| {
        if s.dir == Dir::AtoB && s.fin() && !dropped_fin {
            dropped_fin = true;
            return true;
        }
        false
    });
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let stop = w.run(w.now + 10_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::FinWait2);
    assert_eq!(w.b.rows[0].incarnation.state, State::CloseWait);
    w.b.rows[0].close().unwrap();
    let stop = w.run(w.now + 600_000, &mut |s: &Seen, _| {
        if s.dir == Dir::AtoB && !s.fin() && s.len == 0 && dropped_last_ack < 3 {
            dropped_last_ack += 1;
            return true;
        }
        false
    });
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert_eq!(w.b.rows[0].incarnation.state, State::Closed);
}

/// Simultaneous close with the first FINs lost: CLOSING, then TIME-WAIT on
/// both sides, then both end at 2 MSL.
#[test]
fn simultaneous_close_with_loss_ends() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].close().unwrap();
    w.b.rows[0].close().unwrap();
    let mut fins = 0;
    let stop = w.run(w.now + 600_000, &mut |s: &Seen, _| {
        if s.fin() && fins < 2 {
            fins += 1;
            return true;
        }
        false
    });
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert_eq!(w.b.rows[0].incarnation.state, State::Closed);
}

// ---------------------------------------------------------------------------
// Zero windows.
// ---------------------------------------------------------------------------

/// The receiver never reads: the sender probes and stays open for hours
/// while the probes are answered (MUST-37), with no busy poll.
#[test]
fn zero_window_answered_for_hours_stays_open() {
    let mut w = connected(2048, 16384);
    crate::common::row_send(&mut w.a, 0, &[1; 16384]).unwrap();
    let stop = w.run(w.now + 4 * 3_600_000, &mut never);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
    let probes: Vec<u64> = w
        .sent(Dir::AtoB)
        .filter(|s| s.len > 0)
        .map(|s| s.t)
        .collect();
    assert!(probes.len() > 10);
}

/// The receiver reads after its window closed, and the window update it
/// sends is lost: the sender's probes must still find the open window.
#[test]
fn zero_window_with_lost_window_update_recovers() {
    let mut w = connected(2048, 16384);
    crate::common::row_send(&mut w.a, 0, &[1; 16384]).unwrap();
    let stop = w.run(w.now + 5_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let got = w.b.rows[0].recv_buffer.len;
    assert!(got > 0);
    w.b.rows[0].consume(got);
    let t_read = w.now;
    let mut lost = false;
    let stop = w.run(w.now + 600_000, &mut |s: &Seen, _| {
        if s.dir == Dir::BtoA && !lost && s.window > 0 {
            lost = true;
            return true;
        }
        false
    });
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let first_new = w
        .sent(Dir::AtoB)
        .find(|s| s.t > t_read && s.len > 1)
        .map(|s| s.t);
    assert!(
        first_new.is_some_and(|t| t <= t_read + 61_000),
        "read at {t_read}, first full segment after: {first_new:?}\n{}",
        timeline(&w, Dir::AtoB)
    );
}

/// The receiver never reads and the sender then closes: the FIN sits in
/// front of a zero window and the receiver answers every retransmission
/// of it. RFC 9293 3.8.6.1 (MUST-37): "As long as the receiving TCP peer
/// continues to send acknowledgments in response to the probe segments,
/// the sending TCP peer MUST allow the connection to stay open".
#[test]
fn fin_into_answered_zero_window_stays_open() {
    let mut w = connected(2048, 16384);
    crate::common::row_send(&mut w.a, 0, &[1; 2048]).unwrap();
    let stop = w.run(w.now + 5_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].send_buffer.len, 0, "all 2048 acknowledged");
    assert_eq!(w.b.rows[0].recv_buffer.len, 2048);
    w.a.rows[0].close().unwrap();
    let t_close = w.now;
    let stop = w.run(w.now + 3_600_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let answered = w
        .sent(Dir::BtoA)
        .filter(|s| s.t > t_close && s.window == 0)
        .count();
    eprintln!(
        "A:\n{}\nB:\n{}",
        tail(&timeline(&w, Dir::AtoB), 40),
        tail(&timeline(&w, Dir::BtoA), 20)
    );
    assert_eq!(
        w.a.rows[0].incarnation.state,
        State::FinWait1,
        "closed after {answered} zero-window answers from the peer\n{}",
        timeline(&w, Dir::AtoB)
    );
}

// ---------------------------------------------------------------------------
// FIN-WAIT-2.
// ---------------------------------------------------------------------------

/// Whether a row is waiting on the peer or owes a reply: a peer-waiting state,
/// or ESTABLISHED / CLOSE-WAIT with data outstanding, a FIN queued or sent,
/// text against a zero window, or an ACK owed.
fn waiting(r: &Conn<Vec<u8>, Vec<Run>>) -> bool {
    let i = &r.incarnation;
    match i.state {
        State::SynSent
        | State::SynReceived
        | State::FinWait1
        | State::FinWait2
        | State::Closing
        | State::LastAck
        | State::TimeWait => true,
        State::Established | State::CloseWait => {
            i.send.una < i.send.max
                || !matches!(i.send.fin, Fin::None)
                || (i.send.window == 0 && r.unsent() > 0)
                || i.ack_owed
        }
        _ => false,
    }
}

/// Whether the row satisfies bounded wait (`timers.wake < FAR || owes || now >= FAR / 2`).
fn bounded(r: &Conn<Vec<u8>, Vec<Run>>) -> bool {
    r.incarnation.timers.wake < FAR || r.owes || r.now >= FAR / 2
}

fn assert_bounded_wait(w: &World) {
    for (name, row) in [('A', &w.a.rows[0]), ('B', &w.b.rows[0])] {
        assert!(
            !waiting(row) || bounded(row),
            "host {name} at {}: {:?}",
            w.now,
            row.incarnation.state
        );
    }
}

/// A closes via application release, its FIN is acknowledged, and B never
/// sends its own FIN nor anything else. As Linux deletes an orphaned FIN-WAIT-2
/// socket after `tcp_fin_timeout` (60 s; net/ipv4/tcp_input.c
/// `tcp_rcv_state_process`, FIN-WAIT-1 case, and the FIN-WAIT-2 minisock of
/// tcp_minisocks.c), A is deleted 60 s after it entered FIN-WAIT-2, silently
/// (no reset).
#[test]
fn fin_wait_2_silent_peer_is_deleted_after_tcp_fin_timeout() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].release_application(w.now);
    let stop = w.run_observed(w.now + 100, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::FinWait2);
    assert_eq!(w.b.rows[0].incarnation.state, State::CloseWait);
    let a = &w.a.rows[0];
    assert!(waiting(a));
    assert!(a.incarnation.timers.wake < FAR);
    assert!(bounded(a));
    let entered = w.last_delivery(Dir::BtoA);
    assert_eq!(a.incarnation.timers.time_wait, entered + 60_000);
    let stop = w.run_observed(entered + 60_000 - 1, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::FinWait2);
    let stop = w.run_observed(entered + 3_600_000, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    let closed_at = w
        .wakes
        .iter()
        .find(|x| x.0 > entered && x.1 == FAR)
        .map(|x| x.0);
    assert_eq!(closed_at, Some(entered + 60_000));
    assert!(w.sent(Dir::AtoB).all(|s| !s.rst()));
    assert!(w.a.rows[0].take_report().is_none());
}

/// Closing the send side while an application reader still owns the socket
/// keeps FIN-WAIT-2 open without timing out, so RECEIVE continues to work.
#[test]
fn fin_wait_2_socket_with_a_reader_stays_open() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].close().unwrap();
    let stop = w.run(w.now + 60_100, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::FinWait2);
    crate::common::row_send(&mut w.b, 0, &[5]).unwrap();
    let stop = w.run(w.now + 100, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].recv_buffer.len, 1);
    w.a.rows[0].consume(1);
}

/// In FIN-WAIT-2 the peer trickles one octet every 59 s. The transport
/// receives the octet while the application has no access to the row.
/// The deadline runs from the
/// entry to FIN-WAIT-2 and new text does not restart it: a peer that
/// trickles text cannot hold the slot, and A is deleted 60 s after it
/// entered FIN-WAIT-2, silently (no reset).
#[test]
fn fin_wait_2_trickling_peer_is_deleted_after_tcp_fin_timeout() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].release_application(w.now);
    let stop = w.run(w.now + 100, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::FinWait2);
    let entered = w.last_delivery(Dir::BtoA);
    let mut heard = 0;
    for _ in 0..4 {
        let at = w.now + 59_000;
        let stop = w.run(at, &mut never);
        assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
        if w.a.rows[0].incarnation.state != State::FinWait2 {
            break;
        }
        crate::common::row_send(&mut w.b, 0, &[5]).unwrap();
        let stop = w.run(w.now + 100, &mut never);
        assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
        heard = w.a.rows[0].recv_buffer.len;
        assert_eq!(
            w.a.read_recv_at(w.now, 0, &mut [0]),
            Err(fictionet_interface_streams::tcp::TcpError::ConnectionDoesNotExist),
        );
    }
    assert!(heard > 0, "A took the first octet in FIN-WAIT-2");
    let stop = w.run(entered + 3_600_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    let closed_at = w
        .wakes
        .iter()
        .find(|x| x.0 > entered && x.1 == FAR)
        .map(|x| x.0);
    assert_eq!(closed_at, Some(entered + 60_000));
    assert!(w.sent(Dir::AtoB).all(|s| !s.rst()));
}

/// Orphaned FIN-WAIT-2, peer gone: the peer acknowledges our FIN and then
/// vanishes (crash, partition). The FIN-WAIT-2 deadline still ends the row.
#[test]
fn fin_wait_2_with_vanished_peer_ends() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].release_application(w.now);
    let stop = w.run_observed(w.now + 1_000, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    let stop = w.run_observed(w.now + 7_200_000, &mut |_, _| true, assert_bounded_wait);
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
}

/// Orphaned FIN-WAIT-2 with a user timeout set and keep-alives off: the user
/// timeout arms nothing here (`user_timeout_deadline` answers FAR with nothing
/// outstanding), and the FIN-WAIT-2 deadline bounds the wait.
#[test]
fn fin_wait_2_with_user_timeout_is_bounded() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_user_timeout(300_000);
    w.a.rows[0].release_application(w.now);
    let stop = w.run_observed(w.now + 1_000, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::FinWait2);
    assert_eq!(a.incarnation.user_timeout_at, FAR);
    assert!(a.incarnation.timers.wake < FAR);
    assert!(bounded(a));
}

/// With keep-alives on, FIN-WAIT-2 arms the keep-alive deadline.
#[test]
fn fin_wait_2_with_keep_alive_is_bounded() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_keep_alive(10_000);
    w.a.rows[0].close().unwrap();
    let stop = w.run_observed(w.now + 60_000, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::FinWait2);
    assert!(a.incarnation.timers.wake < FAR);
}

/// R2 set to FAR and a silent peer with data outstanding: the retransmission
/// timer stays armed, so bounded wait holds, while the connection stays open.
#[test]
fn infinite_r2_retransmits_forever() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_r2(FAR);
    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let stop = w.run_observed(w.now + 3_600_000, &mut |_, _| true, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::Established);
    assert!(a.incarnation.timers.retransmit < FAR);
}

/// Releasing one end and closing the other stays bounded at every stop
/// (FIN-WAIT-1, FIN-WAIT-2, LAST-ACK, and TIME-WAIT all arm a deadline).
#[test]
fn full_close_meets_bounded_wait() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].release_application(w.now);
    let stop = w.run_observed(w.now + 1_000, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    w.b.rows[0].close().unwrap();
    let stop = w.run_observed(w.now + 600_000, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert_eq!(w.b.rows[0].incarnation.state, State::Closed);
}

#[test]
fn orphan_fin_wait_deadline_at_the_last_clock_tick() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].close().unwrap();
    w.run(w.now + 100, &mut never);
    let row = &mut w.a.rows[0];
    assert_eq!(row.incarnation.state, State::FinWait2);
    let release = FAR - 60_000;
    row.release_application(release);
    row.tick(FAR - 1);
    assert_eq!(row.incarnation.state, State::FinWait2);
    let _ = w.a.offer(0, FAR);
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
}

/// `set_fin_timeout(FAR)` no longer waits forever: the timeout is clamped
/// to 120 seconds, so orphaned FIN-WAIT-2 with a silent peer arms a deadline
/// and the row is deleted at the bound.
#[test]
fn fin_timeout_far_is_clamped_to_tcp_fin_timeout_max() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_fin_timeout(FAR);
    w.a.rows[0].release_application(w.now);
    let stop = w.run_observed(w.now + 1_000, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::FinWait2);
    assert!(a.incarnation.timers.wake < FAR);
    assert!(bounded(a));
    let deadline = w.last_delivery(Dir::BtoA) + 120_000;
    assert_eq!(a.incarnation.timers.time_wait, deadline);
    let stop = w.run_observed(deadline - 1, &mut never, assert_bounded_wait);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::FinWait2);
    let stop = w.run_observed(deadline, &mut never, assert_bounded_wait);
    assert!(
        matches!(stop, Stop::Quiet(at) if at == deadline),
        "{stop:?}"
    );
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
}

// ---------------------------------------------------------------------------
// Keep-alives and the user timeout.
// ---------------------------------------------------------------------------

/// Keep-alives on, peer silent, no user timeout: the first keep-alive
/// goes after the idle interval, the next ones every 75 s, and after
/// 9 unanswered probes an active RST is sent before deleting the row.
#[test]
fn keep_alive_silent_peer_no_user_timeout_closes_with_reset_after_linux_probes() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_keep_alive(10_000);
    let t0 = w.now;
    let snd_nxt = w.a.rows[0].incarnation.send.max as u32;
    let heard = w
        .delivered
        .iter()
        .filter(|d| d.1 == Dir::BtoA)
        .map(|d| d.0)
        .max()
        .unwrap();
    let stop = w.run(t0 + 3_600_000, &mut |s: &Seen, _| s.dir == Dir::AtoB);
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    let ka: Vec<u64> = w
        .sent(Dir::AtoB)
        .filter(|s| s.t > t0 && !s.rst())
        .map(|s| s.t)
        .collect();
    assert_eq!(ka.len(), 9, "{ka:?}");
    assert_eq!(ka[0], heard + 10_000, "{ka:?}");
    for p in ka.windows(2) {
        assert_eq!(p[1] - p[0], 75_000, "{ka:?}");
    }
    let rsts: Vec<&Seen> = w.sent(Dir::AtoB).filter(|s| s.t > t0 && s.rst()).collect();
    assert_eq!(rsts.len(), 1, "{rsts:?}");
    assert_eq!(rsts[0].t, ka[8] + 75_000);
    assert_eq!(rsts[0].seq, snd_nxt);
    assert_eq!(rsts[0].flags & 0x10, 0);
    assert_eq!(rsts[0].len, 0);
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    let closed_at = w.wakes.iter().find(|x| x.0 > t0 && x.1 == FAR).map(|x| x.0);
    assert_eq!(closed_at, Some(ka[8] + 75_000), "{ka:?}");
}

/// A keep-alive goes only once nothing was heard for the interval in force
/// (RFC 9293 section 3.8.4, MUST-26), as Linux's `tcp_keepalive_timer`
/// checks before each probe: raising the interval after an unanswered
/// keep-alive moves the next one to the new interval after the peer was
/// last heard, past `tcp_keepalive_intvl`.
#[test]
fn keep_alive_after_raised_interval_waits_for_it() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_keep_alive(10_000);
    let t0 = w.now;
    let heard = w
        .delivered
        .iter()
        .filter(|d| d.1 == Dir::BtoA)
        .map(|d| d.0)
        .max()
        .unwrap();
    let stop = w.run(heard + 10_001, &mut |s: &Seen, _| s.dir == Dir::AtoB);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.probes_unanswered, 1);
    w.a.rows[0].set_keep_alive(200_000);
    let stop = w.run(heard + 400_000, &mut |s: &Seen, _| s.dir == Dir::AtoB);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let ka: Vec<u64> = w
        .sent(Dir::AtoB)
        .filter(|s| s.t > t0)
        .map(|s| s.t)
        .collect();
    assert_eq!(ka[0], heard + 10_000, "{ka:?}");
    assert_eq!(ka[1], heard + 200_000, "{ka:?}");
    assert_eq!(ka[2], heard + 275_000, "{ka:?}");
}

/// Keep-alives on and answered: the connection stays open for hours.
#[test]
fn keep_alive_answered_peer_stays_open() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_keep_alive(10_000);
    let t0 = w.now;
    let stop = w.run(t0 + 3_600_000, &mut never);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    assert!(w.sent(Dir::AtoB).filter(|s| s.t > t0).count() > 100);
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
}

/// Keep-alives on and a shorter user timeout: once at least two probes go
/// unanswered, user timeout closes the connection silently with `Aborted`.
#[test]
fn keep_alive_silent_peer_with_user_timeout_closes() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_keep_alive(10_000);
    w.a.rows[0].set_user_timeout(60_000);
    let t0 = w.now;
    let heard = w
        .delivered
        .iter()
        .filter(|d| d.1 == Dir::BtoA)
        .map(|d| d.0)
        .max()
        .unwrap();
    let rto = u64::try_from(w.a.rows[0].incarnation.rtt.rto()).unwrap();
    let stop = w.run(t0 + 3_600_000, &mut |s: &Seen, _| s.dir == Dir::AtoB);
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    let ka: Vec<u64> = w
        .sent(Dir::AtoB)
        .filter(|s| s.t > t0 && !s.rst())
        .map(|s| s.t)
        .collect();
    assert_eq!(ka, vec![heard + 10_000, heard + 85_000]);
    assert_eq!(w.sent(Dir::AtoB).filter(|s| s.t > t0 && s.rst()).count(), 0);
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        w.a.rows[0].reports.close,
        fictionet_layer_tcp::CloseReport::Aborted
    );
    let closed_at = w.wakes.iter().find(|x| x.0 > t0 && x.1 == FAR).map(|x| x.0);
    assert_eq!(closed_at, Some(ka[1] + rto), "{ka:?}, rto={rto}");
}

/// Keep-alives on and a longer user timeout than `keep_alive_probes`: user
/// timeout governs and suppresses the probe-count abort, so probes continue
/// past `keep_alive_probes` with no `<RST>` until user timeout closes silently.
#[test]
fn keep_alive_longer_user_timeout_suppresses_probe_limit_abort() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_keep_alive(10_000);
    w.a.rows[0].set_keep_alive_intvl(75_000);
    w.a.rows[0].set_keep_alive_probes(3);
    w.a.rows[0].set_user_timeout(400_000);
    let t0 = w.now;
    let heard = w
        .delivered
        .iter()
        .filter(|d| d.1 == Dir::BtoA)
        .map(|d| d.0)
        .max()
        .unwrap();
    let stop = w.run(t0 + 3_600_000, &mut |s: &Seen, _| s.dir == Dir::AtoB);
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    let ka: Vec<u64> = w
        .sent(Dir::AtoB)
        .filter(|s| s.t > t0 && !s.rst())
        .map(|s| s.t)
        .collect();
    assert!(ka.len() > 3, "probes suppressed by user timeout: {ka:?}");
    assert_eq!(ka.len(), 6, "{ka:?}");
    assert_eq!(ka[0], heard + 10_000, "{ka:?}");
    for p in ka.windows(2) {
        assert_eq!(p[1] - p[0], 75_000, "{ka:?}");
    }
    assert_eq!(w.sent(Dir::AtoB).filter(|s| s.t > t0 && s.rst()).count(), 0);
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        w.a.rows[0].reports.close,
        fictionet_layer_tcp::CloseReport::Aborted
    );
    let closed_at = w.wakes.iter().find(|x| x.0 > t0 && x.1 == FAR).map(|x| x.0);
    assert_eq!(closed_at, Some(heard + 400_000), "{ka:?}");
}

/// A keep-alive comes due while an acknowledgment is also owed (here a
/// window update after the application read a full buffer). A keep-alive
/// carries SEG.SEQ = SND.NXT-1 (RFC 9293 section 3.8.4), which the peer
/// finds not acceptable and drops after acknowledging it, without
/// processing its ACK field or window (section 3.10.7.4, first check).
/// The owed acknowledgment must still go with SEG.SEQ = SND.NXT, so the
/// peer learns the window opened and sends at once instead of waiting
/// for its persist timer.
#[test]
fn keep_alive_due_does_not_swallow_an_owed_window_update() {
    let mut w = connected(4096, 4096);
    w.a.rows[0].set_keep_alive(10_000);
    crate::common::row_send(&mut w.b, 0, &[2; 4096]).unwrap();
    let stop = w.run(w.now + 2_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].recv_buffer.len, 4096);
    assert_eq!(w.b.rows[0].incarnation.send.window, 0);
    let due = w.a.rows[0].incarnation.keep_alive_at;
    let stop = w.run(due - 1, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    w.now = due;
    w.a.fire_timers(due);
    w.a.rows[0].consume(4096);
    crate::common::row_send(&mut w.b, 0, &[3; 1000]).unwrap();
    let stop = w.run(due + 5_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let update = w
        .sent(Dir::AtoB)
        .find(|s| s.t >= due && s.window > 0)
        .expect("A offers its window again");
    let nxt = w.a.rows[0].incarnation.send.next as u32;
    assert_eq!(
        update.seq,
        nxt,
        "window update not at SND.NXT\nA:\n{}",
        tail(&timeline(&w, Dir::AtoB), 6)
    );
    let first = w
        .sent(Dir::BtoA)
        .find(|s| s.t >= due && s.len > 0)
        .map(|s| s.t - due);
    assert!(
        first.is_some_and(|d| d <= 4 * w.delay),
        "B's data waited {first:?} ms after the window opened\nA:\n{}\nB:\n{}",
        tail(&timeline(&w, Dir::AtoB), 6),
        tail(&timeline(&w, Dir::BtoA), 6)
    );
}

// ---------------------------------------------------------------------------
// The randomized hunt.
// ---------------------------------------------------------------------------

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Random loss, random application calls and random settings; after the
/// loss stops, every byte written must arrive and both ends must finish
/// closing. No host may ever busy-poll, and no connection may sit with
/// work to do and no wake.
#[test]
fn random_lifetimes_make_progress() {
    let mut failures = Vec::new();
    let only: Option<u64> = std::env::var("SEED").ok().map(|v| v.parse().unwrap());
    let n: u64 = std::env::var("SEEDS")
        .ok()
        .map(|v| v.parse().unwrap())
        .unwrap_or(50);
    for seed in 1..=n {
        if only.is_some_and(|o| o != seed) {
            continue;
        }
        if let Err(e) = one_lifetime(seed) {
            failures.push(format!("seed {seed}: {e}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

fn one_lifetime(seed: u64) -> Result<(), String> {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let rbuf = [1024usize, 2048, 4096, 16384][rng.below(4) as usize];
    let sbuf = [1024usize, 4096, 16384][rng.below(3) as usize];
    let delay = [1u64, 10, 100, 400][rng.below(4) as usize];
    let mut w = World::new(rbuf, sbuf, delay);
    w.now = match rng.below(4) {
        0 => 1 + rng.below(1_000_000),
        1 => (1u64 << 32) - 1 - rng.below(150_000),
        2 => (5u64 << 32) - 1 - rng.below(150_000),
        _ => (1u64 << 62) + rng.below(1_000_000),
    };
    w.rng = Rng(seed.wrapping_mul(31) | 1);
    if rng.below(2) == 0 {
        w.jitter = delay;
    }
    if rng.below(3) == 0 {
        w.dup = 5;
    }
    let ecn = rng.below(3) == 0 && std::env::var("NOECN").is_err();
    if ecn {
        w.ce = 5;
    }
    let mut knobs = Vec::new();
    w.open();
    if ecn {
        w.a.rows[0].set_ecn(true);
        w.b.rows[0].set_ecn(true);
        knobs.push("ecn");
    }
    if rng.below(2) == 0 {
        w.a.rows[0].set_timestamps(true);
        w.b.rows[0].set_timestamps(true);
        knobs.push("ts");
    }
    #[cfg(feature = "cubic")]
    if rng.below(2) == 0 {
        w.a.rows[0].set_congestion_control(fictionet_layer_tcp::Algorithm::Cubic);
        w.b.rows[0].set_congestion_control(fictionet_layer_tcp::Algorithm::Cubic);
        knobs.push("cubic");
    }
    if rng.below(2) == 0 {
        w.a.rows[0].settings.ack_delay_ms = 200;
        w.b.rows[0].settings.ack_delay_ms = 200;
        knobs.push("delack");
    }
    if rng.below(3) == 0 {
        row_set(
            &mut w.a,
            0,
            fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
        );
        knobs.push("nonagle");
    }
    if rng.below(3) == 0 {
        w.a.rows[0].set_keep_alive(1 + rng.below(20_000));
        w.b.rows[0].set_keep_alive(1 + rng.below(20_000));
        knobs.push("keepalive");
    }
    if rng.below(4) == 0 {
        w.a.rows[0].set_user_timeout(300_000 + rng.below(300_000));
        knobs.push("usertimeout");
    }
    let noloss = std::env::var("NOLOSS").is_ok();
    let slow = std::env::var("SLOWREAD").is_ok();
    let loss = if noloss { 0 } else { rng.below(20) };
    if noloss {
        w.dup = 0;
    }
    let mut drng = Rng(seed ^ 0xabcdef);
    let mut lossy = |_: &Seen, _: &World| drng.below(100) < loss;
    let total_a = 20_000usize;
    let total_b = if std::env::var("ONEWAY").is_ok() {
        0
    } else {
        5_000usize
    };
    let mut wrote_a = 0usize;
    let mut wrote_b = 0usize;
    let mut read_b = 0usize;
    let mut read_a = 0usize;
    let mut a_closed = false;
    let mut b_closed = false;
    let lossy_until = w.now + if slow { 1_500_000 } else { 200_000 };
    let mut steps = 0;
    while w.now < lossy_until {
        steps += 1;
        let step_end = w.now + 1 + rng.below(3_000);
        if std::env::var("DBG").is_ok() {
            eprintln!(
                "dbg {} A {}\ndbg   B {}",
                w.now,
                dump(&w.a.rows[0]),
                dump(&w.b.rows[0])
            );
        }
        match w.run(step_end, &mut lossy) {
            Stop::Busy(t, wa, wb) => {
                return Err(format!(
                    "busy at {t}: wakes {wa} {wb}; A {:?} B {:?} {knobs:?}",
                    w.a.rows[0].incarnation.state, w.b.rows[0].incarnation.state
                ));
            }
            Stop::Quiet(_) => {
                let a = &w.a.rows[0];
                let b = &w.b.rows[0];
                let live =
                    a.incarnation.state != State::Closed && b.incarnation.state != State::Closed;
                let work = a.incarnation.send.max > a.incarnation.send.una
                    || b.incarnation.send.max > b.incarnation.send.una
                    || (a.unsent() > 0 && b.recv_buffer.len < 100)
                    || (b.unsent() > 0 && a.recv_buffer.len < 100);
                if live && work {
                    return Err(format!(
                        "stuck: both quiet with work at {}\nrowA {}\nrowB {}",
                        w.now,
                        dump(a),
                        dump(b)
                    ));
                }
                w.now = step_end;
            }
            _ => {}
        }
        if ended(&w) {
            break;
        }
        // Application steps.
        if wrote_a < total_a && !a_closed && rng.below(2) == 0 {
            let n = (1 + rng.below(3000) as usize).min(total_a - wrote_a);
            let data: Vec<u8> = (wrote_a..wrote_a + n).map(|i| i as u8).collect();
            if let Ok(k) = crate::common::row_send(&mut w.a, 0, &data) {
                wrote_a += k;
            }
        }
        if wrote_b < total_b && !b_closed && rng.below(3) == 0 {
            let n = (1 + rng.below(500) as usize).min(total_b - wrote_b);
            let data: Vec<u8> = (wrote_b..wrote_b + n).map(|i| (i as u8) ^ 0x55).collect();
            if let Ok(k) = crate::common::row_send(&mut w.b, 0, &data) {
                wrote_b += k;
            }
        }
        if (!slow && rng.below(3) != 0) || (slow && rng.below(150) == 0) {
            let q = w.b.rows[0].recv_buffer.len;
            let k = if q == 0 {
                0
            } else {
                1 + rng.below(q as u64) as usize
            };
            check_read(&w.b.rows[0], read_b, k, 0)?;
            w.b.rows[0].consume(k);
            read_b += k;
        }
        if rng.below(2) == 0 {
            let q = w.a.rows[0].recv_buffer.len;
            check_read(&w.a.rows[0], read_a, q, 0x55)?;
            w.a.rows[0].consume(q);
            read_a += q;
        }
        if wrote_a == total_a && !a_closed && rng.below(5) == 0 {
            a_closed = w.a.rows[0].close().is_ok();
        }
        if wrote_b == total_b && !b_closed && rng.below(5) == 0 {
            b_closed = w.b.rows[0].close().is_ok();
        }
        if steps > 100_000 {
            return Err("too many steps".into());
        }
    }
    if ended(&w) {
        // An R2 abort under heavy loss is allowed; nothing more to check.
        eprintln!(
            "seed outcome: closed in lossy phase {:?} {:?} (loss {loss}%)",
            w.a.rows[0].reports.close, w.b.rows[0].reports.close
        );
        if noloss && std::env::var("SHOW").is_ok() {
            eprintln!(
                "knobs {knobs:?}\nrowA {}\nrowB {}\nA:\n{}\nB:\n{}",
                dump(&w.a.rows[0]),
                dump(&w.b.rows[0]),
                tail(&timeline(&w, Dir::AtoB), 40),
                tail(&timeline(&w, Dir::BtoA), 40)
            );
        }
        return Ok(());
    }
    // Loss stops; the apps finish their writes, read everything, close.
    let mut guard = 0;
    loop {
        guard += 1;
        if guard > 2000 {
            return Err(format!(
                "no finish {knobs:?} closed {a_closed} {b_closed}\nrowA {}\nrowB {}\n: A {:?} B {:?} wrote {wrote_a}/{wrote_b} read {read_b}/{read_a} a_sendq {} b_sendq {} reports {:?} {:?}\nA:\n{}\nB:\n{}",
                dump(&w.a.rows[0]),
                dump(&w.b.rows[0]),
                w.a.rows[0].incarnation.state,
                w.b.rows[0].incarnation.state,
                w.a.rows[0].send_buffer.len,
                w.b.rows[0].send_buffer.len,
                w.a.rows[0].reports.close,
                w.b.rows[0].reports.close,
                tail(&timeline(&w, Dir::AtoB), 20),
                tail(&timeline(&w, Dir::BtoA), 25)
            ));
        }
        if wrote_a < total_a {
            let n = (total_a - wrote_a).min(4000);
            let data: Vec<u8> = (wrote_a..wrote_a + n).map(|i| i as u8).collect();
            if let Ok(k) = crate::common::row_send(&mut w.a, 0, &data) {
                wrote_a += k;
            }
        }
        if wrote_b < total_b {
            let n = total_b - wrote_b;
            let data: Vec<u8> = (wrote_b..wrote_b + n).map(|i| (i as u8) ^ 0x55).collect();
            if let Ok(k) = crate::common::row_send(&mut w.b, 0, &data) {
                wrote_b += k;
            }
        }
        let q = w.b.rows[0].recv_buffer.len;
        check_read(&w.b.rows[0], read_b, q, 0)?;
        w.b.rows[0].consume(q);
        read_b += q;
        let q = w.a.rows[0].recv_buffer.len;
        check_read(&w.a.rows[0], read_a, q, 0x55)?;
        w.a.rows[0].consume(q);
        read_a += q;
        if wrote_a == total_a && !a_closed {
            a_closed = w.a.rows[0].close().is_ok();
        }
        if wrote_b == total_b && !b_closed {
            b_closed = w.b.rows[0].close().is_ok();
        }
        let before = w.now;
        let aborted = |w: &World| ended(w);
        if aborted(&w) {
            eprintln!("seed outcome: aborted at {} (loss {loss}%)", w.now);
            return Ok(());
        }
        match w.run(w.now + 120_000, &mut never) {
            Stop::Busy(t, wa, wb) => {
                return Err(format!(
                    "busy (no loss) at {t}: wakes {wa} {wb}; A {:?} B {:?} {knobs:?}\nrowA {}\nrowB {}\nA:\n{}\nB:\n{}",
                    w.a.rows[0].incarnation.state,
                    w.b.rows[0].incarnation.state,
                    dump(&w.a.rows[0]),
                    dump(&w.b.rows[0]),
                    tail(&timeline(&w, Dir::AtoB), 15),
                    tail(&timeline(&w, Dir::BtoA), 15)
                ));
            }
            Stop::Quiet(_) => {
                let a = w.a.rows[0].incarnation.state;
                let b = w.b.rows[0].incarnation.state;
                if ended(&w) {
                    eprintln!("seed outcome: aborted late");
                    return Ok(());
                }
                if a == State::Closed && b == State::Closed {
                    if read_b != total_a || read_a != total_b {
                        return Err(format!(
                            "closed with read {read_b}/{total_a} and {read_a}/{total_b} reports A {:?} B {:?}\nA:\n{}\nB:\n{}",
                            w.a.rows[0].reports.close,
                            w.b.rows[0].reports.close,
                            tail(&timeline(&w, Dir::AtoB), 25),
                            tail(&timeline(&w, Dir::BtoA), 25)
                        ));
                    }
                    eprintln!(
                        "seed outcome: clean at {} spurious {}/{} {:?}",
                        w.now, w.spurious, w.jumps, knobs
                    );
                    if noloss {
                        let (d1, t1) = worst_ack_delay(&w, Dir::AtoB);
                        let (d2, t2) = worst_ack_delay(&w, Dir::BtoA);
                        eprintln!("ackdelay {d1} at {t1} / {d2} at {t2} {knobs:?}");
                    }
                    for (k, v) in &w.spurious_kind {
                        eprintln!("spurkind {v} {k} {knobs:?}");
                    }
                    return Ok(());
                }
                let a_work = w.a.rows[0].send_buffer.len > 0;
                let b_work = w.b.rows[0].send_buffer.len > 0;
                if (a_work || b_work) && w.now == before {
                    return Err(format!(
                        "stuck: no wake with work left at {}: A {:?} sendq {} B {:?} sendq {}",
                        w.now, a, w.a.rows[0].send_buffer.len, b, w.b.rows[0].send_buffer.len
                    ));
                }
            }
            Stop::End => {}
        }
    }
}

fn dump(r: &Conn<Vec<u8>, Vec<Run>>) -> String {
    format!(
        "state {:?} now {} owes {} ack_owed {} fin {:?} una {} next {} max {} wnd {} maxwnd {} buf {} unsent {} timers {:?} idle {:?} ka_owed {:?} ka_at {} ut_at {} resend {:?} recov {:?} cwnd {} ecn_hold {} cold {} rto {} plan {:?}",
        r.incarnation.state,
        r.now,
        r.owes,
        r.incarnation.ack_owed,
        r.incarnation.send.fin,
        r.incarnation.send.una,
        r.incarnation.send.next,
        r.incarnation.send.max,
        r.incarnation.send.window,
        r.incarnation.send.max_window,
        r.send_buffer.len,
        r.unsent(),
        r.incarnation.timers,
        r.incarnation.idle,
        r.incarnation.keep_alive_owed,
        r.incarnation.keep_alive_at,
        r.incarnation.user_timeout_at,
        r.incarnation.resend,
        r.incarnation.congestion.recovery,
        r.incarnation.congestion.cwnd,
        r.incarnation.ecn.timer_hold,
        r.incarnation.cold_mask,
        r.rto_ms(),
        r.plan()
    )
}

/// The longest time from a segment's delivery to B until B sent an ACK
/// covering it, over segments that occupy sequence space and lie at or
/// below what B later acknowledged.
fn worst_ack_delay(w: &World, to: Dir) -> (u64, u64) {
    let back = if to == Dir::AtoB {
        Dir::BtoA
    } else {
        Dir::AtoB
    };
    let acks: Vec<&Seen> = w
        .sent(back)
        .filter(|s| s.flags & 0x10 != 0 && !s.rst())
        .collect();
    let mut worst = (0, 0);
    for &(t, d, seq, len) in &w.delivered {
        if d != to || len == 0 {
            continue;
        }
        let end = seq.wrapping_add(len);
        let _ = end;
        if let Some(a) = acks.iter().find(|a| a.t >= t)
            && a.t - t > worst.0
        {
            worst = (a.t - t, t);
        }
    }
    worst
}

fn ended(w: &World) -> bool {
    use fictionet_layer_tcp::CloseReport::{Aborted, UserTimeout};
    matches!(w.a.rows[0].reports.close, Aborted | UserTimeout)
        || matches!(w.b.rows[0].reports.close, Aborted | UserTimeout)
}

fn check_read(row: &Conn<Vec<u8>, Vec<Run>>, from: usize, k: usize, xor: u8) -> Result<(), String> {
    let (x, y) = row.readable();
    let all: Vec<u8> = x.iter().chain(y.iter()).copied().take(k).collect();
    for (i, b) in all.iter().enumerate() {
        if *b != ((from + i) as u8) ^ xor {
            return Err(format!("wrong byte at {}", from + i));
        }
    }
    Ok(())
}

fn tail(s: &str, n: usize) -> String {
    let lines: Vec<&str> = s.lines().collect();
    lines[lines.len().saturating_sub(n)..].join("\n")
}

// ---------------------------------------------------------------------------
// Reproductions of what the randomized hunt found.
// ---------------------------------------------------------------------------

/// The receiver keeps its window closed for ten minutes and answers every
/// probe (MUST-37: the connection stays open), then reads everything. The
/// sender must now deliver the rest; the answered zero-window time is not a
/// retransmission stall (RFC 9293 3.8.3 R2, 3.8.6.1 MUST-37).
#[test]
fn zero_window_reopened_after_long_answered_period_delivers() {
    let mut w = connected(2048, 16384);
    crate::common::row_send(&mut w.a, 0, &[1; 16384]).unwrap();
    let stop = w.run(w.now + 600_000, &mut never);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
    let mut read = 0;
    let mut busy = None;
    for _ in 0..200 {
        let q = w.b.rows[0].recv_buffer.len;
        w.b.rows[0].consume(q);
        read += q;
        if let Stop::Busy(t, wa, wb) = w.run(w.now + 5_000, &mut never) {
            busy = Some((t, wa, wb));
            break;
        }
        if w.a.rows[0].incarnation.state == State::Closed {
            break;
        }
    }
    let q = w.b.rows[0].recv_buffer.len;
    read += q;
    assert!(
        busy.is_none() && read == 16384 && w.a.rows[0].incarnation.state == State::Established,
        "busy {busy:?}; read {read} of 16384; A {:?} report {:?}\nrowA {}\nA:\n{}\nB:\n{}",
        w.a.rows[0].incarnation.state,
        w.a.rows[0].reports.close,
        dump(&w.a.rows[0]),
        tail(&timeline(&w, Dir::AtoB), 12),
        tail(&timeline(&w, Dir::BtoA), 8)
    );
}

/// ECN agreed. B's cwnd is one SMSS after an RTO, its retransmission is
/// CE-marked, so A echoes ECE on every segment until B sends CWR, which
/// only goes on new data. B has no more data and closes, while A keeps
/// sending to B every 500 ms. B's FIN must still go (RFC 3168 6.1.2: "The
/// sending TCP will then be able to send a new packet only when the
/// retransmit timer expires"; the peer's FIN must not wait forever).
#[test]
fn ece_echo_stream_does_not_hold_fin_forever() {
    let mut w = World::new(16384, 16384, 10);
    w.now = 1000;
    w.open();
    w.a.rows[0].set_ecn(true);
    w.b.rows[0].set_ecn(true);
    let stop = w.run(1100, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(
        w.b.rows[0].incarnation.agreed.ecn,
        fictionet_layer_tcp::Ecn::On
    );
    // B's one segment is lost once: the RTO brings cwnd to one SMSS; its
    // retransmission arrives CE-marked.
    crate::common::row_send(&mut w.b, 0, &[2; 100]).unwrap();
    let mut first = true;
    let stop = w.run(1050, &mut |s: &Seen, _| {
        if s.dir == Dir::BtoA && s.len > 0 && first {
            first = false;
            return true;
        }
        false
    });
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    w.ce = 100;
    let stop = w.run(2_100, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    w.ce = 0;
    assert_eq!(w.a.rows[0].recv_buffer.len, 100);
    assert!(
        w.a.rows[0].incarnation.ecn.ece_owed,
        "A echoes ECE until CWR"
    );
    // Send one fresh segment at cwnd == 1 SMSS so a new-window ECE arms timer_hold,
    // then close immediately: FIN must still leave without waiting forever.
    crate::common::row_send(&mut w.b, 0, &[4; 10]).unwrap();
    w.ce = 100;
    let stop = w.run(2_200, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    w.ce = 0;
    assert!(
        w.b.rows[0].incarnation.ecn.timer_hold,
        "B holds new packets until its timer expires"
    );
    w.b.rows[0].close().unwrap();
    let t_close = w.now;
    for _ in 0..240 {
        crate::common::row_send(&mut w.a, 0, &[3; 10]).unwrap();
        let q = w.b.rows[0].recv_buffer.len;
        w.b.rows[0].consume(q);
        let stop = w.run(w.now + 500, &mut never);
        assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    }
    let fin = w
        .sent(Dir::BtoA)
        .find(|s| s.t >= t_close && s.fin())
        .map(|s| s.t);
    assert!(
        fin.is_some(),
        "B closed at {t_close}; no FIN by {} while A sent every 500 ms; B {:?}\nrowB {}\nA:\n{}\nB:\n{}",
        w.now,
        w.b.rows[0].incarnation.state,
        dump(&w.b.rows[0]),
        tail(&timeline(&w, Dir::AtoB), 6),
        tail(&timeline(&w, Dir::BtoA), 6)
    );
}

/// As above, with the window update arriving at the very millisecond the
/// retransmission timer expires: the expiry goes back to SND.UNA and sets
/// the persist deadline to now (the window is still zero), then the update
/// opens the window. The retransmission is then refused at send time (R2
/// counted from the first probe), and the host's wake stays at now: every
/// poll does nothing until the next expiry a full RTO (60 s) later.
#[test]
fn window_update_at_rto_expiry_does_not_busy_poll() {
    let mut w = connected(2048, 16384);
    crate::common::row_send(&mut w.a, 0, &[1; 16384]).unwrap();
    let stop = w.run(w.now + 600_000, &mut never);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    let rto_at = w.a.rows[0].incarnation.timers.retransmit;
    let stop = w.run(rto_at - w.delay, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let q = w.b.rows[0].recv_buffer.len;
    w.b.rows[0].consume(q);
    let stop = w.run(rto_at + 1_000, &mut never);
    assert!(
        !matches!(stop, Stop::Busy(..)),
        "{stop:?} (expiry at {rto_at})\nrowA {}",
        dump(&w.a.rows[0])
    );
}

/// With R2 off (MUST-21 lets the application set it to infinity), the same
/// window opening is not an abort, but nothing goes until the
/// retransmission timer, backed off to 60 s by the probes, expires.
#[test]
fn zero_window_reopened_data_waits_for_backed_off_rto() {
    let mut w = connected(2048, 16384);
    w.a.rows[0].set_r2(FAR);
    crate::common::row_send(&mut w.a, 0, &[1; 16384]).unwrap();
    let stop = w.run(w.now + 600_000, &mut never);
    assert!(matches!(stop, Stop::End), "{stop:?}");
    // Read just after the next probe is answered.
    let probe_at = w.a.rows[0].incarnation.timers.retransmit;
    let stop = w.run(probe_at + 2 * w.delay + 1, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let q = w.b.rows[0].recv_buffer.len;
    w.b.rows[0].consume(q);
    let t_read = w.now;
    let stop = w.run(w.now + 120_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    let first = w
        .sent(Dir::AtoB)
        .find(|s| s.t > t_read && s.len > 1)
        .map(|s| s.t - t_read);
    assert!(
        first.is_some_and(|d| d <= 1_000),
        "window opened at {t_read}; first segment with text after {first:?} ms\n{}",
        tail(&timeline(&w, Dir::AtoB), 6)
    );
}

#[test]
fn empty_ack_keeps_the_timeout_retransmission_cursor() {
    use fictionet_proto_tcp::segment::{Outgoing, Summary, encode};

    let mut w = connected(4096, 4096);
    crate::common::row_send(&mut w.a, 0, &[7; 200]).unwrap();
    let mut sent = [0; 4096];
    let (length, _) = crate::common::pull(&mut w.a, &mut sent, w.now).expect("send data");
    let original = Seen::of(w.now, Dir::AtoB, &sent[..length]);
    assert_eq!(original.len, 200);

    let due = w.a.rows[0].incarnation.timers.retransmit;
    w.a.fire_timers(due);
    let una = w.a.rows[0].incarnation.send.una;
    let max = w.a.rows[0].incarnation.send.max;
    assert_eq!(w.a.rows[0].incarnation.send.next, una);
    assert!(una < max);

    let peer_seq = w.a.rows[0].incarnation.recv.next as u32;
    let peer = |place: u32, window, payload: &[u8]| {
        let outgoing = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: peer_seq.wrapping_add(place),
            acknowledgment: una as u32,
            flags: 0x10,
            window,
            urgent: 0,
            options: Summary::absent(),
        };
        let header = encode(&BA, &outgoing, payload).unwrap();
        let mut bytes = header.bytes[..usize::from(header.len)].to_vec();
        bytes.extend_from_slice(payload);
        bytes
    };
    let _ = w.a.take(&BA, &peer(1, 0, &[1]), Syns::Taken, due);
    assert_eq!(w.a.rows[0].incarnation.send.window, 0);
    let (length, _) =
        crate::common::pull(&mut w.a, &mut sent, due).expect("the first octet goes again");
    let first = Seen::of(due, Dir::AtoB, &sent[..length]);
    assert_eq!(first.len, 1);
    assert_eq!(first.seq, original.seq);

    // The rest waits for the window. An ACK that goes meanwhile, at SND.UNA into
    // the closed window, keeps its place.
    let _ = w.a.take(&BA, &peer(3, 0, &[1]), Syns::Taken, due);
    let (length, _) =
        crate::common::pull(&mut w.a, &mut sent, due).expect("out-of-order data owes an ACK");
    let ack = Seen::of(due, Dir::AtoB, &sent[..length]);
    assert_eq!(ack.len, 0);
    assert_eq!(ack.seq, original.seq);

    let _ = w.a.take(&BA, &peer(3, 4096, &[]), Syns::Taken, due);
    assert_eq!(w.a.rows[0].incarnation.send.una, una);
    assert!(w.a.rows[0].incarnation.send.window > 0);
    let (length, _) =
        crate::common::pull(&mut w.a, &mut sent, due).expect("the open window permits the rest");
    let resent = Seen::of(due, Dir::AtoB, &sent[..length]);
    assert_eq!(resent.seq, original.seq.wrapping_add(1));
    assert_eq!(resent.len, original.len - 1);
}

/// The 64-bit millisecond clock near its end: a lost segment sent less
/// than one RTO before u64::MAX. Its retransmission deadline saturates.
#[test]
fn clock_near_u64_max_lost_segment() {
    let mut w = World::new(4096, 4096, 10);
    w.now = FAR - 200_000;
    w.open();
    let stop = w.run(FAR - 199_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
    let stop = w.run(FAR - 500, &mut never);
    assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    w.now = FAR - 500;
    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let mut first = true;
    let stop = w.run(FAR - 2, &mut |s: &Seen, _| {
        let d = s.dir == Dir::AtoB && s.len > 0 && first;
        if d {
            first = false;
        }
        d
    });
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    // The retransmission deadline saturated to FAR (never); the host
    // reports FAR - 1 because it has unacknowledged data.
    assert_eq!(w.a.rows[0].incarnation.timers.retransmit, FAR);
    assert_eq!(w.a.earliest(), FAR - 1);
    let stop = w.run(FAR - 1, &mut never);
    let stop2 = w.run(FAR - 1, &mut never);
    eprintln!(
        "at FAR-1: {stop:?} then {stop2:?}; A una<max {}",
        w.a.rows[0].incarnation.send.una < w.a.rows[0].incarnation.send.max
    );
}

/// ECN agreed, A's cwnd at one SMSS. A's segment that carries CWR is lost,
/// so B keeps echoing ECE on everything it sends (RFC 3168 6.1.3), and B
/// sends a little data every 300 ms. Every ECE segment pushes A's
/// retransmission timer one RTO further out (`handle_ece`), so the timer
/// never expires and the lost segment is never sent again while B talks.
#[test]
fn ece_echo_stream_does_not_starve_retransmission() {
    let mut w = World::new(16384, 16384, 10);
    w.now = 1000;
    w.open();
    w.a.rows[0].set_ecn(true);
    w.b.rows[0].set_ecn(true);
    let stop = w.run(1100, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    // A's first segment is lost: the RTO brings cwnd to one SMSS. Its
    // retransmission arrives CE-marked, so B echoes ECE.
    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let mut first = true;
    let stop = w.run(1050, &mut |s: &Seen, _| {
        let d = s.dir == Dir::AtoB && s.len > 0 && first;
        if d {
            first = false;
        }
        d
    });
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    w.ce = 100;
    w.ce_only = Some(Dir::AtoB);
    let stop = w.run(2_100, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    w.ce = 0;
    assert!(
        w.b.rows[0].incarnation.ecn.ece_owed,
        "B echoes ECE until CWR"
    );
    // Let A's hold run out, then A's next segment (with CWR) is lost.
    let stop = w.run(10_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    crate::common::row_send(&mut w.a, 0, &[2; 100]).unwrap();
    let t_lost = w.now;
    let mut lost = false;
    for _ in 0..400 {
        crate::common::row_send(&mut w.b, 0, &[3; 10]).unwrap();
        let q = w.a.rows[0].recv_buffer.len;
        w.a.rows[0].consume(q);
        let stop = w.run(w.now + 300, &mut |s: &Seen, _| {
            let d = s.dir == Dir::AtoB && s.len > 0 && !lost;
            if d {
                lost = true;
            }
            d
        });
        assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    }
    let sent: Vec<u64> = w
        .sent(Dir::AtoB)
        .filter(|s| s.t >= t_lost && s.len > 0)
        .map(|s| s.t)
        .collect();
    assert!(
        sent.len() >= 2,
        "A's segment lost at {t_lost}; A's data segments since: {sent:?} by {}; A {:?} report {:?}\nrowA {}\nA:\n{}\nB:\n{}",
        w.now,
        w.a.rows[0].incarnation.state,
        w.a.rows[0].reports.close,
        dump(&w.a.rows[0]),
        tail(&timeline(&w, Dir::AtoB), 4),
        tail(&timeline(&w, Dir::BtoA), 4)
    );
}

/// An expiry while waiting for the link covers the last transmitted data
/// window, so an old echo cannot start a second reduction before new data.
#[test]
fn deferred_first_send_timeout_covers_the_previous_data_window() {
    use fictionet_core::layer::Layer;
    use fictionet_layer_tcp::{Ecn, FirstHandoff};
    use fictionet_proto_tcp::segment::{Outgoing, Summary, encode};

    let mut w = World::new(16384, 16384, 10);
    w.now = 1000;
    w.open();
    w.a.rows[0].set_ecn(true);
    w.b.rows[0].set_ecn(true);
    w.run(1100, &mut never);
    assert_eq!(w.a.rows[0].incarnation.agreed.ecn, Ecn::On);

    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    w.run(1300, &mut never);
    let sent_end = w.a.rows[0].incarnation.send.max;
    assert_eq!(w.a.rows[0].incarnation.send.una, sent_end);
    assert!(w.a.rows[0].incarnation.ecn.reduced_until < sent_end);

    crate::common::row_send(&mut w.a, 0, &[2; 10]).unwrap();
    let offer = w.now + 1;
    w.a.prepare(offer).expect("first data offer");
    w.a.deferred(offer);
    let row = &w.a.rows[0].incarnation;
    assert_eq!(row.retrans.first_handoff, FirstHandoff::Deferred);
    let expiry = row.timers.retransmit;
    assert_ne!(expiry, FAR);
    w.a.fire_timers(expiry);
    let row = &w.a.rows[0].incarnation;
    assert_eq!(row.send.max, sent_end);
    let before_echo = (row.congestion.cwnd, row.ecn.cwr_owed, row.ecn.timer_hold);
    let echo = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: row.recv.next as u32,
        acknowledgment: sent_end as u32,
        flags: 0x50,
        window: 4096,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = encode(&BA, &echo, &[]).unwrap();
    w.a.take(
        &BA,
        &header.bytes[..usize::from(header.len)],
        Syns::Taken,
        expiry + 1,
    );
    let row = &w.a.rows[0].incarnation;
    assert_eq!(
        (row.congestion.cwnd, row.ecn.cwr_owed, row.ecn.timer_hold),
        before_echo
    );
    assert_eq!(row.ecn.reduced_until, sent_end);
}

/// An app-limited ACK leaves CUBIC at the loss window. A later ECE can
/// hold the armed timer while the next first send still waits on the link.
#[cfg(feature = "cubic")]
#[test]
fn same_ack_ece_keeps_the_deferred_first_data_retry() {
    use fictionet_core::layer::Layer;
    use fictionet_layer_tcp::{Algorithm, Ecn, FirstHandoff};
    use fictionet_proto_tcp::segment::{Outgoing, Summary, encode};

    let mut w = World::new(16384, 16384, 10);
    w.now = 1000;
    w.open();
    w.a.rows[0].set_ecn(true);
    w.b.rows[0].set_ecn(true);
    w.a.rows[0].set_congestion_control(Algorithm::Cubic);
    w.run(1100, &mut never);
    assert_eq!(w.a.rows[0].incarnation.agreed.ecn, Ecn::On);

    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let sent = w.now;
    let mut lost = false;
    w.run(sent + 50, &mut |segment, _| {
        if segment.dir == Dir::AtoB && segment.len > 0 && !lost {
            lost = true;
            true
        } else {
            false
        }
    });
    assert!(lost);
    let rto = w.a.rows[0].incarnation.timers.retransmit;
    assert_ne!(rto, FAR);
    w.run(rto + 150, &mut never);
    let row = &w.a.rows[0];
    assert_eq!(row.incarnation.send.una, row.incarnation.send.max);
    assert_eq!(
        row.incarnation.congestion.cwnd,
        row.incarnation.congestion.mss
    );
    assert_eq!(row.incarnation.ecn.reduced_until, row.incarnation.send.max);

    crate::common::row_send(&mut w.a, 0, &[2; 10]).unwrap();
    w.run(w.now + 150, &mut never);
    let row = &w.a.rows[0];
    assert_eq!(row.incarnation.send.una, row.incarnation.send.max);
    assert_eq!(
        row.incarnation.congestion.cwnd,
        row.incarnation.congestion.mss
    );
    assert!(row.incarnation.send.max > row.incarnation.ecn.reduced_until);
    assert!(!row.incarnation.ecn.timer_hold);

    w.a.rows[0].set_r2(500);
    let handoff = w.now + 1;
    crate::common::row_send(&mut w.a, 0, &[3; 10]).unwrap();
    w.a.prepare(handoff).expect("first data offer");
    w.a.deferred(handoff);
    let row = &w.a.rows[0];
    let position = row.incarnation.send.una;
    assert_eq!(row.incarnation.send.max, position);
    assert_eq!(row.incarnation.retrans.retry_since, handoff);
    assert_eq!(
        row.incarnation.retrans.first_handoff,
        FirstHandoff::Deferred
    );
    let armed = row.incarnation.timers.retransmit;
    assert_ne!(armed, FAR);
    let echo = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: row.incarnation.recv.next as u32,
        acknowledgment: position as u32,
        flags: 0x50,
        window: 4096,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = encode(&BA, &echo, &[]).unwrap();
    w.a.take(
        &BA,
        &header.bytes[..usize::from(header.len)],
        Syns::Taken,
        handoff + 1,
    );
    let row = &w.a.rows[0];
    assert!(row.incarnation.ecn.timer_hold);
    assert_eq!(row.incarnation.send.max, position);
    assert_eq!(row.incarnation.retrans.retry_since, handoff);
    let release = row.incarnation.timers.retransmit;
    let rto_before = row.incarnation.rtt.rto();
    assert!(release > armed && release != FAR);

    w.a.fire_timers(release);
    let row = &w.a.rows[0];
    assert!(!row.incarnation.ecn.timer_hold);
    assert_eq!(row.incarnation.retrans.retry_since, handoff);
    assert_eq!(row.incarnation.retrans.retransmissions, 1);
    assert_eq!(row.incarnation.rtt.rto(), 2 * rto_before);
    assert_eq!(row.incarnation.send.max, position);

    for count in 2..=3 {
        let retry = w.a.rows[0].incarnation.timers.retransmit;
        assert_ne!(retry, FAR);
        w.a.fire_timers(retry);
        let row = &w.a.rows[0];
        assert_eq!(row.incarnation.retrans.retry_since, handoff);
        assert_eq!(row.incarnation.retrans.retransmissions, count);
        assert_eq!(row.incarnation.send.max, position);
        assert_ne!(row.incarnation.state, State::Closed);
    }
    assert!(w.a.rows[0].incarnation.retrans.r1_advised);
    let retry = w.a.rows[0].incarnation.timers.retransmit;
    assert_ne!(retry, FAR);
    w.a.fire_timers(retry);
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        w.a.rows[0].incarnation.retrans.first_handoff,
        FirstHandoff::None
    );
    assert_eq!(
        w.a.rows[0].reports.close,
        fictionet_layer_tcp::CloseReport::Aborted
    );
}

/// The held deferred first send whose deadline moved past the hold: a
/// zero-window ACK after the 1-SMSS ECE hold restarts the stall
/// (`zwp_acked`, `retry_since := now`) without moving the held timer, so
/// the hold releases at its timer while the restored deadline
/// `retry_since + RTO` is still ahead. The tick clears `timer_hold` and runs
/// no `retransmit_timeout` (the ECE reaction stays unanswered by any timer
/// expiry).
#[cfg(feature = "cubic")]
#[test]
fn zero_window_ack_moves_the_held_deferred_deadline_past_the_hold() {
    use fictionet_core::layer::Layer;
    use fictionet_layer_tcp::{Algorithm, Ecn, FirstHandoff};
    use fictionet_proto_tcp::segment::{Outgoing, Summary, encode};

    let mut w = World::new(16384, 16384, 10);
    w.now = 1000;
    w.open();
    w.a.rows[0].set_ecn(true);
    w.b.rows[0].set_ecn(true);
    w.a.rows[0].set_congestion_control(Algorithm::Cubic);
    w.run(1100, &mut never);
    assert_eq!(w.a.rows[0].incarnation.agreed.ecn, Ecn::On);

    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let sent = w.now;
    let mut lost = false;
    w.run(sent + 50, &mut |segment, _| {
        if segment.dir == Dir::AtoB && segment.len > 0 && !lost {
            lost = true;
            true
        } else {
            false
        }
    });
    assert!(lost);
    let rto = w.a.rows[0].incarnation.timers.retransmit;
    assert_ne!(rto, FAR);
    w.run(rto + 150, &mut never);
    crate::common::row_send(&mut w.a, 0, &[2; 10]).unwrap();
    w.run(w.now + 150, &mut never);
    let row = &w.a.rows[0];
    assert_eq!(row.incarnation.send.una, row.incarnation.send.max);
    assert_eq!(
        row.incarnation.congestion.cwnd,
        row.incarnation.congestion.mss
    );
    assert!(row.incarnation.send.max > row.incarnation.ecn.reduced_until);

    let handoff = w.now + 1;
    crate::common::row_send(&mut w.a, 0, &[3; 10]).unwrap();
    w.a.prepare(handoff).expect("first data offer");
    w.a.deferred(handoff);
    let row = &w.a.rows[0];
    let position = row.incarnation.send.una;
    assert_eq!(
        row.incarnation.retrans.first_handoff,
        FirstHandoff::Deferred
    );
    let ack = |row: &Conn<Vec<u8>, Vec<Run>>, flags: u8, window: u16| {
        let segment = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: row.incarnation.recv.next as u32,
            acknowledgment: position as u32,
            flags,
            window,
            urgent: 0,
            options: Summary::absent(),
        };
        let header = encode(&BA, &segment, &[]).unwrap();
        header.bytes[..usize::from(header.len)].to_vec()
    };
    // ACK + ECE at cwnd = 1 SMSS in a new window: the hold.
    let echo = ack(&w.a.rows[0], 0x50, 4096);
    w.a.take(&BA, &echo, Syns::Taken, handoff + 1);
    let row = &w.a.rows[0];
    assert!(row.incarnation.ecn.timer_hold);
    let release = row.incarnation.timers.retransmit;
    assert!(release != FAR);
    // A zero-window ACK: zwp_acked restarts the stall at handoff + 2.
    let shut = ack(&w.a.rows[0], 0x10, 0);
    w.a.take(&BA, &shut, Syns::Taken, handoff + 2);
    let row = &w.a.rows[0];
    assert!(row.incarnation.ecn.timer_hold);
    assert_eq!(row.incarnation.retrans.retry_since, handoff + 2);
    assert_eq!(row.incarnation.timers.retransmit, release);
    assert_eq!(
        row.incarnation.retrans.first_handoff,
        FirstHandoff::Deferred
    );
    let rto_now = row.incarnation.rtt.rto() as u64;
    assert!(
        handoff + 2 + rto_now > release,
        "restored deadline still ahead"
    );

    // The hold's timer: TickHeldDeferred and not DeferredDeadlineDue.
    w.a.fire_timers(release);
    let row = &w.a.rows[0];
    assert!(!row.incarnation.ecn.timer_hold, "hold released");
    assert_eq!(row.incarnation.retrans.retransmissions, 0, "no timeout ran");
    assert_eq!(row.incarnation.rtt.rto() as u64, rto_now, "no backoff");
    assert_eq!(row.incarnation.timers.retransmit, handoff + 2 + rto_now);
    assert_eq!(
        row.incarnation.retrans.first_handoff,
        FirstHandoff::Deferred
    );
    assert_eq!(row.incarnation.send.max, position);
}

/// A deferred first send whose zero window opens at `now = FAR`, which runs
/// at the clock's last value (`FAR - 1`, `seq::clock_at`): the arrival first
/// ticks the row (every armed timer is due at `FAR - 1`), and the rearm
/// saturates to FAR, so when `zwp_acked` restarts the stall at `FAR - 1` no
/// retransmission timer is left armed. No stall clock reads FAR.
#[test]
fn window_opening_at_the_last_clock_leaves_no_timer_on_a_far_stall() {
    use fictionet_core::layer::Layer;
    use fictionet_layer_tcp::FirstHandoff;
    use fictionet_proto_tcp::segment::{Outgoing, Summary, encode};

    let mut w = World::new(16384, 16384, 10);
    w.now = 1000;
    w.open();
    w.run(1100, &mut never);

    let handoff = w.now + 1;
    crate::common::row_send(&mut w.a, 0, &[3; 10]).unwrap();
    w.a.prepare(handoff).expect("first data offer");
    w.a.deferred(handoff);
    let row = &w.a.rows[0];
    let position = row.incarnation.send.una;
    assert_eq!(row.incarnation.send.max, position);
    assert_eq!(
        row.incarnation.retrans.first_handoff,
        FirstHandoff::Deferred
    );
    assert_ne!(row.incarnation.timers.retransmit, FAR);
    let ack = |row: &Conn<Vec<u8>, Vec<Run>>, window: u16| {
        let segment = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: row.incarnation.recv.next as u32,
            acknowledgment: position as u32,
            flags: 0x10,
            window,
            urgent: 0,
            options: Summary::absent(),
        };
        let header = encode(&BA, &segment, &[]).unwrap();
        header.bytes[..usize::from(header.len)].to_vec()
    };
    let shut = ack(&w.a.rows[0], 0);
    w.a.take(&BA, &shut, Syns::Taken, handoff + 1);
    assert_eq!(w.a.rows[0].incarnation.send.window, 0);
    assert_ne!(w.a.rows[0].incarnation.timers.retransmit, FAR);
    let open = ack(&w.a.rows[0], 4096);
    w.a.take(&BA, &open, Syns::Taken, FAR);
    let row = &w.a.rows[0];
    assert_ne!(row.incarnation.send.window, 0);
    assert_eq!(row.now, FAR - 1, "the call at FAR ran at FAR - 1");
    assert_eq!(
        row.incarnation.retrans.retry_since,
        FAR - 1,
        "stall restarted at FAR - 1"
    );
    assert_eq!(
        row.incarnation.timers.retransmit, FAR,
        "the due timer fired before the ACK and its rearm saturated"
    );
}

/// The ECE hold's deadline saturates at the clock's far edge. An ACK
/// carrying ECE at cwnd = 1 SMSS in a new window arrives when
/// `now + RTO > u64::MAX`; `handle_ece` sets `timer_hold` and arms the
/// retransmit timer to `now.saturating_add(rto)`, which is `FAR`. The held
/// timer is then disarmed (`FAR`), and the RFC 3168 deadline `now + RTO`
/// is past every representable clock, so no tick releases the hold.
#[cfg(feature = "cubic")]
#[test]
fn ece_hold_deadline_saturates_at_far() {
    use fictionet_core::layer::Layer;
    use fictionet_layer_tcp::{Algorithm, Ecn};
    use fictionet_proto_tcp::segment::{Outgoing, Summary, encode};

    let mut w = World::new(16384, 16384, 10);
    // The whole run sits just below the far edge of the host clock.
    let start = FAR - 1572;
    w.now = start;
    w.open();
    w.a.rows[0].set_ecn(true);
    w.b.rows[0].set_ecn(true);
    w.a.rows[0].set_congestion_control(Algorithm::Cubic);
    w.run(start + 100, &mut never);
    assert_eq!(w.a.rows[0].incarnation.agreed.ecn, Ecn::On);

    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let sent = w.now;
    let mut lost = false;
    w.run(sent + 50, &mut |segment, _| {
        if segment.dir == Dir::AtoB && segment.len > 0 && !lost {
            lost = true;
            true
        } else {
            false
        }
    });
    assert!(lost);
    let rto = w.a.rows[0].incarnation.timers.retransmit;
    assert_ne!(rto, FAR);
    w.run(rto + 150, &mut never);
    crate::common::row_send(&mut w.a, 0, &[2; 10]).unwrap();
    w.run(w.now + 150, &mut never);
    let row = &w.a.rows[0];
    assert_eq!(row.incarnation.send.una, row.incarnation.send.max);
    assert_eq!(
        row.incarnation.congestion.cwnd,
        row.incarnation.congestion.mss
    );
    assert!(row.incarnation.send.max > row.incarnation.ecn.reduced_until);

    let handoff = w.now + 1;
    crate::common::row_send(&mut w.a, 0, &[3; 10]).unwrap();
    w.a.prepare(handoff).expect("first data offer");
    w.a.deferred(handoff);
    let position = w.a.rows[0].incarnation.send.una;
    let row = &w.a.rows[0];
    let echo = {
        let segment = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: row.incarnation.recv.next as u32,
            acknowledgment: position as u32,
            flags: 0x50,
            window: 4096,
            urgent: 0,
            options: Summary::absent(),
        };
        let header = encode(&BA, &segment, &[]).unwrap();
        header.bytes[..usize::from(header.len)].to_vec()
    };
    // The ECE arrives 1 ms after the handoff, 500 ms before the far edge.
    let edge = handoff + 1;
    assert_eq!(edge, FAR - 500);
    let rto_ms = w.a.rows[0].incarnation.rtt.rto() as u64;
    assert!(rto_ms >= 1000);
    assert!(u128::from(edge) + u128::from(rto_ms) > u128::from(u64::MAX));
    assert!(
        w.a.rows[0].incarnation.timers.retransmit > edge,
        "no timer is due"
    );
    w.a.take(&BA, &echo, Syns::Taken, edge);
    let row = &w.a.rows[0];
    assert_eq!(row.incarnation.retrans.retransmissions, 0, "no timeout ran");
    assert!(row.incarnation.ecn.timer_hold, "the ECE hold is set");
    assert_eq!(
        row.incarnation.timers.retransmit, FAR,
        "the held deadline saturates to FAR"
    );
    // No tick up to the last clock value releases the hold.
    w.a.fire_timers(FAR - 1);
    let row = &w.a.rows[0];
    assert!(row.incarnation.ecn.timer_hold, "the hold is never released");
    assert_eq!(row.incarnation.timers.retransmit, FAR);
}

/// A held deadline that saturated to FAR is never moved earlier. A
/// loss and its RTO leave cwnd at one SMSS; slow round trips raise the RTO
/// (RFC 6298 section 2). Close to the far edge of the clock a new segment
/// goes out and an ECN-Echo arrives on a duplicate ACK: handle_ece (RFC 3168
/// section 6.1.2) holds the next send until the retransmission timer
/// expires, and `now + RTO` saturates to FAR. The ACK of the segment then
/// brings a short RTT sample (RFC 7323 timestamps) that lowers the RTO. The
/// held deadline stays where the ECN-Echo put it, at least the RTO in force
/// then past the ECN-Echo.
#[test]
fn ece_hold_saturated_deadline_is_not_lowered() {
    use fictionet_layer_tcp::{Algorithm, Ecn};
    use fictionet_proto_tcp::segment::{Outgoing, Summary, Timestamps, encode};

    let mut w = World::new(16384, 16384, 10);
    let start = FAR - 60_000;
    w.now = start;
    w.open();
    w.a.rows[0].set_ecn(true);
    w.b.rows[0].set_ecn(true);
    w.a.rows[0].set_timestamps(true);
    w.b.rows[0].set_timestamps(true);
    w.a.rows[0].set_congestion_control(Algorithm::Cubic);
    w.b.rows[0].settings.ack_delay_ms = 1;
    w.run(start + 100, &mut never);
    assert_eq!(w.a.rows[0].incarnation.agreed.ecn, Ecn::On);
    assert_eq!(w.a.rows[0].incarnation.agreed.stamps, Stamps::On);

    // Three slow round trips raise the RTO.
    w.delay = 400;
    for _ in 0..3 {
        crate::common::row_send(&mut w.a, 0, &[2; 10]).unwrap();
        w.run(w.now + 3000, &mut never);
    }
    // A loss and its RTO on a short path: cwnd falls to one SMSS.
    w.delay = 5;
    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let mut lost = false;
    w.run(w.now + 8000, &mut |segment, _| {
        if segment.dir == Dir::AtoB && segment.len > 0 && !lost {
            lost = true;
            true
        } else {
            false
        }
    });
    assert!(lost);
    let row = &w.a.rows[0];
    assert_eq!(row.incarnation.send.una, row.incarnation.send.max);
    assert!(row.incarnation.congestion.cwnd <= row.incarnation.congestion.mss);
    let held_rto = row.rto_ms();
    assert!(held_rto >= 1200, "the RTO grew: {held_rto}");

    // Near the far edge, one segment goes out.
    let echo_at = FAR - held_rto + 30;
    w.now = echo_at - 1;
    crate::common::row_send(&mut w.a, 0, &[3; 100]).unwrap();
    w.run(echo_at, &mut never);
    let row = &w.a.rows[0];
    assert!(
        row.incarnation.send.una < row.incarnation.send.max,
        "the segment went"
    );
    assert!(row.incarnation.send.max > row.incarnation.ecn.reduced_until);
    assert_eq!(row.rto_ms(), held_rto);

    // An ECN-Echo on a duplicate ACK: the hold's deadline saturates.
    let echo = {
        let mut options = Summary::absent();
        options.timestamps = Some(Timestamps {
            value: row.incarnation.ts_recent,
            echo: 0,
        });
        let segment = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: row.incarnation.recv.next as u32,
            acknowledgment: row.incarnation.send.una as u32,
            flags: 0x50,
            window: 4096,
            urgent: 0,
            options,
        };
        let header = encode(&BA, &segment, &[]).unwrap();
        header.bytes[..usize::from(header.len)].to_vec()
    };
    w.a.take(&BA, &echo, Syns::Taken, echo_at);
    let row = &w.a.rows[0];
    assert!(row.incarnation.ecn.timer_hold, "the ECE hold is set");
    assert_eq!(row.rto_ms(), held_rto, "no sample on a duplicate ACK");
    assert_eq!(
        row.incarnation.timers.retransmit, FAR,
        "the held deadline saturates"
    );

    // The peer acknowledges the segment; the short sample lowers the RTO.
    w.run(echo_at + 100, &mut never);
    let row = &w.a.rows[0];
    assert_eq!(
        row.incarnation.send.una, row.incarnation.send.max,
        "the ACK came"
    );
    let lowered = row.rto_ms();
    assert!(
        u128::from(echo_at + 100) + u128::from(lowered) < u128::from(u64::MAX),
        "the RTO fell: {lowered}"
    );
    assert!(row.incarnation.ecn.timer_hold, "the hold is still on");
    assert_eq!(
        row.incarnation.timers.retransmit, FAR,
        "the held deadline is not moved earlier"
    );
}

/// An ACK owed for an unacceptable segment (RFC 9293 section
/// 3.10.7.4, `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>` with RCV.NXT = n) stays
/// owed while the host takes in-order data and the application reads it,
/// with no output pulled. RCV.NXT cannot cross n + 2^31 that way: with no
/// segment sent the offered window edge `recv.edge` does not move
/// (section 3.8.6.2.2), and data past it is trimmed, so RCV.NXT stops at
/// the edge, less than 2^31 past n.
#[test]
fn owed_ack_rcv_nxt_stops_at_the_offered_edge() {
    use fictionet_proto_tcp::segment::{Outgoing, Summary, encode};

    let mut w = World::new(16384, 16384, 10);
    w.now = 1000;
    w.open();
    w.run(1100, &mut never);
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
    let now = w.now;
    let segment = |row: &Conn<Vec<u8>, Vec<Run>>, seq: u32, payload: &[u8]| {
        let outgoing = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: seq,
            acknowledgment: row.incarnation.send.next as u32,
            flags: 0x10,
            window: 16384,
            urgent: 0,
            options: Summary::absent(),
        };
        let header = encode(&BA, &outgoing, payload).unwrap();
        let mut bytes = header.bytes[..usize::from(header.len)].to_vec();
        bytes.extend_from_slice(payload);
        bytes
    };
    // An unacceptable segment (far outside the window): the ACK of n is owed.
    let n = w.a.rows[0].incarnation.recv.next;
    let edge = w.a.rows[0].incarnation.recv.edge;
    assert!(!w.a.rows[0].incarnation.ack_owed);
    let outside = segment(&w.a.rows[0], (n as u32).wrapping_add(1 << 30), &[7]);
    w.a.take(&BA, &outside, Syns::Taken, now);
    assert!(w.a.rows[0].incarnation.ack_owed, "the ACK of n is owed");
    assert_eq!(w.a.rows[0].incarnation.recv.next, n);
    // In-order data, read by the application, with no output pulled.
    let chunk = vec![9u8; 1000];
    for _ in 0..1000 {
        let at = w.a.rows[0].incarnation.recv.next;
        let data = segment(&w.a.rows[0], at as u32, &chunk);
        w.a.take(&BA, &data, Syns::Taken, now);
        let queued = w.a.rows[0].recv_buffer.len;
        row_receive(&mut w.a, 0, queued).unwrap();
    }
    let row = &w.a.rows[0];
    assert!(row.incarnation.ack_owed, "the ACK is still owed");
    assert_eq!(row.incarnation.recv.edge, edge, "no window was offered");
    assert_eq!(row.incarnation.recv.next, edge, "RCV.NXT stops at the edge");
    assert!(edge - n < 1 << 31);
    assert_eq!(row.incarnation.state, State::Established);
}

/// Simultaneous open with the first SYNs lost on both sides, then data
/// and a simultaneous close: both end, no busy poll.
#[test]
fn simultaneous_open_with_loss_completes() {
    for drops in 0..4u32 {
        let mut w = World::new(4096, 4096, 10);
        w.now = 1000;
        let ea = Ends {
            network: AB,
            local_port: 10000,
            remote_port: 20000,
        };
        let eb = Ends {
            network: BA,
            local_port: 20000,
            remote_port: 10000,
        };
        w.a.connect(0, ea, 1000).unwrap();
        w.b.connect(0, eb, 1000).unwrap();
        let mut n = 0;
        let stop = w.run(60_000, &mut |s: &Seen, _| {
            let d = s.syn() && n < drops;
            if d {
                n += 1;
            }
            d
        });
        assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
        assert_eq!(
            w.a.rows[0].incarnation.state,
            State::Established,
            "drops {drops}\n{}",
            timeline(&w, Dir::AtoB)
        );
        assert_eq!(
            w.b.rows[0].incarnation.state,
            State::Established,
            "drops {drops}"
        );
        crate::common::row_send(&mut w.a, 0, &[1; 3000]).unwrap();
        crate::common::row_send(&mut w.b, 0, &[2; 3000]).unwrap();
        let stop = w.run(w.now + 10_000, &mut never);
        assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
        assert_eq!(w.a.rows[0].recv_buffer.len, 3000);
        assert_eq!(w.b.rows[0].recv_buffer.len, 3000);
        w.a.rows[0].close().unwrap();
        w.b.rows[0].close().unwrap();
        let stop = w.run(w.now + 600_000, &mut never);
        assert!(matches!(stop, Stop::Quiet(_)), "{stop:?}");
    }
}

/// A SYN arrives and the peer then goes silent: SYN-RECEIVED retransmits
/// its SYN,ACK for at least 3 minutes (MUST-23) and gives up; no busy poll.
#[test]
fn syn_received_with_silent_peer_gives_up_after_r2() {
    let mut w = World::new(4096, 4096, 10);
    w.now = 1000;
    w.open();
    let stop = w.run(3_600_000, &mut |s: &Seen, _| s.dir == Dir::BtoA || !s.syn());
    assert!(matches!(stop, Stop::Quiet(_) | Stop::End), "{stop:?}");
    let synacks: Vec<u64> = w.sent(Dir::BtoA).filter(|s| s.syn()).map(|s| s.t).collect();
    eprintln!(
        "SYN,ACKs at {synacks:?}; B {:?} {:?}",
        w.b.rows[0].incarnation.state, w.b.rows[0].reports.close
    );
    assert!(synacks.last().unwrap() - synacks[0] >= 180_000 - 60_000);
    assert_eq!(
        w.b.rows[0].incarnation.state,
        State::Listen,
        "passive SYN-RECEIVED returns to LISTEN on R2 timeout"
    );
}

/// TIME-WAIT entered at `FAR - 2 * MSL`: its deadline is `FAR`, which never
/// comes. A pull at `now = FAR` runs at `FAR - 1` (`seq::clock_at`), so the
/// row stays in TIME-WAIT and sends the ACK it owes.
#[test]
fn time_wait_at_far_sends_its_owed_ack() {
    let mut w = World::new(4096, 4096, 10);
    let t = FAR - 2 * 120_000;
    w.now = t - 10_000;
    w.open();
    let stop = w.run(t - 9_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
    w.now = t - 5_000;
    w.a.rows[0].close().unwrap();
    let stop = w.run(t - 10, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::FinWait2);
    w.now = t - 10;
    w.b.rows[0].close().unwrap();
    let mut out = vec![0u8; 70000];
    let (n, _) = crate::common::pull(&mut w.b, &mut out, t - 10).expect("B sends its FIN");
    let fin = out[..n].to_vec();
    let _ = w.a.take_with_ce(&BA, &fin, Syns::Taken, false, t);
    let r = &w.a.rows[0];
    assert_eq!(r.incarnation.state, State::TimeWait);
    assert!(r.incarnation.tw_at_far);
    assert_eq!(r.incarnation.timers.time_wait, FAR);
    assert_eq!(r.incarnation.timers.wake, FAR);
    assert!(r.owes);
    assert!(
        crate::common::pull(&mut w.a, &mut out, FAR).is_some(),
        "the owed ACK goes"
    );
    assert_eq!(w.a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(w.a.rows[0].now, FAR - 1);
}

/// Witness for the proposed `deferred_tw_live` clause (row-emit night pass):
/// a TIME-WAIT row's owed ACK is chosen at `T`, one millisecond before its
/// 2*MSL deadline, and the layer below answers `Sending::Later`
/// (`deferred_chosen`), so the row is COLD_DEFERRED at `deferred_at = T`.
/// The peer's FIN arrives again at the same `T` (RFC 9293 section 3.10.7.4,
/// TIME-WAIT: acknowledge it and restart the 2 MSL timeout). A pull at `T`
/// then skips the tick of the deferred row and sends the ACK. At every step
/// the deferred TIME-WAIT row has `deferred_at < time_wait`, and the ACK goes
/// with the clock below the row's deadline.
#[test]
fn deferred_time_wait_ack_then_fin_again_at_the_same_clock() {
    use fictionet_layer_tcp::{COLD_DEFERRED, Prepared};
    let mut w = World::new(4096, 4096, 10);
    w.now = 1_000;
    w.open();
    let stop = w.run(2_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::Established);
    w.now = 5_000;
    w.a.rows[0].close().unwrap();
    let stop = w.run(9_000, &mut never);
    assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
    assert_eq!(w.a.rows[0].incarnation.state, State::FinWait2);
    w.now = 9_990;
    w.b.rows[0].close().unwrap();
    let mut out = vec![0u8; 70000];
    let (n, _) = crate::common::pull(&mut w.b, &mut out, 9_990).expect("B sends its FIN");
    let fin = out[..n].to_vec();
    let _ = w.a.take_with_ce(&BA, &fin, Syns::Taken, false, 10_000);
    let r = &w.a.rows[0];
    assert_eq!(r.incarnation.state, State::TimeWait);
    assert!(r.owes);
    let deadline = r.incarnation.timers.time_wait;
    assert_eq!(deadline, 10_000 + 2 * 120_000);
    let t = deadline - 1;
    // The ACK is chosen at T; the layer below answers Later.
    let (len, _) = crate::common::prepare(&mut w.a, t).expect("the ACK of the FIN is owed");
    assert!(len > 0);
    assert!(matches!(w.a.prepared, Prepared::Row(0)));
    w.a.deferred_chosen(t);
    let r = &w.a.rows[0];
    assert_eq!(r.incarnation.state, State::TimeWait);
    assert_ne!(r.incarnation.cold_mask & COLD_DEFERRED, 0);
    assert_eq!(w.a.deferred_at, t);
    assert!(w.a.deferred_at < r.incarnation.timers.time_wait);
    // The peer's FIN again, at the same T.
    let _ = w.a.take_with_ce(&BA, &fin, Syns::Taken, false, t);
    let r = &w.a.rows[0];
    assert_eq!(r.incarnation.state, State::TimeWait);
    assert_eq!(w.a.deferred_at, t);
    assert_eq!(r.incarnation.timers.time_wait, t + 2 * 120_000);
    // Still deferred (same clock), and owing the ACK again.
    assert_ne!(r.incarnation.cold_mask & COLD_DEFERRED, 0);
    assert!(r.owes);
    assert!(w.a.deferred_at < r.incarnation.timers.time_wait);
    // The pull at T sends the ACK, the clock below the row's deadline.
    let sent = crate::common::pull(&mut w.a, &mut out, t);
    let (n, _) = sent.expect("A sends the ACK at T");
    let s = Seen::of(t, Dir::AtoB, &out[..n]);
    assert_eq!(s.flags & 0x10, 0x10);
    let r = &w.a.rows[0];
    assert_eq!(r.incarnation.state, State::TimeWait);
    assert!(t < r.incarnation.timers.time_wait);
}

/// A pure ACK and the retransmission deadline: under the ECN hold (RFC 3168 section
/// 6.1.2) a FAR retransmission deadline is the saturated one and is kept
/// when a later RTT sample lowers the RTO. With SND.UNA < SND.MAX still, a
/// pure ACK then goes and clears `owes`, while
/// `now + max 1000 RTO < FAR`: the deadline is FAR, not within the current
/// RTO of the clock, no resend and no FIN are pending, and the row neither
/// owes nor is deferred.
#[test]
fn ece_hold_saturated_deadline_pure_ack_with_data_outstanding() {
    use fictionet_layer_tcp::{Algorithm, COLD_DEFERRED, Ecn, Fin};
    use fictionet_proto_tcp::segment::{Outgoing, Summary, Timestamps, encode};

    let mut w = World::new(16384, 16384, 10);
    let start = FAR - 60_000;
    w.now = start;
    w.open();
    w.a.rows[0].set_ecn(true);
    w.b.rows[0].set_ecn(true);
    w.a.rows[0].set_timestamps(true);
    w.b.rows[0].set_timestamps(true);
    w.a.rows[0].set_congestion_control(Algorithm::Cubic);
    w.b.rows[0].settings.ack_delay_ms = 1;
    w.run(start + 100, &mut never);
    assert_eq!(w.a.rows[0].incarnation.agreed.ecn, Ecn::On);
    assert_eq!(w.a.rows[0].incarnation.agreed.stamps, Stamps::On);

    // Three slow round trips raise the RTO.
    w.delay = 400;
    for _ in 0..3 {
        crate::common::row_send(&mut w.a, 0, &[2; 10]).unwrap();
        w.run(w.now + 3000, &mut never);
    }
    // A loss and its RTO on a short path: cwnd falls to one SMSS.
    w.delay = 5;
    crate::common::row_send(&mut w.a, 0, &[1; 100]).unwrap();
    let mut lost = false;
    w.run(w.now + 8000, &mut |segment, _| {
        if segment.dir == Dir::AtoB && segment.len > 0 && !lost {
            lost = true;
            true
        } else {
            false
        }
    });
    assert!(lost);
    let row = &w.a.rows[0];
    assert_eq!(row.incarnation.send.una, row.incarnation.send.max);
    assert!(row.incarnation.congestion.cwnd <= row.incarnation.congestion.mss);
    let held_rto = row.rto_ms();
    assert!(held_rto >= 1200, "the RTO grew: {held_rto}");

    // Near the far edge, one segment of 100 octets goes out; the wire loses it.
    let echo_at = FAR - held_rto + 30;
    w.now = echo_at - 1;
    crate::common::row_send(&mut w.a, 0, &[3; 100]).unwrap();
    w.run(echo_at - 1, &mut never);
    let data = w
        .flight
        .iter()
        .position(|f| f.1 == Dir::AtoB && Seen::of(f.0, f.1, &f.2).len == 100)
        .expect("the segment is in flight");
    let (_, _, bytes) = w.flight.remove(data);
    // Its TSval (kind 8, length 10), for the echo of the partial ACK.
    let off = (bytes[12] >> 4) as usize * 4;
    let mut i = 20;
    let mut tsval = None;
    while i < off {
        match bytes[i] {
            0 => break,
            1 => i += 1,
            8 => {
                tsval = Some(u32::from_be_bytes([
                    bytes[i + 2],
                    bytes[i + 3],
                    bytes[i + 4],
                    bytes[i + 5],
                ]));
                break;
            }
            _ => i += bytes[i + 1] as usize,
        }
    }
    let tsval = tsval.expect("the segment carries timestamps");
    let row = &w.a.rows[0];
    let una = row.incarnation.send.una;
    assert_eq!(row.incarnation.send.max, una + 100, "the segment went");
    assert_eq!(row.rto_ms(), held_rto);

    let segment = |row: &Conn<Vec<u8>, Vec<Run>>, ack: u64, echo: u32, payload: &[u8]| {
        let mut options = Summary::absent();
        options.timestamps = Some(Timestamps {
            value: row.incarnation.ts_recent.wrapping_add(1),
            echo,
        });
        let outgoing = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: row.incarnation.recv.next as u32,
            acknowledgment: ack as u32,
            flags: 0x50,
            window: 4096,
            urgent: 0,
            options,
        };
        let header = encode(&BA, &outgoing, payload).unwrap();
        let mut b = header.bytes[..usize::from(header.len)].to_vec();
        b.extend_from_slice(payload);
        b
    };

    // An ECN-Echo on a duplicate ACK: the hold's deadline saturates.
    let echo = segment(&w.a.rows[0], una, 0, &[]);
    w.a.take(&BA, &echo, Syns::Taken, echo_at);
    let row = &w.a.rows[0];
    assert!(row.incarnation.ecn.timer_hold, "the ECE hold is set");
    assert_eq!(row.rto_ms(), held_rto, "no sample on a duplicate ACK");
    assert_eq!(
        row.incarnation.timers.retransmit, FAR,
        "the held deadline saturates"
    );

    // The peer acknowledges half the segment, echoing its TSval, and sends
    // ten octets: the short sample lowers the RTO and an ACK is owed.
    let at = echo_at + 10;
    let partial = {
        let row = &w.a.rows[0];
        let mut o = Summary::absent();
        o.timestamps = Some(Timestamps {
            value: row.incarnation.ts_recent.wrapping_add(1),
            echo: tsval,
        });
        let c = encode(
            &BA,
            &Outgoing {
                source_port: 80,
                destination_port: 10000,
                sequence: row.incarnation.recv.next as u32,
                acknowledgment: (una + 50) as u32,
                flags: 0x18,
                window: 4096,
                urgent: 0,
                options: o,
            },
            &[9; 10],
        )
        .unwrap();
        let mut v = c.bytes[..usize::from(c.len)].to_vec();
        v.extend_from_slice(&[9; 10]);
        v
    };
    w.a.take(&BA, &partial, Syns::Taken, at);
    let row = &w.a.rows[0];
    assert_eq!(row.incarnation.send.una, una + 50, "half was acknowledged");
    assert!(row.incarnation.send.una < row.incarnation.send.max);
    let lowered = row.rto_ms();
    assert!(lowered < held_rto, "the RTO fell: {lowered} < {held_rto}");
    assert!(row.incarnation.ecn.timer_hold, "the hold is still on");
    assert_eq!(
        row.incarnation.timers.retransmit, FAR,
        "the held deadline is kept"
    );

    // The owed ACK goes, a pure ACK: no text, no SYN, no FIN.
    let mut out = vec![0u8; 70000];
    let mut t = at;
    let sent = loop {
        if let Some((n, _)) = crate::common::pull(&mut w.a, &mut out, t) {
            break (t, Seen::of(t, Dir::AtoB, &out[..n]));
        }
        let wake = w.a.earliest();
        assert!(wake > t && wake < at + 1000, "the ACK is due soon: {wake}");
        t = wake;
    };
    let (now, seen) = sent;
    assert_eq!(seen.len, 0, "a pure ACK");
    assert_eq!(seen.flags & 0x13, 0x10, "ACK, no SYN, no FIN");
    let row = &w.a.rows[0];
    assert!(row.incarnation.send.una < row.incarnation.send.max);
    assert_eq!(row.incarnation.timers.retransmit, FAR);
    assert!(
        u128::from(now) + u128::from(row.rto_ms().max(1000)) < u128::from(FAR),
        "FAR is past now + max 1000 RTO: now {now} rto {}",
        row.rto_ms()
    );
    assert!(!row.owes, "the row owes nothing after the ACK");
    assert_eq!(row.incarnation.cold_mask & COLD_DEFERRED, 0, "not deferred");
    assert_eq!(format!("{:?}", row.incarnation.resend), "No");
    assert_eq!(row.incarnation.send.fin, Fin::None);
}

/// A sends `total` octets to B, whose application reads all it has every
/// 5 ms; B acknowledges with a 200 ms delayed-ACK time and, if given,
/// keep-alives at `keep_alive` ms. Answers how long the transfer took.
fn bulk_to_b(total: usize, keep_alive: Option<u64>) -> u64 {
    let mut w = connected(4096, 4096);
    w.b.rows[0].apply_setting(fictionet_interface_streams::tcp::TcpSetting::AckDelayMs(
        200,
    ));
    if let Some(ms) = keep_alive {
        w.b.rows[0].set_keep_alive(ms);
    }
    let t0 = w.now;
    let mut written = 0;
    let mut read = 0;
    while read < total {
        assert!(
            w.now < t0 + 600_000,
            "{read} of {total} octets in 600 s\nA:\n{}\nB:\n{}",
            timeline(&w, Dir::AtoB),
            timeline(&w, Dir::BtoA)
        );
        if written < total {
            let chunk = (total - written).min(4096);
            written += crate::common::row_send(&mut w.a, 0, &vec![1; chunk]).unwrap_or(0);
        }
        let stop = w.run(w.now + 5, &mut never);
        assert!(!matches!(stop, Stop::Busy(..)), "{stop:?}");
        let q = w.b.rows[0].recv_buffer.len;
        w.b.rows[0].consume(q);
        read += q;
    }
    w.now - t0
}

/// RFC 1122 4.2.3.2 and 4.2.3.6: with the keep-alive interval shorter than
/// the delayed-ACK time, a keep-alive comes due while an ACK is delayed.
/// The keep-alive carries SEG.SEQ = SND.NXT-1 and the peer drops its ACK
/// field (RFC 9293 section 3.10.7.4, first check), so the delayed ACK must
/// go as a normal ACK before it. Otherwise the ACK goes only inside the
/// keep-alive and the sender moves one segment per retransmission timeout.
#[test]
fn keep_alive_shorter_than_ack_delay_keeps_the_transfer_rate() {
    let total = 64 * 1024;
    let plain = bulk_to_b(total, None);
    let with_keep_alive = bulk_to_b(total, Some(50));
    assert!(
        with_keep_alive <= plain,
        "keep-alives at 50 ms: {with_keep_alive} ms; without: {plain} ms"
    );
}
