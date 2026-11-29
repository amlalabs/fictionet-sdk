//! The bounded-wait clause (`TcpLayerTopRowBoundedWait.BoundedWait`) run
//! natively: a row that waits on the peer, or owes a reply, has a deadline
//! armed (`timers.wake < FAR`), owes work now (`owes`), or is in the clock's
//! last half (`now >= FAR / 2`). Each test below is a run where the clause
//! holds or a run where the row waits with no deadline at all.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Config, Conn, Ends, FAR, Fin, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;
type Row = Conn<Vec<u8>, Vec<Run>>;

fn made(seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 4096,
        send_bytes: 4096,
        runs: runs_for(4096),
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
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

const AB: Network = Network::V4 {
    source: 0x0a00_0001,
    destination: 0x0a00_0002,
};
const BA: Network = Network::V4 {
    source: 0x0a00_0002,
    destination: 0x0a00_0001,
};

/// The clause's `Waiting`: a peer-waiting state, or ESTABLISHED / CLOSE-WAIT
/// with data outstanding, a FIN queued or sent, text against a zero window,
/// or an ACK owed.
fn waiting(r: &Row) -> bool {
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

/// The clause's `Bounded`.
fn bounded(r: &Row) -> bool {
    r.incarnation.timers.wake < FAR || r.owes || r.now >= FAR / 2
}

/// Two hosts on a wire with a one-way delay of 10 ms; `b_live` false drops
/// everything B sends and everything sent to B (B gone).
struct World {
    a: Host,
    b: Host,
    now: u64,
    flight: Vec<(u64, bool, Vec<u8>)>,
    b_live: bool,
    /// Every clause violation seen at a wake: (time, host, state).
    broken: Vec<(u64, char, State)>,
}

impl World {
    fn connected() -> Self {
        let mut w = Self {
            a: made(1000),
            b: made(900_000),
            now: 1000,
            flight: Vec::new(),
            b_live: true,
            broken: Vec::new(),
        };
        w.b.rows[0]
            .open_passive(80, fictionet_layer_tcp::Bound::Any)
            .unwrap();
        let ends = Ends {
            network: AB,
            local_port: 10000,
            remote_port: 80,
        };
        w.a.connect(0, ends, w.now).unwrap();
        w.run(1100);
        assert_eq!(w.a.rows[0].incarnation.state, State::Established);
        assert_eq!(w.b.rows[0].incarnation.state, State::Established);
        w
    }

    fn pass(&mut self) {
        let mut out = vec![0u8; 70000];
        loop {
            let mut any = false;
            let now = self.now;
            let mut i = 0;
            while i < self.flight.len() {
                if self.flight[i].0 <= now {
                    let (_, to_b, bytes) = self.flight.remove(i);
                    if to_b {
                        let _ = self.b.take_with_ce(&AB, &bytes, Syns::Taken, false, now);
                    } else {
                        let _ = self.a.take_with_ce(&BA, &bytes, Syns::Taken, false, now);
                    }
                    any = true;
                } else {
                    i += 1;
                }
            }
            while let Some((n, _)) = self.a.pull(&mut out, now) {
                if self.b_live {
                    self.flight.push((now + 10, true, out[..n].to_vec()));
                }
                any = true;
            }
            while let Some((n, _)) = self.b.pull(&mut out, now) {
                if self.b_live {
                    self.flight.push((now + 10, false, out[..n].to_vec()));
                }
                any = true;
            }
            if !any {
                return;
            }
        }
    }

    /// Runs to `end` moving the clock only to the next wake or delivery,
    /// checking the clause on both rows at every stop. Answers whether it
    /// stopped quiet (both hosts report `FAR`, nothing in flight).
    fn run(&mut self, end: u64) -> bool {
        loop {
            self.pass();
            for (name, row) in [('A', &self.a.rows[0]), ('B', &self.b.rows[0])] {
                if waiting(row) && !bounded(row) {
                    self.broken.push((self.now, name, row.incarnation.state));
                }
            }
            let wa = self.a.earliest();
            let wb = self.b.earliest();
            let wf = self.flight.iter().map(|f| f.0).min().unwrap_or(FAR);
            let w = wa.min(wb).min(wf);
            if w == FAR {
                return true;
            }
            if w > end {
                self.now = end;
                return false;
            }
            self.now = w.max(self.now + 1);
        }
    }
}

/// FIN-WAIT-2 after application release, the peer never closes: our FIN is
/// acknowledged and FIN-WAIT-2 arms the `tcp_fin_timeout` deadline
/// (`arm_fin_wait_2`, on the TIME-WAIT timer), so the clause holds at every
/// stop and the row is deleted at the bound.
#[test]
fn orphaned_fin_wait_2_ends_at_tcp_fin_timeout() {
    let mut w = World::connected();
    w.a.rows[0].release_application(w.now);
    assert!(!w.run(w.now + 1_000), "the FIN-WAIT-2 deadline is armed");
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::FinWait2);
    assert_eq!(w.b.rows[0].incarnation.state, State::CloseWait);
    assert!(waiting(a));
    assert!(a.incarnation.timers.wake < FAR);
    assert!(bounded(a));
    assert!(w.run(w.now + 3_600_000), "quiet once the row is deleted");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert!(w.broken.is_empty(), "{:?}", w.broken);
}

/// Orphaned FIN-WAIT-2, peer gone: the peer acknowledges our FIN and then vanishes
/// (crash, partition). The FIN-WAIT-2 deadline still ends the row.
#[test]
fn fin_wait_2_with_vanished_peer_ends() {
    let mut w = World::connected();
    w.a.rows[0].release_application(w.now);
    assert!(!w.run(w.now + 1_000));
    w.b_live = false;
    assert!(w.run(w.now + 7_200_000), "nothing left to happen");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert!(w.broken.is_empty(), "{:?}", w.broken);
}

/// Orphaned FIN-WAIT-2 with a user timeout set and keep-alives off: the user timeout
/// arms nothing here (`user_timeout_deadline` answers FAR with nothing
/// outstanding), and the FIN-WAIT-2 deadline bounds the wait.
#[test]
fn fin_wait_2_with_user_timeout_is_bounded() {
    let mut w = World::connected();
    w.a.rows[0].set_user_timeout(300_000);
    w.a.rows[0].release_application(w.now);
    assert!(!w.run(w.now + 1_000));
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::FinWait2);
    assert_eq!(a.incarnation.user_timeout_at, FAR);
    assert!(a.incarnation.timers.wake < FAR);
    assert!(bounded(a));
}

/// BOUNDED: with keep-alives on, FIN-WAIT-2 arms the keep-alive deadline
/// (alive.rs:101-104 `arm_idle`: FIN-WAIT-2 is eligible), so the clause holds. The
/// connection still never ends while the peer answers.
#[test]
fn fin_wait_2_with_keep_alive_is_bounded() {
    let mut w = World::connected();
    w.a.rows[0].set_keep_alive(10_000);
    w.a.rows[0].close().unwrap();
    assert!(!w.run(w.now + 60_000));
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::FinWait2);
    assert!(a.incarnation.timers.wake < FAR);
    assert!(w.broken.is_empty(), "{:?}", w.broken);
}

/// BOUNDED (armed forever): R2 set to FAR (`set_r2`, conn.rs:1363, RFC 9293
/// MUST-21 lets the application choose it) and a silent peer with data
/// outstanding: the retransmission timer stays armed, so the clause holds,
/// but the connection never closes (output.rs:1696 and arrive.rs:1894 test `r2 < FAR`).
#[test]
fn infinite_r2_retransmits_forever() {
    let mut w = World::connected();
    w.a.rows[0].set_r2(FAR);
    w.a.rows[0].send(&[1; 100]).unwrap();
    w.b_live = false;
    assert!(!w.run(w.now + 3_600_000));
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::Established);
    assert!(a.incarnation.timers.retransmit < FAR);
    assert!(w.broken.is_empty(), "{:?}", w.broken);
}

/// Releasing one end and closing the other meets the clause at every stop
/// (FIN-WAIT-1, FIN-WAIT-2, LAST-ACK and TIME-WAIT all arm a deadline).
#[test]
fn full_close_meets_the_clause() {
    let mut w = World::connected();
    w.a.rows[0].release_application(w.now);
    assert!(!w.run(w.now + 1_000));
    w.b.rows[0].close().unwrap();
    assert!(w.run(w.now + 600_000));
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
    assert_eq!(w.b.rows[0].incarnation.state, State::Closed);
    assert!(w.broken.is_empty(), "{:?}", w.broken);
}

/// ROW-LEVEL GAP, host bounded by the layer below: the ACK of the peer's FIN
/// is owed (`arrive_fin`, arrive.rs:2448, no delayed-ACK timer) and the layer
/// below answers `Later` for it (`deferred_chosen`, lib.rs:1681-1688: no
/// deadline is armed for a pure ACK by `arm_deferred_first`, output.rs:1560-1568,
/// and `owes` is cleared). The row waits with no deadline of its own;
/// `Tcp::earliest_deferred` (lib.rs:1815) answers `FAR - 1`, so the bound is
/// the layer below's own wake. Moving the clock clears the deferral
/// (`clear_deferred`) and the ACK goes.
#[test]
fn deferred_owed_ack_has_no_deadline_of_its_own() {
    let mut w = World::connected();
    w.b.rows[0].close().unwrap();
    let mut out = vec![0u8; 2000];
    let now = w.now;
    let (n, _) = w.b.pull(&mut out, now).expect("B's FIN");
    let _ = w.a.take_with_ce(&BA, &out[..n], Syns::Taken, false, now);
    assert_eq!(w.a.rows[0].incarnation.state, State::CloseWait);
    assert!(w.a.rows[0].incarnation.ack_owed);
    assert!(w.a.choose(now).is_some());
    w.a.deferred_chosen(now);
    let a = &w.a.rows[0];
    assert!(waiting(a));
    assert_eq!(a.incarnation.timers.wake, FAR);
    assert!(!a.owes);
    assert!(!bounded(a), "the row-level clause fails");
    assert_eq!(w.a.earliest(), FAR - 1);
    let (_, _) =
        w.a.pull(&mut out, now + 1)
            .expect("the ACK goes once time moves");
    assert!(!w.a.rows[0].incarnation.ack_owed);
}

/// `set_fin_timeout(FAR)` no longer waits for ever: the timeout is clamped
/// to 120 seconds, so orphaned FIN-WAIT-2 with
/// a silent peer arms a deadline and the row is deleted at the bound.
#[test]
fn fin_timeout_far_is_clamped_to_tcp_fin_timeout_max() {
    let mut w = World::connected();
    w.a.rows[0].set_fin_timeout(FAR);
    w.a.rows[0].release_application(w.now);
    assert!(!w.run(w.now + 1_000));
    let a = &w.a.rows[0];
    assert_eq!(a.incarnation.state, State::FinWait2);
    assert!(a.incarnation.timers.wake < FAR);
    assert!(bounded(a));
    assert!(w.run(w.now + 200_000), "quiet once the row is deleted");
    assert_eq!(w.a.rows[0].incarnation.state, State::Closed);
}
