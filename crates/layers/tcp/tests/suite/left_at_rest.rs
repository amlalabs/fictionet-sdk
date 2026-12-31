//! When the wake of the host is later than `t`, no work that may go at `t` is left,
//! but for what the layer below put off at the host's clock, and text or a FIN with a reason of RFC
//! 3168 section 6.1.2, or RFC 7323 sections 2.4 or 5.4. `wake` is asked after every single call, so
//! no `prepare` need stand between a SEND and the question. What may go is read from the segments.

use super::nothing_left::{PEER_ISS, arrive};
use super::nothing_left_data::Run;
use crate::common::{F_ACK, F_FIN, F_RST, F_SYN, Host, flags_of, made_rows, prepare, pull};
use crate::conn::Reset;
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpState};
use fictionet_proto_tcp::segment::{Outgoing, Summary};
use std::collections::BTreeMap;

const LAST: u64 = u64::MAX - 1;

/// The times to look at: none unless the wake is later than the clock.
fn times(now: u64, wake: u64) -> Vec<u64> {
    if wake <= now {
        return Vec::new();
    }
    let last = if wake == u64::MAX { LAST } else { wake - 1 };
    let mut at = vec![now, now + (last - now) / 2, last];
    at.dedup();
    at
}

fn row_put_off(a: &Host, row: usize) -> bool {
    a.clock == a.deferred_at && a.rows[row].incarnation.cold_mask & crate::COLD_DEFERRED != 0
}

type Met = BTreeMap<&'static str, u64>;

fn count(met: &mut Met, what: &'static str) {
    *met.entry(what).or_default() += 1;
}

/// The text or the FIN that may go, and why it is left at each time before the wake.
fn check_data(run: &Run, closed: bool, fin_sent: bool, last: &'static str, met: &mut Met) {
    let state = run.a.status(run.name).map(|s| s.state);
    if !matches!(state, Some(TcpState::Established | TcpState::FinWait1)) {
        return;
    }
    let text = run.rules(run.window).contains(&true);
    let fin = closed && !fin_sent && run.queued == 0 && run.una == run.next;
    let fin = fin && run.window > 0 && run.ahead > 0;
    if !text && !fin {
        count(met, "nothing may go");
        return;
    }
    let row = &run.a.rows[0].incarnation;
    let wake = Layer::wake(&run.a);
    if wake <= run.now {
        count(
            met,
            if text {
                "text: wake now"
            } else {
                "FIN: wake now"
            },
        );
        if last == "send" || last == "close" {
            count(met, "wake now after a SEND or CLOSE");
        }
        return;
    }
    for t in times(run.now, wake) {
        let why = if row_put_off(&run.a, 0) {
            match (text, t > run.now) {
                (true, false) => "text: put off",
                (true, true) => "text: put off, a later time",
                (false, false) => "FIN: put off",
                (false, true) => "FIN: put off, a later time",
            }
        } else if text && run.ahead == 0 {
            "text: older ACK"
        } else if row.ecn.timer_hold && run.echoed && t < row.ecn.hold_end {
            match (text, last) {
                (true, "send") => "text: hold, just after a SEND",
                (true, _) => "text: hold",
                (false, _) => "FIN: hold",
            }
        } else if text
            && run.options.timestamps.is_some()
            && t == run.now
            && run.at_once == (1 << 31) - 1
        {
            "text: full millisecond"
        } else {
            panic!(
                "after {last} at {}, wake {wake}: at {t} text {text} or FIN {fin} may go and is \
                 left; queued {}, window {}, hold {} to {}, owes {}, retransmit {}, persist {}",
                run.now,
                run.queued,
                run.window,
                row.ecn.timer_hold,
                row.ecn.hold_end,
                run.a.rows[0].owes,
                row.timers.retransmit,
                row.timers.persist,
            )
        };
        count(met, why);
    }
}

/// One random call, a segment sent or put off, one that comes, or time that passes.
fn call(run: &mut Run, closed: &mut bool, fin_sent: &mut bool) -> &'static str {
    match run.below(10) {
        0..=2 if !*closed => {
            let most = if run.below(3) == 0 { 6_000 } else { 120 };
            let count = run.below(most);
            run.send(count);
            "send"
        }
        3 if !*closed && run.below(8) == 0 => {
            let close = TcpHostCall::Close { name: run.name };
            assert_eq!(run.a.host_call(run.now, close), TcpHostAnswer::Taken);
            *closed = true;
            "close"
        }
        4 => {
            if prepare(&mut run.a, run.now).is_some() {
                Layer::deferred(&mut run.a, run.now);
            }
            "deferred"
        }
        5..=7 => {
            let before = run.next;
            let text = run.queued;
            let _ = run.pull();
            let took = u64::from(run.next.wrapping_sub(before));
            *fin_sent |= *closed && took > text - run.queued;
            "pull"
        }
        8 => {
            let sent = u64::from(run.next.wrapping_sub(run.una));
            let part = if run.below(3) == 0 {
                run.below(sent + 1)
            } else {
                sent
            };
            let (ahead, echo) = (run.below(6) == 0, run.below(3) == 0);
            let window = [0, 300, 2_000, 60_000][run.below(4) as usize];
            run.acked(run.una.wrapping_add(part as u32), ahead, echo, window);
            "arrive"
        }
        _ => {
            let wake = Layer::wake(&run.a);
            let to =
                if run.now < wake && wake < run.now.saturating_add(100_000) && run.below(2) == 0 {
                    wake
                } else {
                    run.now
                        .saturating_add([1, 50, 1_000][run.below(3) as usize])
                };
            run.later(to.min(LAST));
            "time"
        }
    }
}

#[test]
fn no_text_and_no_fin_is_left_before_the_wake() {
    let mut met = Met::new();
    let mut calls = 0u64;
    // The last run puts a FIN on hold with Reno alone.
    for seed in (1..=40_000u32).chain([46_150]) {
        let mut run = Run::new(seed, seed % 2 == 0, (seed % 4) as u8, None);
        if seed % 8 == 0 {
            let left = run.below(100_000);
            run.later(LAST - left);
        }
        let (mut closed, mut fin_sent) = (false, false);
        for _ in 0..200 {
            calls += 1;
            let last = call(&mut run, &mut closed, &mut fin_sent);
            // The layer that asks at a later time does so at the clock of its last call.
            if last != "time" {
                check_data(&run, closed, fin_sent, last, &mut met);
            }
            if run.a.status(run.name).is_none() || (fin_sent && run.una == run.next) {
                break;
            }
        }
    }
    println!("{calls} calls: {met:#?}");
    assert_eq!(met.len(), 12, "an arm is not reached");
}

/// A SEND in a millisecond that has sent all it may, with a `prepare` after it and without.
#[test]
fn a_full_millisecond_wakes_at_once_or_in_the_next_one() {
    let mut met = Met::new();
    for polls in [false, true] {
        let mut run = Run::new(1, true, 8, Some(60_000));
        while run.at_once < (1 << 31) - 1 {
            run.send(1 << 16);
            while run.pull().is_some() {}
            run.acked(run.next, false, false, 60_000);
        }
        run.send(500);
        if polls {
            assert!(run.pull().is_none());
        }
        check_data(&run, false, false, "send", &mut met);
    }
    assert_eq!(
        (met["text: wake now"], met["text: full millisecond"]),
        (1, 1)
    );
}

const ROWS: usize = 4;

/// What one place of the host waits to send, from the calls and the segments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    Free,
    Listens(TcpName),
    /// The SYN (dialled) or the SYN,ACK has not gone.
    Owes(TcpName, bool),
    Went(TcpName),
}

struct Several {
    a: Host,
    now: u64,
    draw: u64,
    port: u16,
    places: [(Place, u16, u16); ROWS],
}

impl Several {
    const fn below(&mut self, n: u64) -> u64 {
        self.draw ^= self.draw << 13;
        self.draw ^= self.draw >> 7;
        self.draw ^= self.draw << 17;
        self.draw % n
    }

    fn arrive(&mut self, from: u16, to: u16, flags: u8, ack: u32) {
        let out = Outgoing {
            source_port: from,
            destination_port: to,
            sequence: PEER_ISS,
            acknowledgment: ack,
            flags,
            window: 60_000,
            urgent: 0,
            options: Summary::absent(),
        };
        arrive(&mut self.a, self.now, &out, &[]);
    }

    /// A dial or a listener at the free place `row`.
    fn open(&mut self, row: usize) {
        self.port += 1;
        let local_port = 10_000 + self.port;
        let dials = self.below(2) == 0;
        let open = if dials {
            TcpHostCall::OpenActive {
                row,
                local_address: Address::v4(crate::common::two_hosts::address(0)),
                local_port,
                remote_address: Address::v4(crate::common::two_hosts::address(1)),
                remote_port: 80,
            }
        } else {
            TcpHostCall::OpenPassive {
                row,
                local_port,
                bound: TcpBound::Any,
            }
        };
        if let TcpHostAnswer::Named(name) = self.a.host_call(self.now, open) {
            let to = if dials {
                Place::Owes(name, true)
            } else {
                Place::Listens(name)
            };
            self.places[row] = (to, local_port, 80);
        }
    }

    /// The next segment goes.
    fn sent(&mut self) {
        let mut out = [0; 2_048];
        let Some((len, _)) = pull(&mut self.a, &mut out, self.now) else {
            return;
        };
        let seg = &out[..len];
        let port = u16::from_be_bytes([seg[0], seg[1]]);
        assert_eq!(flags_of(seg) & F_FIN, 0);
        if flags_of(seg) & F_SYN != 0 {
            for place in &mut self.places {
                if let (Place::Owes(name, _), true) = (place.0, place.1 == port) {
                    place.0 = Place::Went(name);
                }
            }
        } else {
            assert_ne!(flags_of(seg) & (F_RST | F_ACK), 0);
        }
    }

    fn step(&mut self) {
        let row = self.below(ROWS as u64) as usize;
        let (place, local, remote) = self.places[row];
        match self.below(9) {
            0 | 1 if place == Place::Free => self.open(row),
            0..=2 => {
                if let Place::Listens(name) = place {
                    self.arrive(80, local, F_SYN, 0);
                    self.places[row].0 = Place::Owes(name, false);
                }
            }
            3 => self.arrive(81, 9, F_ACK, 7),
            4 => {
                let name = match place {
                    Place::Free => return,
                    Place::Listens(n) | Place::Owes(n, _) | Place::Went(n) => n,
                };
                if self.below(3) == 0 {
                    let _ = self.a.host_call(self.now, TcpHostCall::Abort { name });
                    self.places[row].0 = Place::Free;
                } else if matches!(place, Place::Went(_)) {
                    self.arrive(remote, local, F_ACK, 3);
                }
            }
            5 => {
                if prepare(&mut self.a, self.now).is_some() {
                    Layer::deferred(&mut self.a, self.now);
                }
            }
            6 | 7 => self.sent(),
            _ => {
                let wake = Layer::wake(&self.a);
                self.now = if self.now < wake
                    && wake < self.now.saturating_add(100_000)
                    && self.below(2) == 0
                {
                    wake
                } else {
                    self.now
                        .saturating_add([1, 50, 1_000][self.below(3) as usize])
                }
                .min(LAST);
            }
        }
    }

    fn check(&mut self, met: &mut Met) {
        let wake = Layer::wake(&self.a);
        let at = times(self.now.max(self.a.clock), wake);
        for row in 0..ROWS {
            let Place::Owes(name, dialled) = self.places[row].0 else {
                continue;
            };
            let state = self.a.status(name).map(|s| s.state);
            if !matches!(state, Some(TcpState::SynSent | TcpState::SynReceived)) {
                self.places[row].0 = Place::Free;
                continue;
            }
            if at.is_empty() {
                count(
                    met,
                    if dialled {
                        "SYN: wake now"
                    } else {
                        "SYN,ACK: wake now"
                    },
                );
            }
            for t in &at {
                assert!(
                    row_put_off(&self.a, row),
                    "dialled {dialled}: the SYN is left at {t}, wake {wake}, clock {}",
                    self.a.clock
                );
                count(
                    met,
                    match (dialled, *t > self.now) {
                        (true, false) => "SYN: put off",
                        (true, true) => "SYN: put off, a later time",
                        (false, false) => "SYN,ACK: put off",
                        (false, true) => "SYN,ACK: put off, a later time",
                    },
                );
            }
        }
        self.check_resets(&at, wake, met);
    }

    fn check_resets(&self, at: &[u64], wake: u64, met: &mut Met) {
        let aborts = self
            .a
            .rows
            .iter()
            .any(|r| matches!(r.reset, Reset::Owed { .. }));
        if self.a.owed_len == 0 && !aborts {
            return;
        }
        let of_abort = self.a.owed_len == 0;
        if at.is_empty() {
            count(
                met,
                if of_abort {
                    "reset of an ABORT: wake now"
                } else {
                    "reset: wake now"
                },
            );
        }
        for t in at {
            assert!(
                self.a.deferred_mask & crate::DEFERRED_OWED != 0
                    && self.a.chosen_owed() >= self.a.owed_len
                    && self.a.clock == self.a.deferred_at,
                "a reset is left at {t}, wake {wake}, owed {}, aborts {aborts}",
                self.a.owed_len
            );
            count(
                met,
                match (aborts, *t > self.now) {
                    (false, false) => "reset: put off",
                    (false, true) => "reset: put off, a later time",
                    (true, false) => "reset: put off, an ABORT behind it",
                    (true, true) => "reset: put off, an ABORT behind it, a later time",
                },
            );
        }
    }
}

#[test]
fn no_syn_and_no_reset_is_left_before_the_wake() {
    let mut met = Met::new();
    let mut calls = 0u64;
    // The last run puts a FIN on hold with Reno alone.
    for seed in (1..=40_000u32).chain([46_150]) {
        let mut run = Several {
            a: made_rows(ROWS, 1 << 12, seed),
            now: if seed % 8 == 0 { LAST - 5_000 } else { 1 },
            draw: u64::from(seed).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1,
            port: 0,
            places: [(Place::Free, 0, 0); ROWS],
        };
        for _ in 0..200 {
            run.step();
            calls += 1;
            run.check(&mut met);
        }
    }
    println!("{calls} calls: {met:#?}");
    assert_eq!(met.len(), 12, "an arm is not reached");
}
