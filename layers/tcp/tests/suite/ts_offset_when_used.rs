//! A row works out its timestamp offset (RFC 7323 section 5.4, the
//! per-connection offset of RFC 6191's clock) only when it may use
//! Timestamps: a SYN taken in LISTEN by a row that offers them, a reopen from
//! TIME-WAIT by a row that offers them, and a `Set` that turns the offer on
//! for a connection with both ends. An OPEN starts with the offer off. A row
//! that never offers Timestamps never sends a TSval and keeps no offset.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};
use fictionet_layer_tcp::{Syns, ts_offset};

use crate::common::made;

const A: [u8; 4] = [10, 0, 0, 1];
const B: [u8; 4] = [10, 0, 0, 2];

fn named(a: TcpHostAnswer) -> TcpName {
    let TcpHostAnswer::Named(n) = a else {
        panic!("OPEN refused: {a:?}");
    };
    n
}

fn active(h: &mut crate::common::Host, now: u64) -> TcpName {
    named(h.host_call(
        now,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::V4(A),
            local_port: 10000,
            remote_address: Address::V4(B),
            remote_port: 80,
        },
    ))
}

fn passive(h: &mut crate::common::Host, now: u64) -> TcpName {
    named(h.host_call(
        now,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ))
}

fn offset_of(h: &crate::common::Host) -> u32 {
    h.rows[0].incarnation.send_cold.ts_offset
}

fn hash_of(h: &crate::common::Host) -> u32 {
    ts_offset(&h.key, &h.rows[0].incarnation.ends)
}

/// Sends `a`'s SYN to `b` at `now`.
fn syn(a: &mut crate::common::Host, b: &mut crate::common::Host, now: u64) {
    let mut out = vec![0u8; 1600];
    let (n, net) = crate::common::pull(a, &mut out, now).expect("the SYN");
    let _ = b.take(&net, &out[..n], Syns::Taken, now);
}

#[test]
fn no_offset_without_timestamps() {
    let mut a = made(4096, 1);
    let mut b = made(4096, 2);
    passive(&mut b, 0);
    active(&mut a, 1);
    assert_eq!(offset_of(&a), 0, "an active OPEN offering no Timestamps");
    syn(&mut a, &mut b, 1);
    assert_ne!(hash_of(&b), 0);
    assert_eq!(
        offset_of(&b),
        0,
        "a SYN taken by a row offering no Timestamps"
    );
}

#[test]
fn offset_once_timestamps_are_offered() {
    let mut a = made(4096, 1);
    let mut b = made(4096, 2);
    let nb = passive(&mut b, 0);
    assert_eq!(
        b.host_call(
            0,
            TcpHostCall::Set {
                name: nb,
                setting: TcpSetting::Timestamps(true),
            },
        ),
        TcpHostAnswer::Taken
    );
    let na = active(&mut a, 1);
    assert_eq!(
        a.host_call(
            1,
            TcpHostCall::Set {
                name: na,
                setting: TcpSetting::Timestamps(true),
            },
        ),
        TcpHostAnswer::Taken
    );
    assert_eq!(
        offset_of(&a),
        hash_of(&a),
        "SYN-SENT, Timestamps offered by a Set"
    );
    syn(&mut a, &mut b, 1);
    assert_eq!(
        offset_of(&b),
        hash_of(&b),
        "a SYN taken by a row offering Timestamps"
    );
}

/// Whether an incarnation of a row with the offer `offer` may send a TSval
/// (`Conn::options`): it agreed Timestamps, or it is in SYN-SENT and its SYN
/// offers them (`Conn::syn_timestamp_offer`).
fn may_use(offer: bool, i: &crate::conn::Incarnation) -> bool {
    let syn_offer = match i.send_cold.active_ts_offer {
        crate::conn::SynTimestampOffer::Current => offer,
        crate::conn::SynTimestampOffer::On => true,
        crate::conn::SynTimestampOffer::Off => false,
    };
    matches!(i.agreed.stamps, crate::conn::Stamps::On)
        | (matches!(i.state, fictionet_layer_tcp::State::SynSent) & syn_offer)
}

/// The paths a run went through, counted to show the checker reached them.
#[derive(Default)]
struct Seen {
    reopened: u64,
    reopened_with_timestamps: u64,
    restored: u64,
}

/// A row with both ends that may use Timestamps has its timestamp offset,
/// and so has the TIME-WAIT incarnation a reopened row keeps to go back to.
fn check(h: &crate::common::Host, step: usize) {
    for (at, row) in h.rows.iter().enumerate() {
        let i = &row.incarnation;
        let four = !matches!(
            i.state,
            fictionet_layer_tcp::State::Closed | fictionet_layer_tcp::State::Listen
        );
        let offer = row.settings.offer_timestamps;
        if four && may_use(offer, i) {
            assert_eq!(
                i.send_cold.ts_offset,
                ts_offset(&h.key, &i.ends),
                "step {step}, row {at} in {:?}",
                i.state
            );
        }
        if let Some(saved) = &row.reopen.saved
            && row.reopen.from_tw
            && may_use(offer, saved)
        {
            assert_eq!(
                saved.send_cold.ts_offset,
                ts_offset(&h.key, &saved.ends),
                "step {step}, row {at}: the kept TIME-WAIT incarnation"
            );
        }
    }
}

/// Counts the reopens from TIME-WAIT and the returns to it among the rows'
/// state changes since `before`.
fn note(h: &crate::common::Host, before: &mut [fictionet_layer_tcp::State; 2], seen: &mut Seen) {
    use fictionet_layer_tcp::State;
    for (at, row) in h.rows.iter().enumerate() {
        let now = row.incarnation.state;
        match (before[at], now) {
            (State::TimeWait, State::SynReceived) => {
                seen.reopened += 1;
                if matches!(row.incarnation.agreed.stamps, crate::conn::Stamps::On) {
                    seen.reopened_with_timestamps += 1;
                }
            }
            (State::SynReceived, State::TimeWait) => seen.restored += 1,
            _ => {}
        }
        before[at] = now;
    }
}

/// Host calls drawn at random on two hosts of two rows each, segments
/// passed between them, time going on; the offset checked after each call
/// and each segment taken. Each host listens on ports 80 and 81 and opens
/// from ports 10000 and 10001, so a row in TIME-WAIT on one host can be
/// reopened by the other's next OPEN, and a reopened row can go back to
/// TIME-WAIT on a reset.
fn run_random(runs: u64) -> Seen {
    let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
    let mut draw = |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };
    let mut seen = Seen::default();
    for _ in 0..runs {
        let mut hosts = [made2(1), made2(2)];
        let mut states = [[fictionet_layer_tcp::State::Closed; 2]; 2];
        let mut names: [[Option<TcpName>; 2]; 2] = [[None; 2]; 2];
        let mut now = 1;
        let mut out = vec![0u8; 1600];
        for step in 0..120 {
            let h = draw(2) as usize;
            let r = draw(2) as usize;
            let (local, remote) = if h == 0 { (A, B) } else { (B, A) };
            let call = match draw(8) {
                0 => Some(TcpHostCall::OpenActive {
                    row: r,
                    local_address: Address::V4(local),
                    local_port: 10000 + draw(2) as u16,
                    remote_address: Address::V4(remote),
                    remote_port: 80 + draw(2) as u16,
                }),
                1 => Some(TcpHostCall::OpenPassive {
                    row: r,
                    local_port: 80 + r as u16,
                    bound: TcpBound::Any,
                }),
                2 | 3 => names[h][r].map(|name| TcpHostCall::Set {
                    name,
                    setting: TcpSetting::Timestamps(draw(3) != 0),
                }),
                4 => names[h][r].map(|name| TcpHostCall::Close { name }),
                5 => names[h][r].map(|name| TcpHostCall::Abort { name }),
                _ => None,
            };
            if let Some(call) = call {
                let ans = hosts[h].host_call(now, call);
                if let TcpHostAnswer::Named(n) = ans {
                    names[h][r] = Some(n);
                    if draw(2) == 0 {
                        let set = TcpHostCall::Set {
                            name: n,
                            setting: TcpSetting::Timestamps(true),
                        };
                        let _ = hosts[h].host_call(now, set);
                    }
                }
                check(&hosts[h], step * 10);
                note(&hosts[h], &mut states[h], &mut seen);
            }
            while let fictionet_core::layer::Pulled::Up(_) = hosts[h].pull_report() {}
            for _ in 0..4 {
                for from in 0..2 {
                    if let Some((n, net)) = crate::common::pull(&mut hosts[from], &mut out, now) {
                        let bytes = out[..n].to_vec();
                        if draw(8) != 0 {
                            let _ = hosts[1 - from].take(&net, &bytes, Syns::Taken, now);
                            check(&hosts[1 - from], step * 10 + 1);
                            note(&hosts[1 - from], &mut states[1 - from], &mut seen);
                        }
                    }
                    note(&hosts[from], &mut states[from], &mut seen);
                }
            }
            now += draw(400);
            check(&hosts[0], step * 10 + 2);
            check(&hosts[1], step * 10 + 3);
            note(&hosts[0], &mut states[0], &mut seen);
            note(&hosts[1], &mut states[1], &mut seen);
        }
    }
    seen
}

#[test]
fn rows_that_may_use_timestamps_have_their_offset() {
    let seen = run_random(RUNS);
    assert!(seen.reopened > 0, "no reopen from TIME-WAIT reached");
    assert!(
        seen.reopened_with_timestamps > 0,
        "no reopen from TIME-WAIT agreeing Timestamps reached"
    );
    assert!(seen.restored > 0, "no return to TIME-WAIT reached");
}

/// Runs of the random checker in the test suite.
const RUNS: u64 = 100000;

fn made2(seed: u32) -> crate::common::Host {
    use fictionet_layer_tcp::{Arenas, Config, Conn, NO_RESET, RESETS, Run, Tcp, layout};
    let config = Config {
        connections: 2,
        receive_bytes: 4096,
        send_bytes: 4096,
        runs: 8,
        early_runs: 8,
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
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit layout")
}
