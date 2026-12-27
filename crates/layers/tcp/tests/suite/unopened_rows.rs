//! A row whose generation is 0 was not opened since `Tcp::new` or its last
//! `Tcp::settle`: it is CLOSED, owes no reset and has no report to pull. Two
//! hosts driven at random through the public calls of TCP, and after every
//! call every row of generation 0 is looked at. The runs count each way a
//! row's generation, reset and reports change, and fail when one is missing.

use std::collections::BTreeMap;

use crate::Prepared;
use crate::common::two_hosts::{Did, PLACES, World};
use crate::common::{F_RST, F_SYN, Host, Opts, flags_of, made_rows, pair, prepare, pull, row_set};
use crate::conn::{CloseReport, Reset, State};
use fictionet_core::CookieKey;
use fictionet_core::layer::{Layer, Learns, Rows};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};
use fictionet_layer_tcp::{Arenas, Config, NO_RESET, RESETS, Tcp, runs_for};

/// The reports a row may owe beside how its connection closed.
const REPORTS: [&str; 4] = ["urgent", "icmp", "r1", "abandoned"];

/// What the statement and the counts read of a row.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Row {
    generation: u64,
    state: State,
    reset: bool,
    pending: bool,
    close: CloseReport,
    /// Which of `REPORTS` are owed.
    owed: [bool; 4],
    /// Nothing for a later call to act on: no segment owed, no address
    /// waited for, and not the row `prepare` chose.
    idle: bool,
}

fn row(h: &Host, at: usize) -> Row {
    let r = h.rows.row(at).expect("a row");
    Row {
        generation: r.generation,
        state: r.incarnation.state,
        reset: !matches!(r.reset, Reset::None),
        pending: r.reports.pending,
        close: r.reports.close,
        owed: [
            r.reports.urgent,
            r.reports.icmp.active,
            r.reports.r1,
            r.reports.abandoned > 0,
        ],
        idle: !r.owes
            && r.incarnation.wait_v6 == 0
            && !matches!(h.prepared, Prepared::Row(p) if p == at),
    }
}

type Rowss = [[Row; PLACES]; 2];

fn rows(w: &World) -> Rowss {
    [0, 1].map(|h| std::array::from_fn(|at| row(&w.hosts[h], at)))
}

type Tally = BTreeMap<String, u64>;

fn count(t: &mut Tally, what: String) {
    *t.entry(what).or_default() += 1;
}

/// Counts what the call `by` changed, then looks at every row.
fn look(w: &World, before: &Rowss, by: &str, seed: u32, t: &mut Tally) {
    let after = rows(w);
    for is in after.iter().flatten() {
        let of = if is.generation == 0 { "0" } else { "later" };
        count(
            t,
            format!("row: {of} {:?} {} {}", is.state, is.reset, is.pending),
        );
    }
    for (was, is) in before.iter().flatten().zip(after.iter().flatten()) {
        match (was.generation, is.generation) {
            (0, 0) => count(t, "a row unopened before and after".into()),
            (a, b) if a == b => {}
            (0, _) => count(t, format!("generation 0 to a new one: {by}")),
            (_, 0) => count(t, format!("generation to 0: {by}")),
            _ => count(t, format!("generation to a later one: {by}")),
        }
        if was.reset != is.reset {
            let to = if is.reset { "owed" } else { "none" };
            count(t, format!("reset to {to}: {by}"));
        }
        if was.pending && !is.pending {
            count(t, format!("reports to none: {by}"));
        }
        if is.close != was.close && is.close != CloseReport::None {
            count(
                t,
                format!("close report {:?} in {:?}: {by}", is.close, was.state),
            );
        }
        for ((name, was), is) in REPORTS.iter().zip(was.owed).zip(is.owed) {
            if is && !was {
                count(t, format!("{name} report: {by}"));
            }
        }
        assert!(
            is.generation != 0 || (is.state == State::Closed && !is.reset && !is.pending),
            "seed {seed}, after {by}: a row of generation 0 in {:?}, reset owed {}, report to pull {}",
            is.state,
            is.reset,
            is.pending
        );
        assert!(
            is.generation != 0 || is.idle,
            "seed {seed}, after {by}: a row of generation 0 has work"
        );
    }
}

/// A new host on the rows the host `h` leaves.
fn made_again(w: &mut World, h: usize, seed: u32) {
    let bytes = crate::common::two_hosts::BYTES;
    let old = std::mem::replace(&mut w.hosts[h], made_rows(PLACES, bytes, seed));
    let config = Config {
        connections: PLACES,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
        resets: RESETS,
    };
    let arenas = Arenas {
        rows: old.memory().clone(),
        owed: vec![NO_RESET; RESETS],
    };
    w.hosts[h] = Tcp::new(&config, arenas, [seed as u8; 32]).expect("the arenas fit");
    w.names[h].clear();
}

fn setting(w: &mut World) -> TcpSetting {
    let ms = [1, 300, 5_000, u64::MAX][w.below(4) as usize];
    let on = w.below(2) == 0;
    match w.below(12) {
        0 => TcpSetting::R2Ms(ms),
        1 => TcpSetting::UserTimeoutMs(ms),
        2 | 3 => TcpSetting::KeepAliveMs(ms),
        4 => TcpSetting::KeepAliveIntvlMs(ms),
        5 => TcpSetting::KeepAliveProbes(w.below(3) as u8),
        6 => TcpSetting::FinTimeoutMs(ms),
        7 => TcpSetting::Reports(w.below(4) != 0),
        8 => TcpSetting::Timestamps(on),
        9 => TcpSetting::Ecn(on),
        10 => TcpSetting::AckDelayMs(ms),
        _ => TcpSetting::Cubic(on),
    }
}

/// A name of the generation a row has, 0 too, though no OPEN gave that one.
fn name_now(w: &mut World, h: usize) -> TcpName {
    let row = w.below(PLACES as u64) as usize;
    let generation = w.hosts[h].rows.row(row).expect("a row").generation;
    TcpName { row, generation }
}

/// One call `World::step` does not make; its name.
fn other_call(w: &mut World, seed: u32) -> String {
    let h = w.below(2) as usize;
    match w.below(18) {
        which @ 0..=8 => application_call(w, h, which, seed),
        which => lower_call(w, h, which),
    }
}

/// A call of the application, or a new host on the rows.
fn application_call(w: &mut World, h: usize, which: u64, seed: u32) -> String {
    let at = w.below(PLACES as u64 + 1) as usize;
    let now = w.now;
    match which {
        0 if w.below(20) == 0 => {
            made_again(w, h, seed);
            "new".into()
        }
        0 | 1 => {
            let _ = w.hosts[h].abort_at(now, at);
            "abort_at".into()
        }
        2 => {
            let _ = w.hosts[h].close_at(now, at);
            "close_at".into()
        }
        3 | 4 => {
            let (name, setting) = (name_now(w, h), setting(w));
            let _ = w.hosts[h].host_call(now, TcpHostCall::Set { name, setting });
            "Set".into()
        }
        5 => {
            let name = name_now(w, h);
            let call = match w.below(3) {
                0 => TcpHostCall::Close { name },
                1 => TcpHostCall::Abort { name },
                _ => TcpHostCall::Release { name },
            };
            let what = format!("{call:?}");
            let _ = w.hosts[h].host_call(now, call);
            what.split(' ').next().unwrap_or_default().into()
        }
        6 => {
            let name = name_now(w, h);
            let _ = w.send(h, name, b"text", false);
            "SendWritten".into()
        }
        7 => {
            let _ = w.hosts[h].write_send_at(now, at, b"text");
            "write_send_at".into()
        }
        _ => {
            let _ = w.hosts[h].read_recv_at(now, at, &mut [0; 40]);
            "read_recv_at".into()
        }
    }
}

/// A call of the layers below or of the owner of the device.
fn lower_call(w: &mut World, h: usize, which: u64) -> String {
    let now = w.now;
    match which {
        // `prepare` alone: other calls may come before what follows it.
        9 | 10 => {
            let _ = prepare(&mut w.hosts[h], now);
            "prepare".into()
        }
        11 => {
            let hop = w.below(3) + 1;
            w.hosts[h].waiting_for_v6(hop.into());
            if w.below(2) == 0 {
                w.hosts[h].deferred(now);
            }
            "waiting_for_v6".into()
        }
        12 => {
            let hop = w.below(4);
            w.hosts[h].failed_v6(now, hop.into());
            "failed_v6".into()
        }
        13 => {
            let why = match w.below(6) {
                0 => SendRefusal::Arguments,
                1 => SendRefusal::NoRoute,
                2 => SendRefusal::LocalNetwork,
                3 => SendRefusal::TooLarge(100),
                _ => SendRefusal::AddressUnreachable6,
            };
            w.hosts[h].unsent(now, why);
            "unsent".into()
        }
        14 => {
            w.hosts[h].unblocked();
            let _ = w.hosts[h].learned();
            "unblocked, learned".into()
        }
        15 | 16 => {
            w.now += 6_000;
            let _ = prepare(&mut w.hosts[h], w.now);
            "prepare after 6 s".into()
        }
        _ => {
            let mtu = [0, 40, 576, 1500][w.below(4) as usize];
            w.hosts[h].set_device_mtu(mtu);
            if w.below(8) == 0 {
                w.hosts[h].set_cookie_key(CookieKey::new([7; 32]));
            }
            "set_device_mtu, set_cookie_key".into()
        }
    }
}

/// What a step of `World` was, and how a refused OPEN or SYN met its row.
fn said(did: &Did, unopened: impl Fn(usize) -> bool, t: &mut Tally) -> String {
    match did {
        Did::Called(call, answer) => {
            let what = format!("{call:?}");
            let what = what.split(' ').next().unwrap_or_default().to_owned();
            if let (
                TcpHostCall::OpenActive { row, .. } | TcpHostCall::OpenPassive { row, .. },
                TcpHostAnswer::Refused(why),
            ) = (call, answer)
                && *row < PLACES
                && unopened(*row)
            {
                count(t, format!("{what} of an unopened row refused: {why:?}"));
            }
            what
        }
        Did::Settled(..) => "settle".into(),
        Did::Pulled(_) => "pull".into(),
        Did::Sent(_) => "prepare, emit".into(),
        Did::Took(s) if flags_of(s) & F_SYN != 0 => "arrive, a SYN".into(),
        Did::Took(_) => "arrive".into(),
        Did::Icmp => "arrive, an ICMP error".into(),
        Did::Later => "a step without a call named".into(),
    }
}

/// Every way a row's generation, reset or reports change that the runs must
/// reach: a part of the text of its count. A passive OPEN of an unopened row
/// is refused only when the host has given its last generation.
const WAYS: [&str; 27] = [
    "a row unopened before and after",
    "generation 0 to a new one: OpenActive",
    "generation 0 to a new one: OpenPassive",
    "generation to a later one: OpenActive",
    "generation to a later one: OpenPassive",
    "generation to 0: settle",
    "generation to 0: new",
    "OpenActive of an unopened row refused",
    "reset to owed: Abort",
    "reset to owed: abort_at",
    "reset to none: prepare",
    "reset to none: settle",
    "reset to none: OpenPassive",
    "reset to none: OpenActive",
    "reset to none: new",
    "reports to none: pull",
    "reports to none: new",
    "close report Normal in LastAck",
    "close report Normal in TimeWait: prepare",
    "close report Normal in TimeWait: arrive, a SYN",
    "close report Aborted in Established",
    "close report UserTimeout",
    "close report Closing in SynSent",
    "urgent report",
    "icmp report: failed_v6",
    "r1 report",
    "abandoned report",
];

#[test]
fn a_row_of_generation_zero_is_closed_and_owes_nothing() {
    let mut t = Tally::new();
    for seed in 1..=2_000 {
        let mut w = World::new(seed);
        for _ in 0..3_000 {
            let before = rows(&w);
            let by = if w.below(4) == 0 {
                other_call(&mut w, seed)
            } else {
                let (h, _, did) = w.step();
                said(&did, |at| before[h][at].generation == 0, &mut t)
            };
            look(&w, &before, &by, seed, &mut t);
        }
    }
    for (what, n) in &t {
        println!("{n:>10} {what}");
    }
    for way in WAYS {
        assert!(t.keys().any(|k| k.contains(way)), "never reached: {way}");
    }
}

/// The one other way a reset is owed: keep-alives no one answers. The row
/// keeps its generation, so it is not one the statement speaks of.
#[test]
fn a_reset_owed_by_unanswered_keep_alives_is_of_an_opened_row() {
    let (mut a, _) = pair(Opts::PLAIN, 1);
    for setting in [
        TcpSetting::KeepAliveMs(1_000),
        TcpSetting::KeepAliveIntvlMs(1_000),
        TcpSetting::KeepAliveProbes(1),
    ] {
        row_set(&mut a, 0, setting);
    }
    let mut now = 1;
    let mut out = [0; 1500];
    let mut last = 0;
    while row(&a, 0).state != State::Closed {
        now += 1_000;
        assert!(now < 100_000, "the keep-alives go on");
        if let Some((n, _)) = pull(&mut a, &mut out, now) {
            last = flags_of(&out[..n]);
        }
    }
    let left = row(&a, 0);
    assert_ne!(left.generation, 0);
    assert_eq!(left.close, CloseReport::Aborted);
    assert_ne!(
        last & F_RST,
        0,
        "the pull that closed the row sent no reset"
    );
}
