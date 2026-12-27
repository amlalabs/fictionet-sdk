//! When the timestamp check refuses a segment and when its answer goes, and
//! what is sent again after the path got smaller, by the rules of
//! `PawsAndRetry`
//! (`crates/layers/tcp/verification/acceptance/LayerTcpAcceptance/PawsAndRetry.lean`).

use super::call_answers::Tally;
use crate::common::two_hosts::{World, address};
use crate::common::{
    A_TO_B, B_TO_A, F_ACK, F_FIN, F_RST, Host, Opens, Opts, ack_of, bare, drain, fix, flags_of,
    header_len, icmp_error, pair, pure_ack, row_receive, row_send, row_set, seq_of, settle,
    text_at, text_len, with_ack,
};
use fictionet_core::Address;
use fictionet_core::layer::Layer as _;
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpSetting, TcpState,
};
use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ends, NO_RESET, RESETS, Run, Syns, Tcp, flight_runs_for, layout,
    runs_for,
};

/// 24 days (RFC 7323 section 5.5).
const IDLE: u64 = 24 * 24 * 60 * 60 * 1000;
/// The pace of answers to empty segments (`rfc/tcp/DEVIATIONS.md`, "Answers
/// to unacceptable segments are paced per connection").
const PACE: u64 = 500;

fn below(draw: &mut u64, n: u64) -> u64 {
    *draw ^= *draw << 13;
    *draw ^= *draw >> 7;
    *draw ^= *draw << 17;
    *draw % n
}

/// Where `TSval` of the segment is.
fn stamp_at(seg: &[u8]) -> usize {
    let mut i = 20;
    while i < header_len(seg) {
        match seg[i] {
            1 => i += 1,
            8 => return i + 2,
            _ => i += seg[i + 1] as usize,
        }
    }
    panic!("a segment without Timestamps")
}

/// `s < t` on 32 bits (RFC 7323 section 5.2): 0 < t - s < 2^31.
const fn older(s: u32, t: u32) -> bool {
    let ahead = t.wrapping_sub(s);
    ahead > 0 && ahead < 1 << 31
}

/// What the receiver must remember (RFC 7323 section 4.3).
struct Model {
    recent: u32,
    recorded: u64,
    last_ack: u32,
    next: u32,
    /// The last answer the pace counts.
    paced: Option<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// One octet at RCV.NXT.
    Octet,
    /// No octet, at RCV.NXT.
    Empty,
    /// No octet, one before RCV.NXT.
    EmptyBefore,
    /// One octet past the window.
    Outside,
}

/// The host takes one segment; whether it did what the RFC says.
fn arrival(host: &mut Host, m: &mut Model, like: &[u8], now: u64, draw: &mut u64, n: &mut Tally) {
    let kind =
        [Kind::Octet, Kind::Empty, Kind::EmptyBefore, Kind::Outside][below(draw, 4) as usize];
    let ahead = [
        0,
        1,
        700,
        u32::MAX,
        0u32.wrapping_sub(700),
        1 << 31,
        (1 << 31) + 1,
        (1 << 31) - 1,
    ][below(draw, 8) as usize];
    let value = m.recent.wrapping_add(ahead);
    let (seq, text): (u32, &[u8]) = match kind {
        Kind::Octet => (m.next, &[7]),
        Kind::Empty => (m.next, &[]),
        Kind::EmptyBefore => (m.next.wrapping_sub(1), &[]),
        Kind::Outside => (m.next.wrapping_add(1 << 20), &[7]),
    };
    let mut seg = text_at(&B_TO_A, like, seq, text);
    let at = stamp_at(&seg);
    seg[at..at + 4].copy_from_slice(&value.to_be_bytes());
    fix(&B_TO_A, &mut seg);

    let old = older(value, m.recent);
    let refused = old && now - m.recorded <= IDLE;
    let outside = matches!(kind, Kind::EmptyBefore | Kind::Outside);
    let _ = host.take(&B_TO_A, &seg, Syns::Taken, now);
    let sent = drain(host, now);
    let unread = host.row_unread(0);
    let took = !refused && kind == Kind::Octet;
    assert_eq!(unread, usize::from(took), "{kind:?} {ahead:#x} at {now}");
    if refused || outside {
        let held = text.is_empty() && m.paced.is_some_and(|t| now - t < PACE);
        if text.is_empty() && !held {
            m.paced = Some(now);
        }
        assert_eq!(
            sent.len(),
            usize::from(!held),
            "{kind:?} {ahead:#x} at {now}, paced {:?}",
            m.paced
        );
        for s in &sent {
            assert_eq!((flags_of(s), ack_of(s), text_len(s)), (F_ACK, m.next, 0));
        }
        let why = if refused {
            "refused by its timestamp"
        } else {
            "outside the window"
        };
        let answer = if held { "paced" } else { "answered at once" };
        *n.entry(format!("{why}, {kind:?}: {answer}")).or_default() += 1;
    } else {
        // 2^31 ahead is neither older nor newer.
        let newer = value.wrapping_sub(m.recent) < 1 << 31;
        if !older(m.last_ack, seq) && (newer || now - m.recorded > IDLE) {
            m.recent = value;
            m.recorded = now;
        }
        if took {
            m.next = m.next.wrapping_add(1);
            row_receive(host, 0, 1).expect("the octet is ready");
        }
        let when = if old { "taken after 24 days" } else { "taken" };
        *n.entry(format!("{when}, {kind:?}")).or_default() += 1;
    }
    for s in sent.iter().chain(&drain(host, now)) {
        m.last_ack = ack_of(s);
    }
}

/// The host takes one octet with the timestamp `value`; whether it kept it.
fn octet(host: &mut Host, model: &Model, like: &[u8], value: u32, now: u64) -> bool {
    let mut seg = text_at(&B_TO_A, like, model.next, &[7]);
    let at = stamp_at(&seg);
    seg[at..at + 4].copy_from_slice(&value.to_be_bytes());
    fix(&B_TO_A, &mut seg);
    let _ = host.take(&B_TO_A, &seg, Syns::Taken, now);
    host.row_unread(0) == 1
}

const ARMS: [&str; 14] = [
    "put off below",
    "ended first",
    "refused by its timestamp, Octet: answered at once",
    "refused by its timestamp, Empty: answered at once",
    "refused by its timestamp, Empty: paced",
    "refused by its timestamp, EmptyBefore: answered at once",
    "refused by its timestamp, EmptyBefore: paced",
    "refused by its timestamp, Outside: answered at once",
    "outside the window, EmptyBefore: answered at once",
    "outside the window, EmptyBefore: paced",
    "outside the window, Outside: answered at once",
    "taken, Octet",
    "taken after 24 days, Octet",
    "a reset is not checked",
];

#[test]
fn an_old_timestamp_is_refused_and_answered() {
    let mut tally = Tally::new();
    for seed in 1..=300u64 {
        let mut draw = seed * 0x9e37_79b9 + 1;
        let opts = Opts {
            ts: true,
            ..Opts::PLAIN
        };
        let (mut a, mut b) = pair(opts, seed as u32);
        let mut now = 1;
        assert_eq!(row_send(&mut b, 0, &[1]), Ok(1));
        let like = drain(&mut b, now).remove(0);
        let _ = a.take(&B_TO_A, &like, Syns::Taken, now);
        row_receive(&mut a, 0, 1).expect("the first octet");
        now += 300;
        let acked = drain(&mut a, now);
        let at = stamp_at(&like);
        let next = seq_of(&like).wrapping_add(1);
        assert_eq!(acked.last().map(|s| ack_of(s)), Some(next));
        let mut model = Model {
            recent: u32::from_be_bytes([like[at], like[at + 1], like[at + 2], like[at + 3]]),
            recorded: 1,
            last_ack: next,
            next,
            paced: None,
        };
        for _ in 0..400 {
            now += [0, 1, 40, 499, 500, 1_000, IDLE - 1, IDLE, IDLE + 1][match below(&mut draw, 12)
            {
                k @ 0..=8 => k as usize,
                k => k as usize - 9,
            }];
            for s in drain(&mut a, now) {
                model.last_ack = ack_of(&s);
            }
            arrival(&mut a, &mut model, &like, now, &mut draw, &mut tally);
        }
        // TS.Recent counts again, and the layer below puts one answer off.
        now += PACE;
        let newer = model.recent.wrapping_add(1);
        assert!(octet(&mut a, &model, &like, newer, now));
        row_receive(&mut a, 0, 1).expect("the octet is ready");
        model.next = model.next.wrapping_add(1);
        assert!(!drain(&mut a, now + 300).is_empty(), "its ACK");
        now += 300;
        assert!(!octet(&mut a, &model, &like, model.recent, now));
        let _ = a.prepare(now).expect("the answer");
        a.deferred(now);
        assert_eq!(drain(&mut a, now + 1).len(), 1, "the answer put off");
        *tally.entry("put off below".to_owned()).or_default() += 1;
        // A reset ends the connection before the next one goes.
        assert!(!octet(&mut a, &model, &like, model.recent, now + 2));
        let mut reset = text_at(&B_TO_A, &like, model.next, &[]);
        reset[13] = F_RST | F_ACK;
        reset[at..at + 4].copy_from_slice(&model.recent.wrapping_sub(1).to_be_bytes());
        fix(&B_TO_A, &mut reset);
        let _ = a.take(&B_TO_A, &reset, Syns::Taken, now);
        assert_eq!(a.row_state(0), None, "a reset with an old timestamp");
        assert_eq!(drain(&mut a, now + 3).len(), 0, "an answer after the end");
        *tally.entry("ended first".to_owned()).or_default() += 1;
        *tally
            .entry("a reset is not checked".to_owned())
            .or_default() += 1;
    }
    for (what, count) in &tally {
        println!("{count:>8} {what}");
    }
    for arm in ARMS {
        assert!(tally.contains_key(arm), "no run reached {arm:?}");
    }
}

/// With the delayed ACK on, the ACK of an octet taken waits 200 ms; that of a
/// segment the timestamp check refused goes at once, also while one waits.
#[test]
fn a_refused_segment_is_answered_without_the_delay() {
    let opts = Opts {
        ts: true,
        ..Opts::PLAIN
    };
    let (mut a, mut b) = pair(opts, 7);
    row_set(&mut a, 0, TcpSetting::AckDelayMs(200));
    assert_eq!(row_send(&mut b, 0, &[1]), Ok(1));
    let like = drain(&mut b, 1).remove(0);
    let at = stamp_at(&like);
    let recent = u32::from_be_bytes([like[at], like[at + 1], like[at + 2], like[at + 3]]);
    let first = seq_of(&like);
    let segment = |octet: u32, value: u32, text: &[u8]| {
        let mut seg = text_at(&B_TO_A, &like, first.wrapping_add(octet), text);
        seg[at..at + 4].copy_from_slice(&value.to_be_bytes());
        fix(&B_TO_A, &mut seg);
        seg
    };
    let old = recent.wrapping_sub(1);
    // An octet taken.
    let mut now = 1_000;
    let _ = a.take(&B_TO_A, &segment(0, recent, &[1]), Syns::Taken, now);
    assert_eq!(a.row_unread(0), 1);
    for ms in [0, 1, 199] {
        assert_eq!(drain(&mut a, now + ms).len(), 0, "the ACK waits, {ms} ms");
    }
    now += 200;
    let acks = drain(&mut a, now);
    assert_eq!(acks.len(), 1, "the ACK after the delay");
    assert_eq!(ack_of(&acks[0]), first.wrapping_add(1));
    // An old segment, with an octet and without one.
    for text in [&[2][..], &[]] {
        now += 1_000;
        let _ = a.take(&B_TO_A, &segment(1, old, text), Syns::Taken, now);
        let acks = drain(&mut a, now);
        assert_eq!(acks.len(), 1, "the answer goes at once");
        assert_eq!(ack_of(&acks[0]), first.wrapping_add(1));
        assert_eq!(a.row_unread(0), 1, "the old octet was dropped");
    }
    // An old segment while the ACK of an octet taken waits.
    now += 1_000;
    let _ = a.take(&B_TO_A, &segment(1, recent, &[2]), Syns::Taken, now);
    assert_eq!(drain(&mut a, now).len(), 0, "the ACK waits");
    let _ = a.take(&B_TO_A, &segment(2, old, &[3]), Syns::Taken, now);
    let acks = drain(&mut a, now);
    assert_eq!(acks.len(), 1, "one ACK for both, at once");
    assert_eq!(ack_of(&acks[0]), first.wrapping_add(2));
}

/// A host with the memory for a path retry, as the stack makes its rows.
fn host(seed: u32) -> Host {
    // So few that the window field is not scaled.
    let bytes = 32_768;
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let runs = |n: usize| vec![Run::EMPTY; n];
    let row = Conn::closed_with_flight(
        vec![0; need.receive_bytes],
        vec![0; need.send_bytes],
        runs(need.early),
        runs(need.runs),
        runs(flight_runs_for(bytes)),
    );
    let arenas = Arenas {
        rows: vec![row],
        owed: vec![NO_RESET; need.owed],
    };
    Tcp::new(&config, arenas, [seed as u8; 32]).expect("the arenas fit the layout")
}

/// Two such hosts with a connection from the first to the second.
fn opened() -> (Host, Host) {
    let (mut a, mut b) = (host(1), host(2));
    let _ = b.listen(0, 80, Bound::Any).expect("a free place");
    let ends = Ends {
        network: A_TO_B,
        local_port: 10_000,
        remote_port: 80,
    };
    let _ = a.connect(0, ends, 1).expect("a free place");
    settle(&mut a, &mut b, 1);
    (a, b)
}

/// The path gets smaller under `flight` full segments. Each octet that was in
/// a segment too large goes again once, in segments that fit, though no
/// timer ran out; the peer acknowledges `acks` of the first ones on the way.
fn path_cut(flight: usize, window: u16, n: &mut Tally) {
    let (mut a, b) = opened();
    let _ = row_send(&mut a, 0, &vec![5; 1460 * flight]);
    let first = drain(&mut a, 1);
    let from = seq_of(&first[0]);
    let octets: usize = first.iter().map(|s| text_len(s)).sum();
    let mut now = 2;
    if window > 0 {
        // The peer acknowledges nothing and lets less in than is on the way.
        let less = pure_ack(&B_TO_A, &b, 0, window, F_ACK);
        let less = with_ack(&B_TO_A, &less, from);
        let _ = a.take(&B_TO_A, &less, Syns::Taken, now);
        assert_eq!(drain(&mut a, now), Vec::<Vec<u8>>::new());
    }
    let mut message = IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0; 4],
    };
    message.rest[2..].copy_from_slice(&576u16.to_be_bytes());
    let _ = icmp_error(&mut a, 0, message, from);
    let mut again = vec![0u32; octets];
    let mut at_once = 0;
    let mut round = 0;
    loop {
        let sent = drain(&mut a, now);
        for s in &sent {
            assert!(s.len() + 20 <= 576, "larger than the path");
            let start = seq_of(s).wrapping_sub(from) as usize;
            let past = window > 0 && round == 0 && start + text_len(s) > usize::from(window);
            assert!(!past, "past the peer's window");
            // Past the first flight come new octets.
            for k in start..(start + text_len(s)).min(octets) {
                assert_eq!(again.get(k), Some(&0), "an octet went twice, or is new");
                again[k] = 1;
            }
        }
        if round == 0 {
            at_once = sent.len();
        }
        *n.entry(
            if round == 0 {
                "sent at once"
            } else {
                "sent after an ACK"
            }
            .to_owned(),
        )
        .or_default() += sent.len() as u64;
        let Some(end) = again.iter().position(|k| *k == 0).filter(|_| round < 100) else {
            break;
        };
        // The peer acknowledges what it has, 20 ms later: no timer is over.
        now += 20;
        round += 1;
        let like = bare(&B_TO_A, &pure_ack(&B_TO_A, &b, 0, 65_535, F_ACK));
        let ack = with_ack(&B_TO_A, &like, from.wrapping_add(end as u32));
        let _ = a.take(&B_TO_A, &ack, Syns::Taken, now);
    }
    assert!(again.iter().all(|k| *k == 1), "an octet was not sent again");
    println!("{flight} segments, window {window}: {at_once} sent again before any ACK");
    if at_once > 1 {
        *n.entry("more than one before an ACK".to_owned())
            .or_default() += 1;
    }
}

#[test]
fn a_smaller_path_sends_again_what_was_too_large() {
    let mut n = Tally::new();
    for flight in [2, 4, 10] {
        for window in [0, 600, 3000] {
            path_cut(flight, window, &mut n);
        }
    }
    for (what, count) in &n {
        println!("{count:>8} {what}");
    }
    for arm in ["sent at once", "sent after an ACK"] {
        assert!(n.get(arm).is_some_and(|k| *k > 0), "no run reached {arm:?}");
    }
}

/// The host 1 in TIME-WAIT after a connection with Timestamps, the peer's SYN
/// as it went, and the acknowledgment of the peer's FIN.
fn time_wait() -> (World, Vec<u8>, u32) {
    let mut w = World::new(1);
    let calls = [
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(address(0)),
            local_port: 1000,
            remote_address: Address::v4(address(1)),
            remote_port: 80,
        },
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ];
    let names = [0, 1].map(|h| {
        let TcpHostAnswer::Named(name) = w.call(h, calls[h]) else {
            panic!("the OPEN is taken")
        };
        let setting = TcpSetting::Timestamps(true);
        let set = TcpHostCall::Set { name, setting };
        assert_eq!(w.call(h, set), TcpHostAnswer::Taken);
        name
    });
    let syn = w.send_one(0).expect("the SYN");
    let _ = w.arrive(1, &syn);
    let talk = |w: &mut World| {
        while let Some((h, s)) = (0..2).find_map(|h| w.send_one(h).map(|s| (h, s))) {
            let _ = w.arrive(1 - h, &s);
        }
    };
    talk(&mut w);
    w.now += 1000;
    for h in [1, 0] {
        let close = TcpHostCall::Close { name: names[h] };
        assert_eq!(w.call(h, close), TcpHostAnswer::Taken);
        talk(&mut w);
    }
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::TimeWait));
    w.now += 1000;
    let last = w.sent[1].clone().expect("the ACK of the FIN");
    (w, syn, ack_of(&last))
}

/// RFC 6191 section 2: an old SYN in TIME-WAIT is dropped without a word,
/// wherever its sequence number is. Any other old segment gets its ACK.
#[test]
fn an_old_syn_in_time_wait_gets_no_answer() {
    for past in [0, 1, 100_000] {
        for set in [0, F_ACK, F_FIN] {
            let (mut w, mut old, next) = time_wait();
            old[4..8].copy_from_slice(&next.wrapping_add(past).to_be_bytes());
            old[13] |= set;
            fix(&A_TO_B, &mut old);
            let _ = w.arrive(1, &old);
            let mut answers = Vec::new();
            for _ in 0..10 {
                answers.extend(w.send_one(1));
                w.now += 100;
            }
            assert_eq!(answers.len(), usize::from(set != 0), "flags {set}, {past}");
            for s in answers {
                assert_eq!((flags_of(&s), ack_of(&s)), (F_ACK, next));
            }
            assert_eq!(w.hosts[1].row_state(0), Some(TcpState::TimeWait));
        }
    }
}
