//! Witness for `RowEmitMinimalStep.hka`'s third conjunct: a keep-alive goes
//! only once the RTO has passed since the last unanswered keep-alive
//! (`lastKeepAliveTime + rto <= now`, RFC 9293 section 3.8.4 as the spec
//! states it). Turning keep-alives off and on again (`set_keep_alive`, the
//! user's SETTING call, MUST-24) restarts the native idle clock with no probe
//! outstanding (`keep_alive_from := now`, `probes_unanswered := 0`, alive.rs),
//! while the spec's `lastKeepAliveTime` still names the earlier keep-alive
//! (it resets only on a processed arrival). The next keep-alive then goes one
//! interval after the SETTING call, well inside the RTO of the first one.
//! Fixed: only `heard()` clears the count, so the
//! toggle keeps it and the RTO wait.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Ends, KeepAlive, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const FAR: u64 = u64::MAX;

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const UP: Network = Network::V4 {
    source: A,
    destination: B,
};
const DOWN: Network = Network::V4 {
    source: B,
    destination: A,
};

fn made() -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 8192,
        send_bytes: 8192,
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
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        [7; 32],
    )
    .expect("the arenas fit the layout")
}

fn from_peer(seq: u32, ack: u32, flags: u8, window: u16) -> Vec<u8> {
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let hlen = segment::header_len(&DOWN, &out, 0, 0).expect("header fits");
    let mut buf = vec![0u8; hlen];
    assert!(segment::write(&DOWN, &out, &[], hlen, &mut buf));
    buf
}

fn from_peer_text(seq: u32, ack: u32, flags: u8, window: u16, text: &[u8]) -> Vec<u8> {
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let hlen = segment::header_len(&DOWN, &out, 0, text.len()).expect("header fits");
    let mut buf = vec![0u8; hlen + text.len()];
    buf[hlen..].copy_from_slice(text);
    assert!(segment::write(&DOWN, &out, &[], hlen, &mut buf));
    buf
}

/// One segment the host sent: (time, sequence number, text length).
fn pulled(a: &mut Host, now: u64, out: &mut [u8]) -> Vec<(u64, u32, usize)> {
    let mut sent = Vec::new();
    while let Some((n, _)) = crate::common::pull(a, out, now) {
        let d = segment::decode(&UP, &out[..n]).expect("decodes");
        let text = n - 4 * usize::from(d.fields.data_offset);
        sent.push((now, d.fields.sequence, text));
    }
    sent
}

/// Keep-alives (SEG.SEQ = SND.NXT - 1, no text) the host sends from `from` to
/// `to`, ticking every millisecond; nothing arrives meanwhile.
fn keep_alives(a: &mut Host, from: u64, to: u64, out: &mut [u8]) -> Vec<u64> {
    let mut at = Vec::new();
    for now in from..=to {
        a.fire_timers(now);
        for (t, seq, text) in pulled(a, now, out) {
            let next = a.rows[0].incarnation.send.next as u32;
            if text == 0 && seq == next.wrapping_sub(1) {
                at.push(t);
            }
        }
    }
    at
}

fn opened() -> (Host, Vec<u8>) {
    let mut a = made();
    let ends = Ends {
        network: UP,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let mut out = vec![0u8; 70_000];
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).unwrap();
    let syn = segment::decode(&UP, &out[..n]).unwrap();
    let iss = syn.fields.sequence;
    let syn_ack = from_peer(1000, iss.wrapping_add(1), 0x12, 65535);
    let _ = a.take(&DOWN, &syn_ack, Syns::Taken, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    // The ACK of the SYN,ACK goes now.
    let _ = pulled(&mut a, 1, &mut out);
    (a, out)
}

/// Control: with keep-alives left on, the second unanswered keep-alive waits
/// for the RTO after the first (`arm_idle`: max(from + interval, from + RTO)).
#[test]
fn unanswered_keep_alives_are_an_rto_apart() {
    let (mut a, mut out) = opened();
    a.rows[0].set_keep_alive(5);
    a.rows[0].set_keep_alive_intvl(5);
    let at = keep_alives(&mut a, 2, 4000, &mut out);
    assert!(at.len() >= 2, "{at:?}");
    assert!(at[1] - at[0] >= 1000, "{at:?}");
}

/// Keep-alives off and on again between two unanswered keep-alives: the
/// probe stays unanswered (no arrival), so the next keep-alive still waits
/// the RTO (>= 1000 ms, RFC 6298 section 2.4) after the first, as the spec's
/// `lastKeepAliveTime + rto <= now` asks.
#[test]
fn keep_alive_toggle_sends_the_next_within_the_rto() {
    let (mut a, mut out) = opened();
    a.rows[0].set_keep_alive(5);
    let first = keep_alives(&mut a, 2, 50, &mut out);
    assert_eq!(first.len(), 1, "{first:?}");
    let t0 = first[0];
    a.rows[0].set_keep_alive(FAR);
    a.rows[0].set_keep_alive(5);
    let second = keep_alives(&mut a, 51, 3000, &mut out);
    assert!(!second.is_empty(), "a keep-alive follows the SETTING call");
    assert!(second[0] - t0 >= 1000, "first {t0}, second {}", second[0]);
}

/// A segment heard while keep-alives are off still answers the keep-alive
/// sent before them (MUST-26; the spec's `lastKeepAliveTime` is cleared by
/// every processed arrival): once keep-alives are on again, the next one
/// waits only the interval from the SETTING call, not the RTO after the
/// answered one.
#[test]
fn keep_alive_answered_while_off_waits_only_the_interval() {
    let (mut a, mut out) = opened();
    a.rows[0].set_keep_alive(5);
    let first = keep_alives(&mut a, 2, 50, &mut out);
    assert_eq!(first.len(), 1, "{first:?}");
    let t0 = first[0];
    a.rows[0].set_keep_alive(FAR);
    let iss = a.rows[0].incarnation.send.iss as u32;
    let ack = from_peer(1001, iss.wrapping_add(1), 0x10, 65535);
    a.fire_timers(60);
    let _ = a.take(&DOWN, &ack, Syns::Taken, 60);
    assert_eq!(
        a.rows[0].incarnation.last_keep_alive, FAR,
        "the answer is heard"
    );
    a.fire_timers(61);
    a.rows[0].set_keep_alive(5);
    let second = keep_alives(&mut a, 61, 3000, &mut out);
    assert!(!second.is_empty(), "a keep-alive follows the SETTING call");
    assert!(
        second[0] < t0 + 1000,
        "first {t0}, second {}: it waits the interval, not the RTO",
        second[0]
    );
}

/// The same with the answer carrying text: an in-order segment on an
/// ESTABLISHED row with keep-alives off takes the header-predicted path
/// (`arrive_open`), which must answer the keep-alive sent before as the
/// general path does.
#[test]
fn keep_alive_answered_by_text_while_off_waits_only_the_interval() {
    let (mut a, mut out) = opened();
    a.rows[0].set_keep_alive(5);
    let first = keep_alives(&mut a, 2, 50, &mut out);
    assert_eq!(first.len(), 1, "{first:?}");
    let t0 = first[0];
    a.rows[0].set_keep_alive(FAR);
    let iss = a.rows[0].incarnation.send.iss as u32;
    let text = from_peer_text(1001, iss.wrapping_add(1), 0x10, 65535, b"ping");
    a.fire_timers(60);
    let _ = a.take(&DOWN, &text, Syns::Taken, 60);
    assert_eq!(
        a.rows[0].incarnation.recv.next as u32, 1005,
        "the text is taken"
    );
    assert_eq!(
        a.rows[0].incarnation.last_keep_alive, FAR,
        "the answer is heard"
    );
    let _ = pulled(&mut a, 60, &mut out);
    a.fire_timers(61);
    a.rows[0].set_keep_alive(5);
    let second = keep_alives(&mut a, 61, 3000, &mut out);
    assert!(!second.is_empty(), "a keep-alive follows the SETTING call");
    assert!(
        second[0] < t0 + 1000,
        "first {t0}, second {}: it waits the interval, not the RTO",
        second[0]
    );
}

/// A keep-alive owed (`keep_alive_owed = Owed`) when a deferred first
/// segment's retry backs off the RTO (`backoff_waiting_first`). The
/// scenario: a keep-alive goes; the user sends data, the layer below defers
/// it (retry one RTO later); the peer closes its window (persist not yet
/// due), and that segment answers the keep-alive (MUST-26: a segment was
/// received); the next keep-alive falls due and is owed while the host
/// does not pull; the deferred retry then doubles the RTO, and the
/// planner, with the window closed, picks the keep-alive. It goes no
/// sooner than the interval after the segment heard.
#[test]
fn owed_keep_alive_waits_for_the_backed_off_rto() {
    let (mut a, mut out) = opened();
    a.rows[0].set_keep_alive(5);
    let first = keep_alives(&mut a, 2, 9, &mut out);
    assert_eq!(first.len(), 1, "{first:?}");
    let t0 = first[0];
    // The user's data goes to the layer below, which answers Later.
    a.fire_timers(10);
    assert_eq!(
        crate::common::row_send(&mut a, 0, &[0x5a; 100]).unwrap(),
        100
    );
    assert!(
        crate::common::prepare(&mut a, 10).is_some(),
        "the data segment is chosen"
    );
    a.deferred_chosen(10);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.send.max, row.send.una, "the first segment waits");
    assert!(row.timers.retransmit < FAR, "its retry is armed");
    // The peer closes its window; the probe count restarts, and the last
    // keep-alive is answered.
    let iss = a.rows[0].incarnation.send.iss as u32;
    let zero = from_peer(1001, iss.wrapping_add(1), 0x10, 0);
    let _ = a.take(&DOWN, &zero, Syns::Taken, 11);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    // No pulls until the deferred retry: the keep-alive falls due meanwhile.
    let retry = a.rows[0].incarnation.timers.retransmit;
    let rto_before = a.rows[0].rto_ms();
    for now in 12..retry {
        a.fire_timers(now);
    }
    a.fire_timers(retry);
    let rto = a.rows[0].rto_ms();
    assert!(rto > rto_before, "the retry backed off the RTO");
    let mut after = Vec::new();
    for now in retry..=t0 + 3 * rto {
        a.fire_timers(now);
        for (t, seq, text) in pulled(&mut a, now, &mut out) {
            let next = a.rows[0].incarnation.send.next as u32;
            if text == 0 && seq == next.wrapping_sub(1) {
                after.push(t);
            }
        }
        if !after.is_empty() {
            break;
        }
    }
    assert!(!after.is_empty(), "a keep-alive follows");
    assert!(after[0] > t0, "last keep-alive {t0}, next {}", after[0]);
    assert!(
        after[0] >= 11 + 5,
        "heard at 11, interval 5, next {}",
        after[0]
    );
    assert_eq!(a.rows[0].incarnation.last_keep_alive, after[0]);
}

/// The same backoff with no keep-alive sent before (no RTO to wait for): the
/// owed keep-alive is still due under the backed-off RTO, so it stays owed,
/// and the tick leaves no timer already reached (`wake > now`).
#[test]
fn owed_keep_alive_still_due_after_the_backoff_stays_owed() {
    let (mut a, mut out) = opened();
    a.fire_timers(10);
    assert_eq!(
        crate::common::row_send(&mut a, 0, &[0x5a; 100]).unwrap(),
        100
    );
    assert!(
        crate::common::prepare(&mut a, 10).is_some(),
        "the data segment is chosen"
    );
    a.deferred_chosen(10);
    let iss = a.rows[0].incarnation.send.iss as u32;
    let zero = from_peer(1001, iss.wrapping_add(1), 0x10, 0);
    let _ = a.take(&DOWN, &zero, Syns::Taken, 11);
    a.rows[0].set_keep_alive(5);
    let retry = a.rows[0].incarnation.timers.retransmit;
    for now in 12..retry {
        a.fire_timers(now);
    }
    assert_eq!(a.rows[0].incarnation.keep_alive_owed, KeepAlive::Owed);
    let rto_before = a.rows[0].rto_ms();
    a.fire_timers(retry);
    assert!(
        a.rows[0].rto_ms() > rto_before,
        "the retry backed off the RTO"
    );
    assert_eq!(a.rows[0].incarnation.keep_alive_owed, KeepAlive::Owed);
    assert!(
        a.rows[0].incarnation.timers.wake > retry,
        "wake {} at {retry}",
        a.rows[0].incarnation.timers.wake
    );
    let sent = pulled(&mut a, retry, &mut out);
    let next = a.rows[0].incarnation.send.next as u32;
    assert!(
        sent.iter()
            .any(|&(_, seq, text)| text == 0 && seq == next.wrapping_sub(1)),
        "{sent:?}"
    );
}
