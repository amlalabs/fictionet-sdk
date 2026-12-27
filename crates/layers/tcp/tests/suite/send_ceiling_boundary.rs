//! The send ceiling of a row emit: every segment
//! that moves SND.MAX ends at most `2^30 + 2` past SND.UNA, at the largest
//! send window there is (65535 * 2^14, RFC 7323 section 2.3), with a
//! zero-window probe (RFC 9293 section 3.8.6.1) and the FIN.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp, layout,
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

/// 65535 * 2^14: the largest window a peer can offer.
const CAP: u64 = 65535 << 14;
/// The bound `emitStep_send_ceiling` states: `end1 - SND.UNA <= 2^30 + 2`.
const CEILING: u64 = 1_073_741_826;

fn made(send_bytes: usize) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 8192,
        send_bytes,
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

fn from_peer(seq: u32, ack: u32, flags: u8, window: u16, options: Summary) -> Vec<u8> {
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options,
    };
    let hlen = segment::header_len(&DOWN, &out, 0, 0).expect("header fits");
    let mut buf = vec![0u8; hlen];
    assert!(segment::write(&DOWN, &out, &[], hlen, &mut buf));
    buf
}

/// One segment the host sent: sequence, text, FIN.
#[derive(Clone, Copy, Debug)]
struct Sent {
    seq: u32,
    text: u32,
    fin: bool,
}

impl Sent {
    fn end(self) -> u32 {
        self.seq
            .wrapping_add(self.text)
            .wrapping_add(u32::from(self.fin))
    }
}

/// Pulls until nothing goes; checks the ceiling on each segment that moves
/// SND.MAX, against SND.UNA before it.
fn drain(a: &mut Host, now: u64, out: &mut [u8]) -> Vec<Sent> {
    let mut sent = Vec::new();
    loop {
        let una = a.rows[0].incarnation.send.una;
        let max = a.rows[0].incarnation.send.max;
        let Some((n, _)) = crate::common::pull(a, out, now) else {
            break;
        };
        let d = segment::decode(&UP, &out[..n]).expect("decodes");
        let text = (n - 4 * usize::from(d.fields.data_offset)) as u32;
        let s = Sent {
            seq: d.fields.sequence,
            text,
            fin: d.fields.flags & 0x01 != 0,
        };
        let end1 = una + u64::from(s.end().wrapping_sub(una as u32));
        if end1 > max {
            assert!(
                end1 - una <= CEILING,
                "{s:?} ends {} past SND.UNA",
                end1 - una
            );
        }
        sent.push(s);
    }
    sent
}

/// Opens with window scale 14 on both sides and Nagle off;
/// returns the host and the peer's next sequence number.
fn opened(send_bytes: usize) -> (Host, u32, Vec<u8>) {
    let mut a = made(send_bytes);
    let ends = Ends {
        network: UP,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let mut out = vec![0u8; 70_000];
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).unwrap();
    let syn = segment::decode(&UP, &out[..n]).unwrap();
    assert!(
        syn.options.window_scale.is_some(),
        "our SYN offers window scaling"
    );
    let iss = syn.fields.sequence;
    let peer_isn: u32 = 1000;
    let mut o = Summary::absent();
    o.window_scale = Some(14);
    o.mss = Some(65495);
    let syn_ack = from_peer(peer_isn, iss.wrapping_add(1), 0x12, 65535, o);
    let _ = a.take(&DOWN, &syn_ack, Syns::Taken, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.send_shift, 14);
    // Nagle off (RFC 9293 section 3.7.4 lets the user turn it off), so the
    // last short segment of the window goes at once.
    a.rows[0].set_nagle(false);
    (a, peer_isn + 1, out)
}

/// Slow start until cwnd covers the whole window, acknowledging every
/// segment; SND.UNA = SND.MAX at the end.
fn grow_cwnd(a: &mut Host, peer: u32, out: &mut [u8], now: &mut u64) {
    let chunk = vec![5u8; 1 << 24];
    while a.rows[0].incarnation.congestion.cwnd < CAP {
        let _ = crate::common::row_send(a, 0, &chunk);
        *now += 1;
        let sent = drain(a, *now, out);
        assert!(!sent.is_empty());
        for s in sent {
            let ack = from_peer(peer, s.end(), ACK, 65535, Summary::absent());
            let _ = a.take(&DOWN, &ack, Syns::Taken, *now);
        }
    }
    // Acknowledge whatever is left, so nothing is outstanding or queued.
    loop {
        *now += 1;
        let sent = drain(a, *now, out);
        let max = a.rows[0].incarnation.send.max as u32;
        let ack = from_peer(peer, max, ACK, 65535, Summary::absent());
        let _ = a.take(&DOWN, &ack, Syns::Taken, *now);
        if sent.is_empty() && a.rows[0].send_buffer.len == 0 {
            break;
        }
    }
    let r = &a.rows[0].incarnation;
    assert_eq!(r.send.una, r.send.max);
    assert_eq!(r.send.window, CAP);
}

/// The window is the largest there is and the queue fills it exactly: the
/// text ends at SND.UNA + 65535 * 2^14, and the FIN, which would lie one past
/// the window, waits. The ACK of the text opens a place and it goes.
#[test]
fn fin_after_the_largest_window_stays_under_the_ceiling() {
    let (mut a, peer, mut out) = opened(CAP as usize);
    let mut now = 1;
    grow_cwnd(&mut a, peer, &mut out, &mut now);
    let una = a.rows[0].incarnation.send.una;
    let data = vec![6u8; CAP as usize];
    assert_eq!(
        crate::common::row_send(&mut a, 0, &data).unwrap(),
        CAP as usize
    );
    a.rows[0].close().unwrap();
    now += 1;
    let sent = drain(&mut a, now, &mut out);
    assert!(!sent.iter().any(|s| s.fin), "the window has no place left");
    let max = a.rows[0].incarnation.send.max;
    assert_eq!(max - una, CAP);
    assert!(max - una <= CEILING);
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    let ack = from_peer(peer, max as u32, ACK, 65535, Summary::absent());
    let _ = a.take(&DOWN, &ack, Syns::Taken, now);
    let fin = drain(&mut a, now, &mut out);
    assert_eq!(fin.len(), 1);
    assert!(fin[0].fin);
    assert_eq!(fin[0].seq, max as u32);
}

/// The window is filled to the largest there is, then the peer closes it
/// without acknowledging anything: the FIN, at SND.MAX, lies past the zero
/// window and waits behind the text, whose retransmission timer runs.
#[test]
fn fin_past_a_closed_largest_window_stays_under_the_ceiling() {
    let (mut a, peer, mut out) = opened(CAP as usize);
    let mut now = 1;
    grow_cwnd(&mut a, peer, &mut out, &mut now);
    let una = a.rows[0].incarnation.send.una;
    let data = vec![6u8; CAP as usize];
    assert_eq!(
        crate::common::row_send(&mut a, 0, &data).unwrap(),
        CAP as usize
    );
    now += 1;
    let sent = drain(&mut a, now, &mut out);
    assert!(!sent.iter().any(|s| s.fin));
    assert_eq!(a.rows[0].incarnation.send.max - una, CAP);
    let zero = from_peer(peer, una as u32, ACK, 0, Summary::absent());
    let _ = a.take(&DOWN, &zero, Syns::Taken, now);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    a.rows[0].close().unwrap();
    assert!(drain(&mut a, now, &mut out).is_empty());
    let max = a.rows[0].incarnation.send.max;
    assert_eq!(max - una, CAP);
    assert!(a.rows[0].incarnation.timers.retransmit < u64::MAX / 2);
}

/// A zero window with one octet queued and nothing outstanding: the
/// persist timer sends it as a probe past the window (RFC 9293 section
/// 3.8.6.1). The FIN behind it waits, and is the next probe once the octet
/// is acknowledged and the window is still zero.
#[test]
fn probe_then_fin_into_a_zero_window_stays_under_the_ceiling() {
    let (mut a, peer, mut out) = opened(CAP as usize);
    let mut now = 1;
    grow_cwnd(&mut a, peer, &mut out, &mut now);
    let una = a.rows[0].incarnation.send.una;
    let zero = from_peer(peer, una as u32, ACK, 0, Summary::absent());
    let _ = a.take(&DOWN, &zero, Syns::Taken, now);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    assert_eq!(crate::common::row_send(&mut a, 0, &[6u8]).unwrap(), 1);
    a.rows[0].close().unwrap();
    now += 1;
    assert!(
        drain(&mut a, now, &mut out).is_empty(),
        "nothing fits a zero window"
    );
    let persist = a.rows[0].incarnation.timers.persist;
    assert!(persist < u64::MAX / 2);
    now = persist;
    let sent = drain(&mut a, now, &mut out);
    assert_eq!(sent[0].text, 1, "{sent:?}");
    assert_eq!(sent[0].seq, una as u32);
    assert_eq!(sent.len(), 1, "{sent:?}");
    let max = a.rows[0].incarnation.send.max;
    assert_eq!(max - una, 1);
    let taken = from_peer(peer, max as u32, ACK, 0, Summary::absent());
    now += 1;
    let _ = a.take(&DOWN, &taken, Syns::Taken, now);
    assert!(drain(&mut a, now, &mut out).is_empty(), "not yet");
    now = a.rows[0].incarnation.timers.persist;
    assert!(now < u64::MAX / 2);
    let sent = drain(&mut a, now, &mut out);
    assert_eq!(sent.len(), 1, "{sent:?}");
    assert!(sent[0].fin);
    assert_eq!(sent[0].seq, max as u32);
    assert_eq!(a.rows[0].incarnation.send.max - max, 1);
}

/// The window is filled to the largest there is with more queued, then the
/// peer closes it without acknowledging anything and stays silent: across
/// the retransmission and persist timers that follow (every probe position,
/// RFC 9293 section 3.8.6.1), SND.MAX never runs more than one octet past
/// SND.UNA + MAX.SND.WND, and the FIN after a close one more.
#[test]
fn probes_into_a_closed_largest_window_stay_one_octet_past_it() {
    let (mut a, peer, mut out) = opened(CAP as usize + 16);
    let mut now = 1;
    grow_cwnd(&mut a, peer, &mut out, &mut now);
    let una = a.rows[0].incarnation.send.una;
    let data = vec![6u8; CAP as usize + 16];
    assert_eq!(
        crate::common::row_send(&mut a, 0, &data).unwrap(),
        CAP as usize + 16
    );
    now += 1;
    let _ = drain(&mut a, now, &mut out);
    let filled = a.rows[0].incarnation.send.max - una;
    assert!(CAP - 65535 < filled && filled <= CAP, "{filled}");
    let zero = from_peer(peer, una as u32, ACK, 0, Summary::absent());
    let _ = a.take(&DOWN, &zero, Syns::Taken, now);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    let check = |a: &Host, extra: u64| {
        let r = &a.rows[0].incarnation;
        assert_eq!(r.send.una, una, "nothing is acknowledged");
        assert!(
            r.send.max - r.send.una <= r.send.max_window + extra,
            "SND.MAX - SND.UNA = {} past MAX.SND.WND {} + {extra}",
            r.send.max - r.send.una,
            r.send.max_window
        );
    };
    let mut probes_past_max = 0;
    for round in 0..12 {
        if round == 6 {
            a.rows[0].close().unwrap();
        }
        let r = &a.rows[0].incarnation;
        let wake = r.timers.retransmit.min(r.timers.persist);
        eprintln!(
            "round {round}: state {:?} max - una {} retransmit {} persist {} now {now}",
            r.state,
            r.send.max - r.send.una,
            r.timers.retransmit,
            r.timers.persist
        );
        if wake == fictionet_layer_tcp::FAR {
            break;
        }
        now = now.max(wake);
        let before = a.rows[0].incarnation.send.max;
        let _ = drain(&mut a, now, &mut out);
        if a.rows[0].incarnation.send.max > before {
            probes_past_max += 1;
        }
        check(&a, if round >= 6 { 2 } else { 1 });
    }
    eprintln!(
        "SND.MAX - SND.UNA = {}, MAX.SND.WND = {}, moves past SND.MAX = {probes_past_max}",
        a.rows[0].incarnation.send.max - una,
        a.rows[0].incarnation.send.max_window
    );
}
