//! Resource bounds a peer's segments must not get past, with Linux's
//! defaults where a limit is needed (plans/resource-bounds-20261128.md).
//! Each test failed before the change that bounds what it names.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Decoded, Network, Outgoing, Summary, Timestamps};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(connections: usize, bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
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

/// This host, B.
const B: u32 = 0x0a00_0002;
/// The peer.
const X: u32 = 0x0a00_0063;

const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_ACK: u8 = 0x10;

const fn to_b(source: u32) -> Network {
    Network::V4 {
        source,
        destination: B,
    }
}

const fn from_b(destination: u32) -> Network {
    Network::V4 {
        source: B,
        destination,
    }
}

const fn seg(sport: u16, dport: u16, seq: u32, ack: u32, flags: u8, options: Summary) -> Outgoing {
    Outgoing {
        source_port: sport,
        destination_port: dport,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    }
}

fn bytes_of(net: &Network, out: &Outgoing, payload: &[u8]) -> Vec<u8> {
    let header = segment::encode(net, out, payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(payload);
    v
}

/// Every segment B sends at `now`, with its text length.
fn drain(h: &mut Host, now: u64) -> Vec<(Decoded, usize)> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = h.pull(&mut out, now) {
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        let text = n - (d.fields.data_offset as usize) * 4;
        got.push((d, text));
        assert!(got.len() < 100_000, "B never stops sending");
    }
    got
}

/// B listening on port 80; X opens a connection to it from port 4000 with
/// `options` on its SYN. Answers B, X's next sequence number and B's.
fn established(options: Summary) -> (Host, u32, u32) {
    let mut b = made(1, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    let syn = bytes_of(&to_b(X), &seg(4000, 80, 1000, 0, F_SYN, options), &[]);
    let _ = b.take(&to_b(X), &syn, Syns::Taken, 0);
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    let iss = got[0].0.fields.sequence;
    let ack = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            1001,
            iss.wrapping_add(1),
            F_ACK,
            Summary::absent(),
        ),
        &[],
    );
    let _ = b.take(&to_b(X), &ack, Syns::Taken, 1);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    let _ = drain(&mut b, 1);
    (b, 1001, iss.wrapping_add(1))
}

/// T3: a peer's MSS option of 1 is raised to 48 (Linux `tcp_min_snd_mss`):
/// 4000 octets go in segments of 48 octets, not one octet each.
#[test]
fn peer_mss_of_one_is_raised_to_the_floor() {
    let options = Summary {
        mss: Some(1),
        ..Summary::absent()
    };
    let (mut b, xnext, bnext) = established(options);
    assert_eq!(b.rows[0].incarnation.agreed.send_mss, 48);
    b.rows[0].send(&[7u8; 4000]).unwrap();
    let mut segments = 0;
    let mut octets = 0;
    let mut acked = bnext;
    let mut t = 2;
    while octets < 4000 && t < 10_000 {
        for (d, text) in drain(&mut b, t) {
            if text > 0 {
                segments += 1;
                octets += text;
                assert!(text == 48 || octets == 4000, "a segment of {text} octets");
                acked = d.fields.sequence.wrapping_add(text as u32);
            }
        }
        let a = bytes_of(
            &to_b(X),
            &seg(4000, 80, xnext, acked, F_ACK, Summary::absent()),
            &[],
        );
        let _ = b.take(&to_b(X), &a, Syns::Taken, t);
        t += 1;
    }
    assert_eq!(octets, 4000);
    assert_eq!(segments, 4000_usize.div_ceil(48));
}

/// T3: the floor comes before the Timestamps option, as Linux's
/// `tcp_mtu_to_mss`: a SYN with MSS 12 and Timestamps to a listener that
/// offers them opens with 48 - 12 octets of text a segment, where it was
/// refused with a reset.
#[test]
fn peer_mss_of_twelve_with_timestamps_opens_at_the_floor() {
    let mut b = made(1, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(true);
    let options = Summary {
        mss: Some(12),
        timestamps: Some(Timestamps { value: 5, echo: 0 }),
        ..Summary::absent()
    };
    let syn = bytes_of(&to_b(X), &seg(4000, 80, 1000, 0, F_SYN, options), &[]);
    let _ = b.take(&to_b(X), &syn, Syns::Taken, 0);
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(
        got[0].0.fields.flags & (F_SYN | F_ACK | F_RST),
        F_SYN | F_ACK
    );
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(b.rows[0].incarnation.agreed.send_mss, 48 - 12);
}

/// Zero send room after a crossed handshake: B's active open crosses X's
/// SYN with MSS 5 and no Timestamps, and X's SYN,ACK then turns
/// Timestamps on. Before the floor this left a synchronized row with a send
/// MSS of 0 that could never send; with it the row keeps 48 - 12 octets a
/// segment and sends its text.
#[test]
fn crossed_handshake_keeps_send_room() {
    let mut b = made(1, 65536, 197);
    let ends = Ends {
        network: from_b(X),
        local_port: 19027,
        remote_port: 80,
    };
    b.connect(0, ends, 100).unwrap();
    b.rows[0].set_timestamps(true);
    let got = drain(&mut b, 100);
    assert_eq!(got.len(), 1);
    let syn = &got[0].0;
    assert_eq!(syn.fields.flags & (F_SYN | F_ACK), F_SYN);
    let offer = syn.options.timestamps.expect("B offers Timestamps");
    let iss = syn.fields.sequence;
    let crossing = Summary {
        mss: Some(5),
        ..Summary::absent()
    };
    let x_syn = bytes_of(&to_b(X), &seg(80, 19027, 7000, 0, F_SYN, crossing), &[]);
    let _ = b.take(&to_b(X), &x_syn, Syns::Taken, 110);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let _ = drain(&mut b, 110);
    let stamps = Summary {
        timestamps: Some(Timestamps {
            value: 20,
            echo: offer.value,
        }),
        ..Summary::absent()
    };
    let x_syn_ack = bytes_of(
        &to_b(X),
        &seg(80, 19027, 7000, iss.wrapping_add(1), F_SYN | F_ACK, stamps),
        &[],
    );
    let _ = b.take(&to_b(X), &x_syn_ack, Syns::Taken, 120);
    let _ = drain(&mut b, 120);
    assert!(b.rows[0].incarnation.state != State::Closed);
    assert_eq!(b.rows[0].incarnation.agreed.send_mss, 48 - 12);
    // X acknowledges B's SYN,ACK; B then sends text.
    let x_ack = bytes_of(
        &to_b(X),
        &seg(
            80,
            19027,
            7001,
            iss.wrapping_add(1),
            F_ACK,
            Summary {
                timestamps: Some(Timestamps {
                    value: 21,
                    echo: offer.value,
                }),
                ..Summary::absent()
            },
        ),
        &[],
    );
    let _ = b.take(&to_b(X), &x_ack, Syns::Taken, 130);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    b.rows[0].send(&[1u8; 100]).unwrap();
    let text: usize = drain(&mut b, 131).iter().map(|x| x.1).sum();
    assert!(text > 0, "B sends no text");
}

/// T7: the ACK acceptance window's low edge is capped at what was ever
/// acknowledged, as Linux's `tcp_ack` (`min(max_window, bytes_acked)`):
/// on a fresh connection a segment whose ACK lies 30000 octets before
/// anything this end sent is dropped with its text, where RFC 5961 section
/// 5.2's SND.UNA - MAX.SND.WND alone took it.
#[test]
fn ack_of_octets_never_sent_is_dropped() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    let s = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext,
            bnext.wrapping_sub(30_000),
            F_ACK,
            Summary::absent(),
        ),
        b"injected",
    );
    let _ = b.take(&to_b(X), &s, Syns::Taken, 5);
    assert_eq!(b.rows[0].recv_buffer.len, 0, "the text was taken");
    // An ACK of what was acknowledged is still taken, with its text.
    let s = bytes_of(
        &to_b(X),
        &seg(4000, 80, xnext, bnext, F_ACK, Summary::absent()),
        b"taken",
    );
    let _ = b.take(&to_b(X), &s, Syns::Taken, 6);
    assert_eq!(b.rows[0].recv_buffer.len, 5);
}

/// T7: once text was acknowledged the low edge is SND.UNA less the octets
/// acknowledged (when that is within MAX.SND.WND): an ACK of the first
/// octet after the SYN is old but in range, and its text is taken; one
/// below it is not.
#[test]
fn ack_window_low_edge_is_the_first_octet_sent() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    b.rows[0].send(&[7u8; 100]).unwrap();
    let _ = drain(&mut b, 2);
    let a = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext,
            bnext.wrapping_add(100),
            F_ACK,
            Summary::absent(),
        ),
        &[],
    );
    let _ = b.take(&to_b(X), &a, Syns::Taken, 3);
    let below = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext,
            bnext.wrapping_sub(1),
            F_ACK,
            Summary::absent(),
        ),
        b"no",
    );
    let _ = b.take(&to_b(X), &below, Syns::Taken, 4);
    assert_eq!(b.rows[0].recv_buffer.len, 0);
    let edge = bytes_of(
        &to_b(X),
        &seg(4000, 80, xnext, bnext, F_ACK, Summary::absent()),
        b"yes",
    );
    let _ = b.take(&to_b(X), &edge, Syns::Taken, 5);
    assert_eq!(b.rows[0].recv_buffer.len, 3);
}

/// The ACKs B sends at `now` after X's segment `bytes`.
fn answers(b: &mut Host, bytes: &[u8], now: u64) -> usize {
    let _ = b.take(&to_b(X), bytes, Syns::Taken, now);
    drain(b, now).len()
}

/// T2: an ACK owed for an out-of-window segment that occupies no sequence
/// space goes at most once per 500 ms per connection (Linux
/// `tcp_invalid_ratelimit`), so two ends that disagree on the sequence
/// numbers cannot answer each other without end.
#[test]
fn out_of_window_answers_are_paced() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    let s = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext.wrapping_add(0x4000_0000),
            bnext,
            F_ACK,
            Summary::absent(),
        ),
        &[],
    );
    let mut answered = 0;
    for t in 10..1010 {
        answered += answers(&mut b, &s, t);
    }
    assert_eq!(answered, 2, "one answer per 500 ms in one second");
}

/// T2: the same for an ACK of octets never sent (RFC 9293 section
/// 3.10.7.4: "send an ACK, drop the segment").
#[test]
fn answers_to_acks_of_unsent_octets_are_paced() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    let s = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext,
            bnext.wrapping_add(100_000),
            F_ACK,
            Summary::absent(),
        ),
        &[],
    );
    let mut answered = 0;
    for t in 10..1010 {
        answered += answers(&mut b, &s, t);
    }
    assert_eq!(answered, 2, "one answer per 500 ms in one second");
}

/// T2: a segment with text is always answered, as Linux's
/// `tcp_oow_rate_limited` ("data packets without SYNs are not likely part
/// of an ACK loop"): a retransmission of text already taken tells the peer
/// its ACK was lost, and the answer is what moves it on.
#[test]
fn old_text_is_always_answered() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    let first = bytes_of(
        &to_b(X),
        &seg(4000, 80, xnext, bnext, F_ACK, Summary::absent()),
        b"abc",
    );
    let _ = answers(&mut b, &first, 5);
    let mut answered = 0;
    for t in 10..20 {
        answered += answers(&mut b, &first, t);
    }
    assert_eq!(answered, 10);
}
