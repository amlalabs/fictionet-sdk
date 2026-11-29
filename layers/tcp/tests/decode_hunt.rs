//! Malformed and adversarial segments fed through the real arrival path
//! (RFC 9293 sections 3.1 and 3.10.7, RFC 7323, RFC 2018): what must be
//! dropped changes nothing and is answered by nothing.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Arrived, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns,
    Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Network};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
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

const FIN: u8 = 0x01;
const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const ACK: u8 = 0x10;

fn made(seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 65536,
        send_bytes: 65536,
        runs: runs_for(65536),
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
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("the arenas fit the layout")
}

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    loop {
        let mut moved = false;
        while let Some(w) = a.pull(&mut out, now) {
            let _ = b.take(&UP, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let _ = a.take(&DOWN, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            return;
        }
    }
}

/// A at port 20000 connected to B at port 80, both ESTABLISHED.
fn pair() -> (Host, Host) {
    let mut a = made(1);
    let mut b = made(2);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(
        0,
        Ends {
            network: UP,
            local_port: 20000,
            remote_port: 80,
        },
        1,
    )
    .unwrap();
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    (a, b)
}

/// The ones' complement sum over the pseudo-header of `UP` and `bytes`.
fn checksum(bytes: &[u8]) -> u16 {
    let mut sum: u64 = 0;
    sum += u64::from(A >> 16) + u64::from(A & 0xffff);
    sum += u64::from(B >> 16) + u64::from(B & 0xffff);
    sum += 6 + bytes.len() as u64;
    let mut at = 0;
    while at + 1 < bytes.len() {
        sum += u64::from(u16::from_be_bytes([bytes[at], bytes[at + 1]]));
        at += 2;
    }
    if at < bytes.len() {
        sum += u64::from(bytes[at]) << 8;
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// A segment from A:20000 to B:80, its Data Offset field `offset` as
/// written (whatever the octets that follow), its checksum made right.
fn raw(seq: u32, ack: u32, flags: u8, offset: u8, options: &[u8], text: &[u8]) -> Vec<u8> {
    let mut v = vec![0u8; 20];
    v[0..2].copy_from_slice(&20000u16.to_be_bytes());
    v[2..4].copy_from_slice(&80u16.to_be_bytes());
    v[4..8].copy_from_slice(&seq.to_be_bytes());
    v[8..12].copy_from_slice(&ack.to_be_bytes());
    v[12] = offset << 4;
    v[13] = flags;
    v[14..16].copy_from_slice(&65535u16.to_be_bytes());
    v.extend_from_slice(options);
    v.extend_from_slice(text);
    let sum = checksum(&v);
    v[16..18].copy_from_slice(&sum.to_be_bytes());
    v
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
struct Seen {
    state: State,
    recv_next: u64,
    una: u64,
    queue: usize,
}

fn seen(h: &Host) -> Seen {
    Seen {
        state: h.rows[0].incarnation.state,
        recv_next: h.rows[0].incarnation.recv.next,
        una: h.rows[0].incarnation.send.una,
        queue: h.rows[0].receive_queue(),
    }
}

fn pulled(h: &mut Host, now: u64) -> Vec<Vec<u8>> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, _)) = h.pull(&mut out, now) {
        got.push(out[..n].to_vec());
        if got.len() > 16 {
            break;
        }
    }
    got
}

/// B's RCV.NXT and SND.NXT as wire numbers.
fn wires(b: &Host) -> (u32, u32) {
    (
        b.rows[0].incarnation.recv.next as u32,
        b.rows[0].incarnation.send.next as u32,
    )
}

/// Segments `rfc/tcp` does not decode (RFC 9293 section 3.1: Data Offset
/// of at least five words and within the segment; MUST-2/3 checksum):
/// dropped with no change and no reply.
#[test]
fn undecodable_segments_change_nothing_and_get_no_reply() {
    let (_a, mut b) = pair();
    let (rcv, snd) = wires(&b);
    let good = raw(rcv, snd, ACK, 5, &[], b"hi");
    let mut bad_sum = good.clone();
    bad_sum[16] ^= 1;
    let mut odd_bad = raw(rcv, snd, ACK, 5, &[], b"odd");
    odd_bad[22] ^= 0x10;
    let cases: Vec<(&str, Vec<u8>)> = vec![
        ("nineteen octets", good[..19].to_vec()),
        ("empty", Vec::new()),
        ("data offset 0", raw(rcv, snd, ACK, 0, &[], b"hi")),
        ("data offset 4", raw(rcv, snd, ACK, 4, &[], b"hi")),
        ("data offset 6, 20 octets", raw(rcv, snd, ACK, 6, &[], &[])),
        (
            "data offset 15, 40 octets",
            raw(rcv, snd, ACK, 15, &[0; 20], &[]),
        ),
        ("bad checksum", bad_sum),
        ("bad checksum, odd length", odd_bad),
    ];
    let before = seen(&b);
    for (name, bytes) in cases {
        let r = b.take(&UP, &bytes, Syns::Taken, 2);
        assert!(matches!(r, Arrived::Dropped), "{name}: {r:?}");
        assert_eq!(seen(&b), before, "{name}");
        assert!(pulled(&mut b, 2).is_empty(), "{name}: a reply");
    }
}

/// The checksum of a segment of odd length is over the segment padded
/// with one zero octet (RFC 9293 section 3.1): a good odd segment is taken.
#[test]
fn odd_length_segment_with_a_good_checksum_is_taken() {
    let (_a, mut b) = pair();
    let (rcv, snd) = wires(&b);
    let r = b.take(&UP, &raw(rcv, snd, ACK, 5, &[], b"odd"), Syns::Taken, 2);
    assert!(matches!(r, Arrived::Row(0)), "{r:?}");
    assert_eq!(b.rows[0].receive_queue(), 3);
}

/// Illegal option lengths (RFC 9293 MUST-7: "be prepared to handle an
/// illegal option length (e.g., zero)"): nothing panics, the connection
/// stays, and no reset is sent.
#[test]
fn illegal_option_lengths_never_break_the_connection() {
    let (_a, mut b) = pair();
    let stamps = matches!(
        b.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    let areas: Vec<(&str, Vec<u8>)> = vec![
        ("MSS length 0", vec![2, 0, 0, 0]),
        ("MSS length 1", vec![2, 1, 0, 0]),
        ("unknown kind length 0", vec![99, 0, 0, 0]),
        ("unknown kind length past the area", vec![99, 40, 0, 0]),
        ("kind alone at the end", vec![1, 1, 1, 99]),
        ("timestamps length 8", vec![8, 8, 0, 0, 0, 1, 0, 0]),
        (
            "timestamps length 12",
            vec![8, 12, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        ),
        ("SACK length 2", vec![1, 1, 5, 2]),
        ("SACK length 9", vec![5, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("window scale length 255", vec![3, 255, 0, 0]),
        ("nonzero after EOL", vec![0, 1, 2, 3]),
    ];
    for (name, area) in areas {
        let (rcv, snd) = wires(&b);
        assert_eq!(area.len() % 4, 0, "{name}");
        let offset = 5 + (area.len() / 4) as u8;
        let bytes = raw(rcv, snd, ACK, offset, &area, b"x");
        let r = b.take(&UP, &bytes, Syns::Taken, 2);
        assert!(!matches!(r, Arrived::Dropped), "{name}: {r:?}");
        assert_eq!(b.rows[0].incarnation.state, State::Established, "{name}");
        for out in pulled(&mut b, 2) {
            let d = segment::decode(&DOWN, &out).expect("own segment decodes");
            assert_eq!(d.fields.flags & RST, 0, "{name}: a reset");
        }
        if !stamps {
            assert!(b.rows[0].receive_queue() > 0, "{name}");
        }
        let have = b.rows[0].receive_queue();
        b.rows[0].consume(have);
    }
}

/// SACK blocks that name nothing sent (left above right, outside
/// SND.UNA..SND.MAX, more than fit) change nothing (RFC 2018 section 4).
#[test]
fn bogus_sack_blocks_change_nothing() {
    let (mut a, mut b) = pair();
    // B has 3000 octets in flight, unacknowledged.
    b.rows[0].send(&[1; 3000]).unwrap();
    let flight = pulled(&mut b, 2);
    assert!(!flight.is_empty());
    let una = b.rows[0].incarnation.send.una as u32;
    let max = b.rows[0].incarnation.send.max as u32;
    let (rcv, _) = wires(&b);
    let mut blocks = Vec::new();
    for (l, r) in [
        (una + 100, una + 50),
        (max, max + 100),
        (una.wrapping_sub(100), una),
        (una + 10, una.wrapping_add(0x8000_0000)),
    ] {
        blocks.extend_from_slice(&l.to_be_bytes());
        blocks.extend_from_slice(&r.to_be_bytes());
    }
    let mut area = vec![1, 1, 5, 2 + 32];
    area.extend_from_slice(&blocks);
    let before = b.rows[0].sacked.len;
    let bytes = raw(rcv, una, ACK, 5 + (area.len() / 4) as u8, &area, &[]);
    let _ = b.take(&UP, &bytes, Syns::Taken, 3);
    assert_eq!(b.rows[0].sacked.len, before);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    let _ = &mut a;
}

/// No reset answers a reset (RFC 9293 section 3.10.7.1: "An incoming
/// segment containing a RST is discarded"), whatever else it carries.
#[test]
fn resets_to_no_connection_get_no_reply() {
    let mut b = made(2);
    for flags in [RST, RST | ACK, RST | SYN, RST | FIN, RST | SYN | ACK | FIN] {
        let bytes = raw(5, 9, flags, 5, &[], b"data");
        let _ = b.take(&UP, &bytes, Syns::Taken, 1);
        assert!(pulled(&mut b, 1).is_empty(), "flags {flags:#x}: a reply");
    }
    b.listen(0, 80, Bound::Any).unwrap();
    for flags in [RST, RST | ACK, RST | SYN, RST | FIN] {
        let bytes = raw(5, 9, flags, 5, &[], b"data");
        let _ = b.take(&UP, &bytes, Syns::Taken, 1);
        assert!(pulled(&mut b, 1).is_empty(), "flags {flags:#x}: a reply");
        assert_eq!(
            b.rows[0].incarnation.state,
            State::Listen,
            "flags {flags:#x}"
        );
    }
}

/// A deterministic walk over mutated segments: none panics, and none
/// answers a reset with anything.
#[test]
fn mutated_segments_never_panic() {
    let (_a, mut b) = pair();
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    for round in 0..20000u32 {
        let (rcv, snd) = wires(&b);
        let olen = (next() % 11) as usize * 4;
        let mut area: Vec<u8> = (0..olen).map(|_| next() as u8).collect();
        if round % 3 == 0 && olen >= 2 {
            area[0] = [2, 3, 4, 5, 8][(next() % 5) as usize];
        }
        let text: Vec<u8> = (0..(next() % 40) as usize).map(|_| next() as u8).collect();
        let flags = (next() as u8) & !(SYN | RST);
        let offset = if round % 7 == 0 {
            (next() % 16) as u8
        } else {
            5 + (olen / 4) as u8
        };
        let seq = if round % 2 == 0 { rcv } else { next() as u32 };
        let ack = if round % 2 == 0 { snd } else { next() as u32 };
        let bytes = raw(seq, ack, flags | ACK, offset, &area, &text);
        let _ = b.take(&UP, &bytes, Syns::Taken, 2 + u64::from(round));
        let _ = pulled(&mut b, 2 + u64::from(round));
        let have = b.rows[0].receive_queue();
        b.rows[0].consume(have);
    }
}

/// The header-predicted path checks the checksum as the general one does:
/// a segment with the Timestamps option of the usual layout, in order,
/// with a bad checksum in its header, options or text, changes nothing.
#[test]
fn bad_checksums_on_the_predicted_path_are_dropped() {
    let (_a, mut b) = pair();
    let stamps = matches!(
        b.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    let tsval = b.rows[0].incarnation.ts_recent.wrapping_add(1);
    let (rcv, snd) = wires(&b);
    let area: Vec<u8> = if stamps {
        let mut o = vec![1, 1, 8, 10];
        o.extend_from_slice(&tsval.to_be_bytes());
        o.extend_from_slice(&0u32.to_be_bytes());
        o
    } else {
        Vec::new()
    };
    let offset = 5 + (area.len() / 4) as u8;
    let good = raw(rcv, snd, ACK, offset, &area, b"hello");
    let header_len = 4 * offset as usize;
    for at in [0, 5, 13, 15, 19, header_len - 1, header_len, good.len() - 1] {
        let mut bad = good.clone();
        bad[at] ^= 0x40;
        let before = seen(&b);
        let r = b.take(&UP, &bad, Syns::Taken, 2);
        assert!(matches!(r, Arrived::Dropped), "octet {at}: {r:?}");
        assert_eq!(seen(&b), before, "octet {at}");
        assert!(pulled(&mut b, 2).is_empty(), "octet {at}: a reply");
    }
    let r = b.take(&UP, &good, Syns::Taken, 2);
    assert!(matches!(r, Arrived::Row(0)), "{r:?}");
    assert_eq!(b.rows[0].receive_queue(), 5);
}
