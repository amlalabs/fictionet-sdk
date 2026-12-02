//! T1 listener capacity (resource bounds, 2026-11-28): a listener keeps
//! accepting handshakes while its accept slots are busy: a passive OPEN on
//! the same bound joins it, and a SYN it has no room for gets a SYN cookie
//! (RFC 4987 section 3.6, Linux tcp_syncookies 1).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp, layout,
    runs_for,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = Vec<fictionet_layer_tcp::Listener>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(connections: usize, bytes: usize, seed: u32) -> Host {
    made_with_listeners(connections, bytes, seed, fictionet_layer_tcp::LISTENERS)
}

fn made_with_listeners(connections: usize, bytes: usize, seed: u32, listeners: usize) -> Host {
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
    Tcp::with_listeners(
        &config,
        arenas,
        key,
        vec![fictionet_layer_tcp::NO_LISTENER; listeners],
    )
    .expect("the arenas fit the layout")
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
fn seg_bytes(net: &Network, out: &Outgoing, payload: &[u8]) -> Vec<u8> {
    let header = segment::encode(net, out, payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(payload);
    v
}

fn drain(b: &mut Host, now: u64) -> Vec<segment::Decoded> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = b.pull(&mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("B's own segment decodes"));
    }
    got
}

const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_ACK: u8 = 0x10;

fn from(port: u16, seq: u32, ack: u32, flags: u8, options: Summary) -> Outgoing {
    Outgoing {
        source_port: port,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    }
}

fn with_cookies(rows: usize) -> Host {
    let mut b = made(rows, 65536, 9);
    b.set_cookie_key(fictionet_core::CookieKey::new([3; 32]));
    b
}

/// B listens on port 80 with one row; a SYN from port 1000 holds it in
/// SYN-RECEIVED (a half-open handshake).
fn busy_listener() -> Host {
    let mut b = with_cookies(1);
    b.listen(0, 80, Bound::Any).unwrap();
    let syn = seg_bytes(
        &A_TO_B,
        &from(1000, 7_000, 0, F_SYN, Summary::absent()),
        &[],
    );
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 100);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let _ = drain(&mut b, 100);
    b
}

#[test]
fn a_second_listen_on_the_same_bound_joins_the_listener() {
    let mut b = made(3, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    assert!(b.listen(1, 80, Bound::Any).is_ok(), "same bound joins");
    assert!(
        b.listen(2, 80, Bound::V4(B)).is_err(),
        "an overlapping other bound conflicts"
    );
}

#[test]
fn a_syn_the_listener_has_no_room_for_gets_a_cookie() {
    let mut b = busy_listener();
    let mut o = Summary::absent();
    o.mss = Some(1460);
    let syn = seg_bytes(&A_TO_B, &from(2000, 50_000, 0, F_SYN, o), &[]);
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 200);
    let got = drain(&mut b, 200);
    assert_eq!(got.len(), 1, "one answer");
    let d = &got[0];
    assert_eq!(d.fields.flags, F_SYN | F_ACK, "a SYN,ACK, not a reset");
    assert_eq!(d.fields.acknowledgment, 50_001);
    assert!(d.options.mss.is_some());
    assert_eq!(
        b.rows[0].incarnation.ends.remote_port, 1000,
        "the half-open row stays"
    );
}

#[test]
fn a_cookie_ack_completes_the_connection_in_the_half_open_row() {
    let mut b = busy_listener();
    let mut o = Summary::absent();
    o.mss = Some(1460);
    let syn = seg_bytes(&A_TO_B, &from(2000, 50_000, 0, F_SYN, o), &[]);
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 200);
    let cookie = drain(&mut b, 200)[0].fields.sequence;
    let ack = seg_bytes(
        &A_TO_B,
        &from(
            2000,
            50_001,
            cookie.wrapping_add(1),
            F_ACK,
            Summary::absent(),
        ),
        b"hi",
    );
    let _ = b.take(&A_TO_B, &ack, Syns::Taken, 250);
    let row = &b.rows[0];
    assert_eq!(row.incarnation.state, State::Established);
    assert_eq!(row.incarnation.ends.remote_port, 2000);
    assert_eq!(row.incarnation.agreed.send_mss, 1460);
    let (first, second) = b.rows[0].readable();
    assert_eq!([first, second].concat(), b"hi");
}

#[test]
fn a_forged_cookie_ack_is_reset_and_opens_nothing() {
    let mut b = busy_listener();
    let syn = seg_bytes(
        &A_TO_B,
        &from(2000, 50_000, 0, F_SYN, Summary::absent()),
        &[],
    );
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 200);
    let cookie = drain(&mut b, 200)[0].fields.sequence;
    let ack = seg_bytes(
        &A_TO_B,
        // Not the cookie: its hash bits differ (a cookie a few above the
        // real one still names a table MSS, in Linux too).
        &from(
            2000,
            50_001,
            (cookie ^ 0x0055_5500).wrapping_add(1),
            F_ACK,
            Summary::absent(),
        ),
        &[],
    );
    let _ = b.take(&A_TO_B, &ack, Syns::Taken, 250);
    assert_eq!(b.rows[0].incarnation.ends.remote_port, 1000);
    let got = drain(&mut b, 250);
    assert!(got.iter().any(|d| d.fields.flags & F_RST != 0), "{got:?}");
}

#[test]
fn a_cookie_carries_window_scale_sack_and_ecn_in_its_timestamp() {
    let mut b = with_cookies(1);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(true);
    let syn = seg_bytes(
        &A_TO_B,
        &from(1000, 7_000, 0, F_SYN, Summary::absent()),
        &[],
    );
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 100);
    let _ = drain(&mut b, 100);
    let mut o = Summary::absent();
    o.mss = Some(1440);
    o.window_scale = Some(7);
    o.sack_permitted = segment::Permitted::Yes;
    o.timestamps = Some(Timestamps {
        value: 1234,
        echo: 0,
    });
    let syn = seg_bytes(&A_TO_B, &from(2000, 50_000, 0, F_SYN, o), &[]);
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 200_000);
    let got = drain(&mut b, 200_000);
    let d = &got[0];
    assert_eq!(d.fields.flags, F_SYN | F_ACK);
    let ts = d.options.timestamps.expect("TSopt");
    assert_eq!(ts.echo, 1234);
    assert!(d.options.window_scale.is_some());
    assert_eq!(d.options.sack_permitted, segment::Permitted::Yes);
    let mut o = Summary::absent();
    o.timestamps = Some(Timestamps {
        value: 1240,
        echo: ts.value,
    });
    let ack = seg_bytes(
        &A_TO_B,
        &from(2000, 50_001, d.fields.sequence.wrapping_add(1), F_ACK, o),
        &[],
    );
    let _ = b.take(&A_TO_B, &ack, Syns::Taken, 200_050);
    let row = &b.rows[0];
    assert_eq!(row.incarnation.state, State::Established);
    assert_eq!(row.incarnation.agreed.send_shift, 7);
    assert_eq!(row.incarnation.agreed.sack, fictionet_layer_tcp::Sack::On);
    assert_eq!(
        row.incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    assert_eq!(row.incarnation.agreed.send_mss, 1440 - 12);
}

#[test]
fn without_a_cookie_key_a_syn_the_listener_has_no_room_for_is_dropped() {
    let mut b = made(1, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    let syn = seg_bytes(
        &A_TO_B,
        &from(1000, 7_000, 0, F_SYN, Summary::absent()),
        &[],
    );
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 100);
    let _ = drain(&mut b, 100);
    let syn = seg_bytes(
        &A_TO_B,
        &from(2000, 50_000, 0, F_SYN, Summary::absent()),
        &[],
    );
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 200);
    assert!(drain(&mut b, 200).is_empty(), "no reset for a full queue");
}

#[test]
fn provisioned_listener_table_can_hold_more_than_the_default() {
    let mut host = made_with_listeners(35, 1024, 10, 34);
    for at in 0..34 {
        assert!(
            host.listen(at, 8000 + at as u16, Bound::Any).is_ok(),
            "listener {at}"
        );
    }
    assert_eq!(
        host.listen(34, 9000, Bound::Any),
        Err(fictionet_layer_tcp::CallError::InsufficientResources)
    );
    host.rows[2].close_row();
    assert!(host.listen(34, 9000, Bound::Any).is_ok());
}

/// DST round 11 (N23), seed 11106418 (no-v6 stress, ours>ours conn 2): the
/// peer's SYN got a cookie; its pure ACK and first 3-octet segment were
/// overtaken by its second segment (SEG.SEQ = ISN + 4, the same cookie
/// acknowledged). `check` takes SEG.SEQ - 1 as the client's ISN; three too
/// high, the cookie's data field (MSS place and window shift, 6 bits) comes
/// back 3 lower and still names a table MSS, so the connection opens with
/// RCV.NXT 3 octets past the client's first, and the application reads the
/// stream from its fourth octet ("octet 0 read was not the peer's", 3 octets
/// short). A cookie is the client's ISN plus a hash (RFC 4987 3.6); a
/// segment whose SEG.SEQ - 1 is not that ISN is not its ACK. Linux's
/// `__cookie_v4_check` takes the same SEG.SEQ - 1 but keeps a 2-bit MSS index
/// (`mssind < ARRAY_SIZE(msstab)`), so an offset larger than the index fails.
#[test]
fn a_cookie_ack_whose_sequence_is_past_the_isn_opens_nothing() {
    for offset in 1..=3u32 {
        let mut b = busy_listener();
        let mut o = Summary::absent();
        o.mss = Some(1460);
        o.window_scale = Some(7);
        let syn = seg_bytes(&A_TO_B, &from(2000, 50_000, 0, F_SYN, o), &[]);
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 200);
        let cookie = drain(&mut b, 200)[0].fields.sequence;
        let later = seg_bytes(
            &A_TO_B,
            &from(
                2000,
                50_001 + offset,
                cookie.wrapping_add(1),
                F_ACK,
                Summary::absent(),
            ),
            b"abc",
        );
        let _ = b.take(&A_TO_B, &later, Syns::Taken, 250);
        let opened = b.rows.iter().any(|r| {
            r.incarnation.ends.remote_port == 2000
                && matches!(r.incarnation.state, State::Established)
        });
        assert!(
            !opened,
            "a segment {offset} octets past the client's first opened the cookie connection"
        );
    }
}

/// DST fan-out 2026-11-30, seed 13050865 (ours>ours conn 0), the ACK side of
/// N23: the listener is in SYN-RECEIVED with a flood SYN and answers the
/// peer's SYN with a cookie SYN,ACK (ISS 2798943197). A SYN forged toward the
/// peer makes it acknowledge 2798943232, 34 past the cookie's ISS + 1; the
/// listener takes that ACK as the cookie's (`cookie::check` takes SEG.ACK - 1
/// as the cookie and the 6-bit data field still decodes), opens with SND.NXT
/// 34 octets past what it ever sent, and sends its FIN there (offsets that
/// keep the 6-bit field under 60 decode). A cookie is
/// the ISS the listener sent (RFC 4987 3.6); an ACK of any other number is
/// not its ACK.
#[test]
fn a_cookie_ack_whose_ack_is_past_the_cookie_opens_nothing() {
    for offset in [1u32, 3, 8] {
        let mut b = busy_listener();
        let mut o = Summary::absent();
        o.mss = Some(1460);
        o.window_scale = Some(7);
        let syn = seg_bytes(&A_TO_B, &from(2000, 50_000, 0, F_SYN, o), &[]);
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 200);
        let cookie = drain(&mut b, 200)[0].fields.sequence;
        let ack = seg_bytes(
            &A_TO_B,
            &from(
                2000,
                50_001,
                cookie.wrapping_add(1 + offset),
                F_ACK,
                Summary::absent(),
            ),
            &[],
        );
        let _ = b.take(&A_TO_B, &ack, Syns::Taken, 250);
        let opened = b.rows.iter().any(|r| {
            r.incarnation.ends.remote_port == 2000
                && matches!(r.incarnation.state, State::Established)
        });
        assert!(
            !opened,
            "an ACK {offset} past the cookie's ISS + 1 opened the cookie connection"
        );
    }
}
