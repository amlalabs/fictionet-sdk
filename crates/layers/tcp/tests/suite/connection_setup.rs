//! Connection setup against a hand-made peer: LISTEN, SYN-SENT and
//! SYN-RECEIVED (RFC 9293 section 3.10.7), option negotiation and the
//! SYN timers.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, bytes_of, made_rows as made, with_flags};
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::TcpError;
use fictionet_layer_tcp::{Arrived, Bound, Ends, RESETS, State, Syns};
use fictionet_proto_tcp::segment::{self, Decoded, Network, Outgoing, Summary};

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

const F_FIN: u8 = 0x01;
const F_SYN: u8 = 0x02;
const F_ACK: u8 = 0x10;

fn drain(h: &mut Host, now: u64) -> Vec<(Decoded, usize)> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        let text = n - (d.fields.data_offset as usize) * 4;
        got.push((d, text));
        if got.len() > 64 {
            break;
        }
    }
    got
}

#[test]
fn active_open_does_not_send_from_port_zero() {
    let mut host = made(1, 65536, 7);
    let mut ends = a_ends();
    ends.local_port = 0;
    assert_eq!(host.connect(0, ends, 1), Err(TcpError::ConnectionIllegal));
    assert!(drain(&mut host, 1).is_empty());
}

/// A, active from port 10000 to B:80, has sent its SYN at `now`; answers
/// A and the SYN's sequence number.
fn active(now: u64) -> (Host, u32) {
    let (a, syn) = active_syn(now, false);
    (a, syn.fields.sequence)
}

/// As [`active_syn`], the row opened on a device whose IP MTU `mtu` sets
/// this end's MSS (`mtu - 40` on IPv4).
fn active_syn_on_device(mtu: u32, timestamps: bool) -> (Host, Decoded) {
    let mut a = made(1, 65536, 7);
    // Seed the row to exercise handshake behavior even when the host would
    // reject opening a new connection on this device.
    let generation = a.generation + 1;
    a.rows[0]
        .open_active_on_device(a_ends(), 0, generation, mtu)
        .unwrap();
    a.generation = generation;
    a.rows[0].set_timestamps(timestamps);
    let got = drain(&mut a, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK), F_SYN);
    (a, got[0].0)
}

fn active_syn(now: u64, timestamps: bool) -> (Host, Decoded) {
    let mut a = made(1, 65536, 7);
    a.connect(0, a_ends(), now).unwrap();
    a.rows[0].set_timestamps(timestamps);
    let got = drain(&mut a, now);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK), F_SYN);
    (a, got[0].0)
}

fn from_b(seq: u32, ack: u32, flags: u8, options: Summary) -> Outgoing {
    Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    }
}

fn passive_b() -> Host {
    let mut b = made(1, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    b
}

#[test]
fn exhausted_listener_lookup_follows_live_listener_order() {
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};

    let mut host = made(2, 65536, 9);
    let first = host.listen(0, 80, Bound::Any).unwrap();
    let second = host.listen(1, 80, Bound::Any).unwrap();
    let syn = |source_port| {
        bytes_of(
            &A_TO_B,
            &Outgoing {
                source_port,
                destination_port: 80,
                sequence: 100,
                acknowledgment: 0,
                flags: F_SYN,
                window: 4096,
                urgent: 0,
                options: Summary::absent(),
            },
            &[],
        )
    };

    assert!(matches!(
        host.take(&A_TO_B, &syn(10000), Syns::Taken, 0, 0, 0),
        Arrived::Row(0)
    ));
    assert_eq!(host.find_for(&A_TO_B, 10000, 80), Some(0));
    assert_eq!(host.find_for(&A_TO_B, 10001, 80), Some(1));
    assert_eq!(host.exhausted_listener_slot(&A_TO_B, 10001, 80), None);

    assert!(matches!(
        host.take(&A_TO_B, &syn(10001), Syns::Taken, 0, 0, 0),
        Arrived::Row(1)
    ));
    assert_eq!(host.find_for(&A_TO_B, 10002, 80), None);
    assert_eq!(host.exhausted_listener_slot(&A_TO_B, 10000, 80), None);
    assert_eq!(host.exhausted_listener_slot(&A_TO_B, 10002, 81), None);
    assert_eq!(host.exhausted_listener_slot(&A_TO_B, 10002, 80), Some(0));

    assert!(matches!(
        host.host_call(0, TcpHostCall::Release { name: first }),
        TcpHostAnswer::Taken
    ));
    assert_eq!(host.exhausted_listener_slot(&A_TO_B, 10002, 80), Some(1));
    assert!(matches!(
        host.host_call(0, TcpHostCall::Release { name: second }),
        TcpHostAnswer::Taken
    ));
    assert_eq!(host.exhausted_listener_slot(&A_TO_B, 10002, 80), None);
}

fn to_listener(source_port: u16, sequence: u32, acknowledgment: u32, flags: u8) -> Vec<u8> {
    to_listener_with(source_port, sequence, acknowledgment, flags, &[])
}

fn to_listener_with(
    source_port: u16,
    sequence: u32,
    acknowledgment: u32,
    flags: u8,
    text: &[u8],
) -> Vec<u8> {
    bytes_of(
        &A_TO_B,
        &Outgoing {
            source_port,
            destination_port: 80,
            sequence,
            acknowledgment,
            flags,
            window: 4096,
            urgent: 0,
            options: Summary::absent(),
        },
        text,
    )
}

#[test]
fn cookie_waits_for_live_listener_without_evicting_connections() {
    let mut host = made(4, 65536, 9);
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    host.listen(1, 80, Bound::Any).unwrap();

    for (slot, port) in [(0, 10000), (1, 10001)] {
        assert_eq!(
            host.take(
                &A_TO_B,
                &to_listener(port, 100, 0, F_SYN),
                Syns::Taken,
                0,
                0,
                0
            ),
            Arrived::Row(slot)
        );
        assert_eq!(drain(&mut host, 0).len(), 1);
    }

    let syn = to_listener(10002, 200, 0, F_SYN);
    for port in 11000..11000 + RESETS as u16 {
        assert_eq!(
            host.take(
                &A_TO_B,
                &to_listener(port, 100, 1, F_ACK),
                Syns::Taken,
                0,
                1,
                0
            ),
            Arrived::Closed
        );
    }
    assert_eq!(
        host.take(&A_TO_B, &syn, Syns::Taken, 0, 1, 1280),
        Arrived::Untaken
    );
    let queued = drain(&mut host, 1);
    assert_eq!(queued.len(), RESETS);
    assert!(
        queued
            .iter()
            .all(|(reset, _)| reset.fields.flags == fictionet_layer_tcp::RST)
    );
    assert_eq!(
        host.take(&A_TO_B, &syn, Syns::Taken, 0, 1, 1280),
        Arrived::Cookie
    );
    let [(cookie, 0)] = drain(&mut host, 1)[..] else {
        panic!("a full binding owes a payload-free SYN,ACK");
    };
    assert_eq!(cookie.fields.flags, F_SYN | F_ACK);
    assert_eq!(cookie.fields.acknowledgment, 201);
    assert_eq!(cookie.options.mss, Some(1240));
    assert_eq!(cookie.fields.window, 0, "a cookie SYN,ACK offers no window");

    let confirmation = cookie.fields.sequence.wrapping_add(1);
    let ack = to_listener(10002, 201, confirmation, F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &ack, Syns::Taken, 0, 2, 0),
        Arrived::Dropped
    );
    assert!(drain(&mut host, 2).is_empty());
    assert_eq!(host.find_for(&A_TO_B, 10000, 80), Some(0));
    assert_eq!(host.find_for(&A_TO_B, 10001, 80), Some(1));

    host.listen(3, 80, Bound::Any).unwrap();
    host.listen(2, 80, Bound::Any).unwrap();
    let invalid = to_listener(10002, 201, confirmation.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &invalid, Syns::Taken, 0, 3, 0),
        Arrived::Row(2)
    );
    let [(reset, 0)] = drain(&mut host, 3)[..] else {
        panic!("an ordinary ACK in LISTEN owes a reset");
    };
    assert_eq!(reset.fields.flags, fictionet_layer_tcp::RST);
    assert_eq!(host.rows[2].incarnation.state, State::Listen);

    assert_eq!(
        host.take(&A_TO_B, &ack, Syns::Taken, 0, 4, 600),
        Arrived::Row(2)
    );
    assert_eq!(host.rows[2].incarnation.agreed.receive_mss, 560);
    assert_eq!(host.rows[2].incarnation.agreed.send_mss, 536);
    let [(update, 0)] = drain(&mut host, 4)[..] else {
        panic!("the seated row owes the peer one window update");
    };
    assert_eq!(update.fields.flags, F_ACK);
    assert_eq!(update.fields.window, 65535);
    assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(host.rows[1].incarnation.state, State::SynReceived);
    assert_eq!(host.rows[2].incarnation.state, State::Established);
    assert_eq!(host.rows[3].incarnation.state, State::Listen);
    assert_eq!(host.find_for(&A_TO_B, 10002, 80), Some(2));
    assert_eq!(
        host.take(&A_TO_B, &ack, Syns::Taken, 0, 5, 0),
        Arrived::Row(2)
    );
    assert_eq!(host.rows[3].incarnation.state, State::Listen);
}

#[test]
fn cookie_confirmation_opens_previously_unadvertised_room() {
    let mut host = made(2, 2048, 9);
    let config = fictionet_layer_tcp::Config {
        connections: 0,
        resets: RESETS,
    };
    let arenas = fictionet_layer_tcp::Arenas {
        rows: core::mem::take(&mut host.rows),
        owed: core::mem::take(&mut host.owed),
    };
    let mut host = Host::new(&config, arenas, [9; 32]).unwrap();
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10000, 100, 0, F_SYN),
            Syns::Taken,
            0,
            0,
            0
        ),
        Arrived::Row(0)
    );
    assert_eq!(drain(&mut host, 0).len(), 1);
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10001, 200, 0, F_SYN),
            Syns::Taken,
            0,
            1,
            0
        ),
        Arrived::Cookie
    );
    let [(cookie, 0)] = drain(&mut host, 1)[..] else {
        panic!("a full binding owes a payload-free SYN,ACK");
    };
    assert_eq!(cookie.fields.window, 0);
    host.listen(1, 80, Bound::Any).unwrap();
    let confirmation = to_listener(10001, 201, cookie.fields.sequence.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &confirmation, Syns::Taken, 0, 2, 0),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::Established);
    let [(update, 0)] = drain(&mut host, 2)[..] else {
        panic!("confirmation owes the connecting peer a receive window update");
    };
    assert_eq!(update.fields.flags, F_ACK);
    assert_eq!(update.fields.window, 2048);
}

/// A host whose port's only row holds a connection: the client
/// at port 10001 (ISN 200) got a cookie SYN,ACK at 1 ms and row 1 now
/// listens. Answers the host and the confirmation's SEG.ACK.
fn cookie_then_listen() -> (Host, u32) {
    let mut host = made(2, 2048, 9);
    let config = fictionet_layer_tcp::Config {
        connections: 0,
        resets: RESETS,
    };
    let arenas = fictionet_layer_tcp::Arenas {
        rows: core::mem::take(&mut host.rows),
        owed: core::mem::take(&mut host.owed),
    };
    let mut host = Host::new(&config, arenas, [9; 32]).unwrap();
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10000, 100, 0, F_SYN),
            Syns::Taken,
            0,
            0,
            0
        ),
        Arrived::Row(0)
    );
    assert_eq!(drain(&mut host, 0).len(), 1);
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10001, 200, 0, F_SYN),
            Syns::Taken,
            0,
            1,
            0
        ),
        Arrived::Cookie
    );
    let [(cookie, 0)] = drain(&mut host, 1)[..] else {
        panic!("a full binding owes a payload-free SYN,ACK");
    };
    host.listen(1, 80, Bound::Any).unwrap();
    (host, cookie.fields.sequence.wrapping_add(1))
}

/// The flags of each segment in `sent`.
fn flags_of_all(sent: &[(Decoded, usize)]) -> Vec<u8> {
    sent.iter().map(|(s, _)| s.fields.flags).collect()
}

/// After a cookie SYN,ACK with window 0 the client may send a one-octet
/// window probe (RFC 9293 3.8.6.1). It confirms the cookie: the row in
/// LISTEN takes the connection, keeps the octet out of its window, and
/// answers with its real window. It is not reset.
#[test]
fn a_zero_window_probe_confirms_a_cookie() {
    let (mut host, confirmation) = cookie_then_listen();
    let probe = to_listener_with(10001, 201, confirmation, F_ACK, b"x");
    assert_eq!(
        host.take(&A_TO_B, &probe, Syns::Taken, 0, 2, 0),
        Arrived::Row(1)
    );
    let sent = drain(&mut host, 2);
    let flags = flags_of_all(&sent);
    assert!(
        flags.iter().all(|f| f & fictionet_layer_tcp::RST == 0),
        "the probe that confirms a cookie drew a reset: sent flags {flags:?}, row 1 {:?}",
        host.rows[1].incarnation.state
    );
    assert_eq!(host.rows[1].incarnation.state, State::Established);
    assert_eq!(host.rows[1].recv_buffer.len, 0);
    let [(ack, 0)] = sent[..] else {
        panic!("one ACK expected, sent flags {flags:?}");
    };
    assert_eq!(ack.fields.flags, F_ACK);
    assert_eq!(ack.fields.acknowledgment, 201);
    assert_eq!(ack.fields.window, 2048);
}

/// A client that closes before it sees a window sends FIN at IRS+1. It
/// confirms the cookie like a bare ACK; once the row's window is out the
/// same FIN is taken.
#[test]
fn a_fin_confirms_a_cookie() {
    let (mut host, confirmation) = cookie_then_listen();
    let fin = to_listener(10001, 201, confirmation, F_FIN | F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &fin, Syns::Taken, 0, 2, 0),
        Arrived::Row(1)
    );
    let sent = drain(&mut host, 2);
    let flags = flags_of_all(&sent);
    assert!(
        flags.iter().all(|f| f & fictionet_layer_tcp::RST == 0),
        "the FIN that confirms a cookie drew a reset: sent flags {flags:?}, row 1 {:?}",
        host.rows[1].incarnation.state
    );
    assert_eq!(host.rows[1].incarnation.state, State::Established);
    let [(ack, 0)] = sent[..] else {
        panic!("one ACK expected, sent flags {flags:?}");
    };
    assert_eq!(ack.fields.flags, F_ACK);
    assert_eq!(ack.fields.acknowledgment, 201);
    assert_eq!(
        host.take(&A_TO_B, &fin, Syns::Taken, 0, 3, 0),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::CloseWait);
}

/// The SYN a cookie stood for is rebuilt from the ACK that confirms it and
/// arrives as the ACK did. When IP says the ACK's source is not valid as a
/// source (a directed broadcast or an anycast address), TCP would ignore
/// that SYN (RFC 9293 section 3.9.2.3, MUST-63), so the confirmation opens
/// nothing: the row stays in LISTEN.
#[test]
fn a_cookie_confirmation_from_an_invalid_source_opens_nothing() {
    let (mut host, confirmation) = cookie_then_listen();
    let ack = to_listener(10001, 201, confirmation, F_ACK);
    host.take(&A_TO_B, &ack, Syns::Ignored, 0, 2, 0);
    assert_eq!(host.rows[1].incarnation.state, State::Listen);
    let sent = drain(&mut host, 2);
    assert!(
        flags_of_all(&sent).iter().all(|f| f & F_SYN == 0),
        "no SYN,ACK or connection for an invalid source"
    );
}

/// On a host with fixed arenas a cookie SYN,ACK still offers window 0, so
/// the client sends nothing a row could not take; the row that takes the
/// confirmation then offers its own window.
#[test]
fn a_cookie_syn_ack_offers_no_window() {
    let mut host = made(2, 65536, 9);
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10000, 100, 0, F_SYN),
            Syns::Taken,
            0,
            0,
            0
        ),
        Arrived::Row(0)
    );
    assert_eq!(drain(&mut host, 0).len(), 1);
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10001, 200, 0, F_SYN),
            Syns::Taken,
            0,
            1,
            0
        ),
        Arrived::Cookie
    );
    let [(cookie, 0)] = drain(&mut host, 1)[..] else {
        panic!("a full binding owes a payload-free SYN,ACK");
    };
    assert_eq!(cookie.fields.flags, F_SYN | F_ACK);
    assert_eq!(
        cookie.fields.window, 0,
        "a cookie SYN,ACK on a fixed-arena host offers no window"
    );
    host.listen(1, 80, Bound::Any).unwrap();
    let ack = to_listener(10001, 201, cookie.fields.sequence.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &ack, Syns::Taken, 0, 2, 0),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::Established);
    let [(update, 0)] = drain(&mut host, 2)[..] else {
        panic!("the seated row owes the peer one window update");
    };
    assert_eq!(update.fields.flags, F_ACK);
    assert_eq!(update.fields.window, 65535);
}

/// A server that closes first keeps its port through TIME-WAIT: while its
/// only accepted row waits out 2 MSL, a SYN from another peer gets a cookie,
/// the confirmation is held while no row listens, and the next row to
/// listen takes it. The TIME-WAIT row is untouched.
#[test]
fn a_row_in_time_wait_keeps_its_port_for_other_peers() {
    let mut a = made(1, 65536, 7);
    let mut b = passive_b2();
    b.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    a.connect(0, a_ends(), 0).unwrap();
    settle(&mut a, &mut b, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 10);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);

    let syn = to_listener(10001, 200, 0, F_SYN);
    assert_eq!(
        b.take(&A_TO_B, &syn, Syns::Taken, 0, 1_000, 0),
        Arrived::Cookie,
        "a SYN from another peer while the port's only row is in TIME-WAIT"
    );
    let [(cookie, 0)] = drain(&mut b, 1_000)[..] else {
        panic!("the port owes a payload-free SYN,ACK");
    };
    assert_eq!(cookie.fields.flags, F_SYN | F_ACK);
    assert_eq!(cookie.fields.acknowledgment, 201);
    assert_eq!(cookie.fields.window, 0);

    let ack = to_listener(10001, 201, cookie.fields.sequence.wrapping_add(1), F_ACK);
    assert_eq!(
        b.take(&A_TO_B, &ack, Syns::Taken, 0, 1_001, 0),
        Arrived::Dropped
    );
    assert!(drain(&mut b, 1_001).is_empty());

    b.listen(1, 80, Bound::Any).unwrap();
    assert_eq!(
        b.take(&A_TO_B, &ack, Syns::Taken, 0, 1_002, 0),
        Arrived::Row(1)
    );
    assert_eq!(b.rows[1].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
}

/// Takes a passive handshake from the client at `port` (ISN `isn`) into
/// row `slot`, which listens on 80, at `now`: SYN, the row's SYN,ACK, ACK.
fn accept(host: &mut Host, slot: usize, port: u16, isn: u32, now: u64) {
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(port, isn, 0, F_SYN),
            Syns::Taken,
            0,
            now,
            0
        ),
        Arrived::Row(slot)
    );
    let [(syn_ack, 0)] = drain(host, now)[..] else {
        panic!("the listener owes one SYN,ACK");
    };
    let ack = to_listener(
        port,
        isn.wrapping_add(1),
        syn_ack.fields.sequence.wrapping_add(1),
        F_ACK,
    );
    assert_eq!(
        host.take(&A_TO_B, &ack, Syns::Taken, 0, now, 0),
        Arrived::Row(slot)
    );
    assert_eq!(host.rows[slot].incarnation.state, State::Established);
}

/// A host with a cookie key whose port 80 is busy: row 0 holds the
/// connection it accepted from port 10000; row 1 is free.
fn busy_port() -> Host {
    let mut host = made(2, 65536, 9);
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    accept(&mut host, 0, 10000, 100, 0);
    assert!(drain(&mut host, 0).is_empty());
    host
}

/// The segments in `sent` to the client's port `port`.
fn to_port(sent: &[(Decoded, usize)], port: u16) -> Vec<Decoded> {
    sent.iter()
        .filter(|(d, _)| d.fields.destination_port == port)
        .map(|(d, _)| *d)
        .collect()
}

/// A cookie cannot give an ISS above the old connection's, nor return to
/// TIME-WAIT for an old duplicate (RFC 9293 3.6.1 MAY-2). So a SYN for a
/// pair in TIME-WAIT goes to the TIME-WAIT row, which answers with an ACK,
/// even with a cookie key and another accepted connection on the port.
/// Once 2 MSL have passed the row is gone and the same SYN gets a cookie.
#[test]
fn a_syn_for_a_pair_in_time_wait_gets_no_cookie() {
    let mut a = made(1, 65536, 7);
    let mut b = passive_b2();
    b.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    a.connect(0, a_ends(), 0).unwrap();
    settle(&mut a, &mut b, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 10);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    b.listen(1, 80, Bound::Any).unwrap();
    accept(&mut b, 1, 10001, 300, 30);

    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    let syn = to_listener(10000, next.wrapping_add(100_000), 0, F_SYN);
    assert_eq!(
        b.take(&A_TO_B, &syn, Syns::Taken, 0, 1_000, 0),
        Arrived::Row(0)
    );
    let [(answer, 0)] = drain(&mut b, 1_000)[..] else {
        panic!("the TIME-WAIT row owes one segment");
    };
    assert_eq!(answer.fields.flags, F_ACK, "an ACK, not a cookie SYN,ACK");
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(b.rows[1].incarnation.state, State::Established);

    let after = 20 + 2 * fictionet_layer_tcp::MSL_MS + 1_000;
    assert_eq!(
        b.take(&A_TO_B, &syn, Syns::Taken, 0, after, 0),
        Arrived::Cookie
    );
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    let [(cookie, 0)] = drain(&mut b, after)[..] else {
        panic!("the port owes one cookie SYN,ACK");
    };
    assert_eq!(cookie.fields.flags, F_SYN | F_ACK);
    assert_eq!(cookie.fields.window, 0);
}

/// A port answers with cookies only while a connection it accepted is
/// open. Once the last one is aborted, a SYN to the port gets the CLOSED
/// reset (RFC 9293 3.10.7.1).
#[test]
fn the_port_stops_answering_when_its_last_connection_ends() {
    let mut host = busy_port();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10001, 200, 0, F_SYN),
            Syns::Taken,
            0,
            1,
            0
        ),
        Arrived::Cookie
    );
    assert_eq!(drain(&mut host, 1).len(), 1);

    host.rows[0].abort().unwrap();
    assert_eq!(host.rows[0].incarnation.state, State::Closed);
    let _ = drain(&mut host, 2);
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10002, 300, 0, F_SYN),
            Syns::Taken,
            0,
            3,
            0
        ),
        Arrived::Closed
    );
    let [(reset, 0)] = drain(&mut host, 3)[..] else {
        panic!("the SYN owes one reset");
    };
    assert_eq!(reset.fields.flags & (F_RST | F_SYN), F_RST);
    assert_eq!(reset.fields.destination_port, 10002);
}

/// A cookie is good in the 60 s epoch it was made and the next. A
/// confirmation 120 s after the cookie finds a row in LISTEN, is not
/// seated, and is reset as any ACK in LISTEN is (RFC 9293 3.10.7.2).
#[test]
fn a_confirmation_after_the_cookie_expired_is_reset() {
    let mut host = busy_port();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10001, 200, 0, F_SYN),
            Syns::Taken,
            0,
            1,
            0
        ),
        Arrived::Cookie
    );
    let [(cookie, 0)] = drain(&mut host, 1)[..] else {
        panic!("the port owes one cookie SYN,ACK");
    };
    host.listen(1, 80, Bound::Any).unwrap();
    let late = 1 + 120_000;
    let ack = to_listener(10001, 201, cookie.fields.sequence.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &ack, Syns::Taken, 0, late, 0),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::Listen);
    let [reset] = to_port(&drain(&mut host, late), 10001)[..] else {
        panic!("the late confirmation owes one reset");
    };
    assert_eq!(reset.fields.flags & (F_RST | F_SYN), F_RST);
}

/// A cookie carries one of four peer MSS values and never a larger one
/// than the peer gave. A SYN whose MSS is below the IPv4 table's 536 gets
/// no cookie: it takes the CLOSED reset. At 536 it gets a cookie.
#[test]
fn a_syn_below_the_mss_floor_gets_the_closed_reset() {
    let mut host = busy_port();
    let syn_with_mss = |source_port, mss| {
        let mut options = Summary::absent();
        options.mss = Some(mss);
        bytes_of(
            &A_TO_B,
            &Outgoing {
                source_port,
                destination_port: 80,
                sequence: 200,
                acknowledgment: 0,
                flags: F_SYN,
                window: 4096,
                urgent: 0,
                options,
            },
            &[],
        )
    };
    assert_eq!(
        host.take(&A_TO_B, &syn_with_mss(10001, 500), Syns::Taken, 0, 1, 0),
        Arrived::Closed
    );
    let [(reset, 0)] = drain(&mut host, 1)[..] else {
        panic!("the SYN owes one reset");
    };
    assert_eq!(reset.fields.flags & (F_RST | F_SYN), F_RST);
    assert_eq!(
        host.take(&A_TO_B, &syn_with_mss(10002, 536), Syns::Taken, 0, 2, 0),
        Arrived::Cookie
    );
    let [(cookie, 0)] = drain(&mut host, 2)[..] else {
        panic!("the port owes one cookie SYN,ACK");
    };
    assert_eq!(cookie.fields.flags, F_SYN | F_ACK);
}

/// An active OPEN of row `at` to `ends` on a device of IP MTU `mtu`.
fn connect_on(
    h: &mut Host,
    at: usize,
    ends: Ends,
    mtu: u32,
) -> fictionet_interface_streams::tcp::TcpHostAnswer {
    let (local_address, remote_address) = fictionet_layer_tcp::addresses_of(&ends.network);
    crate::common::on_device(h, mtu, |h| {
        h.host_call(
            0,
            fictionet_interface_streams::tcp::TcpHostCall::OpenActive {
                row: at,
                local_address,
                local_port: ends.local_port,
                remote_address,
                remote_port: ends.remote_port,
            },
        )
    })
}

/// An active OPEN on a device whose IP MTU leaves no room for a segment
/// (the IP and TCP headers fill it: MSS 0) is refused with insufficient
/// resources, as a listener refuses a SYN when the device leaves no room
/// (RFC 9293 section 3.7.1: a send MSS of 0 sends nothing). The row stays
/// CLOSED and owes nothing. One octet more opens with MSS 1, and every
/// larger MTU opens with the MTU less both headers, capped at the
/// network's largest segment. On IPv4 the boundary is 40 octets, on IPv6
/// 60; MTU 0 is the standalone default and opens.
#[test]
fn an_active_open_on_a_device_with_no_room_is_refused() {
    use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer};
    const A6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
    const B6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0002;
    let v6 = Ends {
        network: Network::V6 {
            source: A6,
            destination: B6,
        },
        local_port: 10000,
        remote_port: 80,
    };
    for (ends, ip_header) in [(a_ends(), 20u64), (v6, 40u64)] {
        let room = ip_header + 20;
        let max = segment::max_segment_len(&ends.network) as u64;
        let mtus = (0..=room as u32 + 3).chain([
            536,
            576,
            1280,
            1500,
            9000,
            65535,
            65536,
            65575,
            65576,
            u32::MAX,
        ]);
        for mtu in mtus {
            let mut a = made(1, 65536, 7);
            let answer = connect_on(&mut a, 0, ends, mtu);
            if mtu != 0 && u64::from(mtu) <= room {
                assert_eq!(
                    answer,
                    TcpHostAnswer::Refused(TcpError::InsufficientResources),
                    "mtu {mtu} leaves no room"
                );
                assert_eq!(a.rows[0].incarnation.state, State::Closed);
                assert!(drain(&mut a, 0).is_empty(), "mtu {mtu} owes nothing");
            } else {
                assert!(
                    matches!(answer, TcpHostAnswer::Named(_)),
                    "mtu {mtu} opens: {answer:?}"
                );
                assert_eq!(a.rows[0].incarnation.state, State::SynSent);
                let mss = if mtu == 0 {
                    fictionet_layer_tcp::device_mss(&ends.network, 0)
                } else {
                    (u64::from(mtu) - ip_header).min(max) - 20
                };
                assert!(mss > 0);
                assert_eq!(a.rows[0].incarnation.agreed.receive_mss, mss, "mtu {mtu}");
            }
        }
    }
}

/// The device's room is checked after every earlier refusal of an active
/// OPEN: on a device with no room, an OPEN another refusal answers gets
/// that refusal, as it does on a device with room.
#[test]
fn an_active_open_with_no_room_keeps_earlier_refusals() {
    use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer};
    // Mixed networks: invalid remote.
    let mut a = made(1, 65536, 7);
    let (local_address, _) = fictionet_layer_tcp::addresses_of(&A_TO_B);
    let mixed = fictionet_interface_streams::tcp::TcpHostCall::OpenActive {
        row: 0,
        local_address,
        local_port: 10000,
        remote_address: fictionet_core::Address::v6(2),
        remote_port: 80,
    };
    assert_eq!(
        crate::common::on_device(&mut a, 40, |a| a.host_call(0, mixed)),
        TcpHostAnswer::Refused(TcpError::InvalidRemote)
    );
    // No such row.
    assert_eq!(
        connect_on(&mut a, 5, a_ends(), 40),
        TcpHostAnswer::Refused(TcpError::InsufficientResources)
    );
    // The same ends open on another row.
    let mut a = made(2, 65536, 7);
    a.connect(0, a_ends(), 0).unwrap();
    assert_eq!(
        connect_on(&mut a, 1, a_ends(), 40),
        TcpHostAnswer::Refused(TcpError::ConnectionAlreadyExists)
    );
    // The row itself open.
    assert_eq!(
        connect_on(&mut a, 0, a_ends(), 40),
        TcpHostAnswer::Refused(TcpError::ConnectionAlreadyExists)
    );
    // Remote port 0.
    let mut a = made(1, 65536, 7);
    let unspecified = Ends {
        remote_port: 0,
        ..a_ends()
    };
    assert_eq!(
        connect_on(&mut a, 0, unspecified, 40),
        TcpHostAnswer::Refused(TcpError::RemoteSocketUnspecified)
    );
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
}

/// As `passive_b`, with room for a second record.
fn passive_b2() -> Host {
    let mut b = made(2, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    b
}

/// `h`'s TIME-WAIT record 0 has a listener beside it on `port`, record 1,
/// with record 0's Timestamps and Diffserv settings.
fn listen_beside(h: &mut Host, port: u16) {
    h.listen(1, port, Bound::Any).unwrap();
    let stamps = h.rows[0].settings.offer_timestamps;
    let tos = h.rows[0].settings.tos;
    h.rows[1].set_timestamps(stamps);
    h.rows[1].set_tos(tos);
}

/// The SYN went to the listener, record 1, and the TIME-WAIT record 0
/// ended (RFC 9293 3.6.1 MAY-2, RFC 6191: the hand-off).
fn handed(h: &Host) -> bool {
    (h.rows[0].incarnation.state == State::Closed)
        & (h.rows[1].incarnation.state == State::SynReceived)
}

/// RFC 6298 section 5.7: the SYN's timer expired with an RTO under three
/// seconds, so the RTO is three seconds when data begins: a text segment
/// sent right after the handshake goes again no sooner than 3 s later.
#[test]
fn rto_three_seconds_after_lost_syn_active() {
    let (mut a, iss) = active(0);
    // The SYN is lost: it goes again at 1 s.
    let again = drain(&mut a, 1_000);
    assert_eq!(again.len(), 1, "SYN again at 1 s");
    assert_eq!(again[0].0.fields.flags & F_SYN, F_SYN);
    let syn_ack = bytes_of(
        &B_TO_A,
        &from_b(5000, iss.wrapping_add(1), F_SYN | F_ACK, Summary::absent()),
        &[],
    );
    let _ = a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, 1_100, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    let _ = drain(&mut a, 1_100);
    let _ = crate::common::row_send(&mut a, 0, b"hello");
    let first: usize = drain(&mut a, 1_100).iter().map(|x| x.1).sum();
    assert_eq!(first, 5);
    for t in [2_100u64, 3_000, 4_099] {
        let n: usize = drain(&mut a, t).iter().map(|x| x.1).sum();
        assert_eq!(n, 0, "text went again at {t} ms, before 3 s");
    }
    let n: usize = drain(&mut a, 4_100).iter().map(|x| x.1).sum();
    assert_eq!(n, 5, "text goes again at 3 s");
}

/// The same on the passive side: B's SYN,ACK was lost once.
#[test]
fn rto_three_seconds_after_lost_syn_ack_passive() {
    let mut b = passive_b();
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 7000,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let _ = b.take(&A_TO_B, &bytes_of(&A_TO_B, &syn, &[]), Syns::Taken, 0, 0, 0);
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    let iss = got[0].0.fields.sequence;
    let again = drain(&mut b, 1_000);
    assert_eq!(again.len(), 1, "SYN,ACK again at 1 s");
    let ack = Outgoing {
        flags: F_ACK,
        sequence: 7001,
        acknowledgment: iss.wrapping_add(1),
        ..syn
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &ack, &[]),
        Syns::Taken,
        0,
        1_100,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    let _ = crate::common::row_send(&mut b, 0, b"hello");
    let first: usize = drain(&mut b, 1_100).iter().map(|x| x.1).sum();
    assert_eq!(first, 5);
    for t in [2_100u64, 3_000, 4_099] {
        let n: usize = drain(&mut b, t).iter().map(|x| x.1).sum();
        assert_eq!(n, 0, "text went again at {t} ms, before 3 s");
    }
    let n: usize = drain(&mut b, 4_100).iter().map(|x| x.1).sum();
    assert_eq!(n, 5, "text goes again at 3 s");
}

#[test]
fn passive_duplicate_syn_resends_the_original_syn_ack_at_the_paced_interval() {
    let mut listener = passive_b();
    let syn = bytes_of(
        &A_TO_B,
        &Outgoing {
            source_port: 10000,
            destination_port: 80,
            sequence: 7000,
            acknowledgment: 0,
            flags: F_SYN,
            window: 65535,
            urgent: 0,
            options: Summary::absent(),
        },
        &[],
    );
    let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0);
    let original = drain(&mut listener, 0);
    assert_eq!(original.len(), 1);
    assert_eq!(original[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
    let fields = original[0].0.fields;
    assert!(listener.rows[0].incarnation.karn.active);

    for now in [100, 599, 600] {
        let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, now, 0);
        let replies = drain(&mut listener, now);
        assert_eq!(listener.rows[0].incarnation.state, State::SynReceived);
        assert!(!listener.rows[0].incarnation.karn.active);
        if now == 599 {
            assert!(replies.is_empty());
        } else {
            assert_eq!(replies.len(), 1);
            assert_eq!(replies[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
            assert_eq!(replies[0].0.fields.sequence, fields.sequence);
            assert_eq!(replies[0].0.fields.acknowledgment, fields.acknowledgment);
        }
    }

    assert!(drain(&mut listener, 1000).is_empty());
    assert!(drain(&mut listener, 1599).is_empty());
    let timed_retry = drain(&mut listener, 1600);
    assert_eq!(timed_retry.len(), 1);
    assert_eq!(
        timed_retry[0].0.fields.flags & (F_SYN | F_ACK),
        F_SYN | F_ACK
    );
    let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, 2_200, 0);
    let pending = listener.rows[0].incarnation;
    assert_eq!(pending.send.next, pending.send.iss);
    assert!(!pending.ack_owed);
    let completion = from_a(
        fields.acknowledgment,
        fields.sequence.wrapping_add(1),
        F_ACK,
        Summary::absent(),
    );
    let _ = listener.take(&A_TO_B, &completion, Syns::Taken, 0, 2_200, 0);
    let established = listener.rows[0].incarnation;
    assert_eq!(established.state, State::Established);
    assert_eq!(established.send.una, established.send.max);
    assert_eq!(established.send.next, established.send.max);
    assert!(!established.ack_owed);
    assert!(drain(&mut listener, 2_200).is_empty());
}

#[test]
fn passive_retry_caps_the_initial_window_when_the_second_syn_ack_is_sent() {
    let syn = from_a(7000, 0, F_SYN, Summary::absent());
    for send_retry in [false, true] {
        let mut listener = passive_b();
        let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0);
        let first = drain(&mut listener, 0);
        assert_eq!(first.len(), 1);
        let fields = first[0].0.fields;
        let initial = listener.rows[0].incarnation.congestion;
        assert!(initial.cwnd > initial.mss);

        let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, 100, 0);
        let pending = listener.rows[0].incarnation;
        assert_eq!(pending.send.next, pending.send.iss);
        assert_eq!(pending.congestion, initial);
        if send_retry {
            let retry = drain(&mut listener, 100);
            assert_eq!(retry.len(), 1);
            assert_eq!(retry[0].0.fields.flags, F_SYN | F_ACK);
            assert_eq!(retry[0].0.fields.sequence, fields.sequence);
        }

        let ack = from_a(
            fields.acknowledgment,
            fields.sequence.wrapping_add(1),
            F_ACK,
            Summary::absent(),
        );
        let _ = listener.take(&A_TO_B, &ack, Syns::Taken, 0, 101, 0);
        let established = listener.rows[0].incarnation;
        assert_eq!(established.state, State::Established);
        assert_eq!(
            established.congestion.cwnd,
            if send_retry {
                initial.mss
            } else {
                initial.cwnd
            }
        );
        assert!(drain(&mut listener, 101).is_empty());
    }
}

#[test]
fn blocked_passive_retry_sends_only_the_owed_ack_until_the_next_timeout() {
    let mut listener = passive_b();
    let syn = from_a(7000, 0, F_SYN, Summary::absent());
    let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, 1, 0);
    let first = drain(&mut listener, 1);
    assert_eq!(first.len(), 1);
    let first = first[0].0.fields;
    assert_eq!(first.flags, F_SYN | F_ACK);

    let retry = listener.rows[0].incarnation.retrans;
    let cutoff = retry.retry_since + retry.r2_syn_ms;
    let deadline = loop {
        let due = listener.rows[0].incarnation.timers.retransmit;
        if due >= cutoff {
            break due;
        }
        let resent = drain(&mut listener, due);
        assert_eq!(resent.len(), 1);
        assert_eq!(resent[0].0.fields.sequence, first.sequence);
        assert_eq!(resent[0].0.fields.flags, F_SYN | F_ACK);
    };
    assert!(cutoff + 500 < deadline);
    let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, cutoff, 0);
    let pending = listener.rows[0].incarnation;
    assert_eq!(pending.send.next, pending.send.iss);
    assert!(pending.send.next < pending.send.max);
    assert!(!pending.ack_owed);
    assert!(drain(&mut listener, cutoff).is_empty());

    let ordinary = from_a(6999, first.sequence, F_ACK, Summary::absent());
    let _ = listener.take(&A_TO_B, &ordinary, Syns::Taken, 0, cutoff + 500, 0);
    assert!(listener.rows[0].incarnation.ack_owed);
    let out = drain(&mut listener, cutoff + 500);
    assert_eq!(out.len(), 1);
    let (ack, text) = &out[0];
    assert_eq!((ack.fields.flags, *text), (F_ACK, 0));
    assert_eq!(
        ack.fields.sequence,
        fictionet_layer_tcp::wire(pending.send.max)
    );
    assert_eq!(ack.fields.acknowledgment, first.acknowledgment);
    let after = listener.rows[0].incarnation;
    assert!(!after.ack_owed);
    assert_eq!(after.send.next, pending.send.iss);
    assert_eq!(after.timers.retransmit, deadline);
    assert_eq!(after.state, State::SynReceived);
    assert!(drain(&mut listener, deadline).is_empty());
    assert_eq!(listener.rows[0].incarnation.state, State::Listen);
}

/// A duplicate SYN after R2 has passed, before the next timer expiry: the
/// SYN,ACK it asks for is held by the retransmission limit, no acknowledgment
/// is owed, so the pull sends nothing and clears `owes`. The row stays in
/// SYN-RECEIVED with SND.NXT at ISS below SND.MAX until the timer closes it.
#[test]
fn held_passive_retry_sends_nothing_and_is_not_ready() {
    let mut listener = passive_b();
    let syn = from_a(7000, 0, F_SYN, Summary::absent());
    let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, 1, 0);
    let first = drain(&mut listener, 1);
    assert_eq!(first.len(), 1);
    assert_eq!(first[0].0.fields.flags, F_SYN | F_ACK);
    let retry = listener.rows[0].incarnation.retrans;
    let cutoff = retry.retry_since + retry.r2_syn_ms;
    let deadline = loop {
        let due = listener.rows[0].incarnation.timers.retransmit;
        if due >= cutoff {
            break due;
        }
        assert_eq!(drain(&mut listener, due).len(), 1);
    };
    assert!(cutoff < deadline);
    let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, cutoff, 0);
    let asked = &listener.rows[0];
    assert!(asked.owes, "the duplicate SYN asks for the SYN,ACK again");
    assert_eq!(asked.incarnation.send.next, asked.incarnation.send.iss);
    assert!(!asked.incarnation.ack_owed);
    assert!(drain(&mut listener, cutoff).is_empty());
    let held = &listener.rows[0];
    assert_eq!(held.incarnation.state, State::SynReceived);
    assert!(!held.owes, "nothing is ready to send");
    assert_eq!(
        held.incarnation.cold_mask & 0x04,
        0,
        "and nothing is deferred"
    );
    assert_eq!(held.incarnation.send.una, held.incarnation.send.iss);
    assert_eq!(held.incarnation.send.next, held.incarnation.send.iss);
    assert!(held.incarnation.send.iss < held.incarnation.send.max);
    assert!(!held.incarnation.ack_owed);
    assert!(matches!(
        held.incarnation.send_cold.first_syn_ack,
        fictionet_layer_tcp::FirstSynAck::Gone
    ));
    assert_eq!(held.incarnation.timers.retransmit, deadline);
    // Later pulls before the deadline send nothing either.
    assert!(drain(&mut listener, deadline - 1).is_empty());
    assert_eq!(listener.rows[0].incarnation.state, State::SynReceived);
    assert!(drain(&mut listener, deadline).is_empty());
    assert_eq!(listener.rows[0].incarnation.state, State::Listen);
}

/// `sent` for a SYN,ACK that repeats one already on the wire changes the
/// congestion state: the window drops to one SMSS and the ECN boundary moves
/// to the data end. The first SYN,ACK changes neither.
#[test]
fn repeated_syn_ack_send_caps_the_window_and_moves_the_ecn_boundary() {
    let syn = from_a(7000, 0, F_SYN, Summary::absent());
    let mut listener = passive_b();
    let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0);
    let before_first = listener.rows[0].incarnation;
    assert_eq!(drain(&mut listener, 0).len(), 1);
    let initial = listener.rows[0].incarnation;
    assert_eq!(initial.congestion.cwnd, before_first.congestion.cwnd);
    assert_eq!(initial.ecn.reduced_until, before_first.ecn.reduced_until);
    assert!(initial.congestion.cwnd > initial.congestion.mss);

    let _ = listener.take(&A_TO_B, &syn, Syns::Taken, 0, 100, 0);
    let pending = listener.rows[0].incarnation;
    assert_eq!(pending.congestion, initial.congestion);
    assert_eq!(pending.ecn.reduced_until, initial.ecn.reduced_until);
    let retry = drain(&mut listener, 100);
    assert_eq!(retry.len(), 1);
    assert_eq!(retry[0].0.fields.flags, F_SYN | F_ACK);
    let after = listener.rows[0].incarnation;
    assert_eq!(after.congestion.cwnd, pending.congestion.mss);
    assert!(after.congestion.cwnd < pending.congestion.cwnd);
    assert_eq!(after.congestion.mss, pending.congestion.mss);
    assert!(after.ecn.reduced_until > pending.ecn.reduced_until);
    assert_eq!(after.ecn.reduced_until, after.send.max);
}

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    for _ in 0..1000 {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, 0, now, 0);
            moved = true;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, 0, now, 0);
            moved = true;
        }
        if !moved {
            return;
        }
    }
}

/// RFC 6191 section 2: the previous incarnation used Timestamps; a SYN
/// without a Timestamps option (so Timestamps would not be enabled for
/// the new incarnation) whose sequence number is past the peer's FIN is
/// honored: it is handed to the listener, which answers with a SYN,ACK.
#[test]
fn time_wait_reopen_by_syn_without_timestamps() {
    let mut a = made(1, 65536, 7);
    let mut b = passive_b2();
    b.rows[0].set_timestamps(true);
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        },
        0,
    )
    .unwrap();
    a.rows[0].set_timestamps(true);
    settle(&mut a, &mut b, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(
        b.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 10);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    listen_beside(&mut b, 80);
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: next.wrapping_add(100_000),
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let donor_advice = b.rows[0].incarnation.retrans.negative_advice_owed;
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &syn, &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert!(handed(&b));
    assert_eq!(
        b.rows[0].incarnation.retrans.negative_advice_owed, donor_advice,
        "the TIME-WAIT donor's advice bit is unchanged by the arrival"
    );
    assert!(
        !b.rows[1].incarnation.retrans.negative_advice_owed,
        "the seated SYN-RECEIVED row owes no advice"
    );
    let got = drain(&mut b, 1_000);
    assert!(
        got.iter()
            .any(|(d, _)| d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK),
        "a SYN,ACK answers the SYN"
    );
}

/// An established connection closed by the selected end. The listener
/// offers Timestamps and the active peer controls whether they were agreed.
/// Each host has room for a listener beside the TIME-WAIT record
/// (`listen_beside`).
fn closed_after_timestamp_offer(b_first: bool, peer_offered: bool) -> (Host, Host) {
    let mut a = made(2, 65536, 7);
    let mut b = passive_b2();
    b.rows[0].set_timestamps(true);
    b.rows[0].set_tos(0x28);
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        },
        0,
    )
    .unwrap();
    a.rows[0].set_timestamps(peer_offered);
    settle(&mut a, &mut b, 0);
    let expected = if peer_offered {
        fictionet_layer_tcp::Stamps::On
    } else {
        fictionet_layer_tcp::Stamps::Off
    };
    assert_eq!(b.rows[0].incarnation.agreed.stamps, expected);
    assert_eq!(a.rows[0].incarnation.agreed.stamps, expected);
    if b_first {
        b.rows[0].close().unwrap();
        settle(&mut a, &mut b, 10);
        a.rows[0].close().unwrap();
    } else {
        a.rows[0].close().unwrap();
        settle(&mut a, &mut b, 10);
        b.rows[0].close().unwrap();
    }
    settle(&mut a, &mut b, 20);
    (a, b)
}

fn set_timestamp_offer(host: &mut Host, now: u64, enabled: bool) {
    set_timestamp_offer_at(host, 0, now, enabled);
}

fn set_timestamp_offer_at(host: &mut Host, row: usize, now: u64, enabled: bool) {
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};

    let name = TcpName {
        row,
        generation: host.rows[row].generation,
    };
    assert_eq!(
        host.host_call(
            now,
            TcpHostCall::Set {
                name,
                setting: TcpSetting::Timestamps(enabled),
            },
        ),
        TcpHostAnswer::Taken,
    );
}

#[test]
fn timestamp_setting_after_active_syn_keeps_its_retry_and_negotiation() {
    for initial in [false, true] {
        let mut a = made(1, 65536, 7);
        let mut b = passive_b();
        set_timestamp_offer(&mut b, 0, true);
        a.connect(
            0,
            Ends {
                network: A_TO_B,
                local_port: 10000,
                remote_port: 80,
            },
            0,
        )
        .unwrap();
        set_timestamp_offer(&mut a, 0, initial);

        let first = drain(&mut a, 0);
        assert_eq!(first.len(), 1);
        assert_eq!(first[0].0.options.timestamps.is_some(), initial);
        set_timestamp_offer(&mut a, 1, !initial);

        let retry_at = a.rows[0].incarnation.timers.retransmit;
        let retry = drain(&mut a, retry_at);
        assert_eq!(retry.len(), 1);
        assert_eq!(retry[0].0.fields.sequence, first[0].0.fields.sequence);
        assert_eq!(retry[0].0.options.timestamps.is_some(), initial);

        let mut options = Summary::absent();
        options.timestamps = Some(segment::Timestamps { value: 25, echo: 0 });
        let syn_ack = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: 7000,
            acknowledgment: first[0].0.fields.sequence.wrapping_add(1),
            flags: F_SYN | F_ACK,
            window: 65535,
            urgent: 0,
            options,
        };
        let _ = a.take(
            &B_TO_A,
            &bytes_of(&B_TO_A, &syn_ack, &[]),
            Syns::Taken,
            0,
            retry_at + 1,
            0,
        );
        assert_eq!(a.rows[0].incarnation.state, State::Established);
        assert_eq!(
            a.rows[0].incarnation.agreed.stamps,
            if initial {
                fictionet_layer_tcp::Stamps::On
            } else {
                fictionet_layer_tcp::Stamps::Off
            },
        );
        assert_eq!(a.rows[0].settings.offer_timestamps, !initial);
    }
}

#[test]
fn timestamp_setting_between_time_wait_arrivals_changes_reuse() {
    let (_, mut b) = closed_after_timestamp_offer(true, true);
    listen_beside(&mut b, 80);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    let deadline = b.rows[0].incarnation.timers.time_wait;
    let syn = time_wait_syn(
        &b,
        -1,
        Some(b.rows[0].incarnation.ts_recent.wrapping_add(1)),
    );

    set_timestamp_offer_at(&mut b, 1, 1000, false);
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1001, 0);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(b.rows[0].incarnation.timers.time_wait, deadline);
    assert!(drain(&mut b, 1001).is_empty());

    set_timestamp_offer_at(&mut b, 1, 1002, true);
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1003, 0);
    assert!(handed(&b));
    let replies = drain(&mut b, 1003);
    assert!(replies.iter().any(|(d, _)| {
        d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK && d.options.timestamps.is_some()
    }));
}

#[test]
fn releasing_a_time_wait_connection_invalidates_its_name_and_prevents_reopen() {
    use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName};

    let (_, mut host) = closed_after_timestamp_offer(true, true);
    listen_beside(&mut host, 80);
    let row = &host.rows[0];
    assert_eq!(row.incarnation.state, State::TimeWait);
    let seq = fictionet_layer_tcp::wire(row.incarnation.recv.next).wrapping_add(100_000);
    let deadline = row.incarnation.timers.time_wait;
    let name = TcpName {
        row: 0,
        generation: row.generation,
    };
    let mut options = Summary::absent();
    options.timestamps = Some(segment::Timestamps {
        value: row.incarnation.ts_recent.wrapping_add(1_000),
        echo: 0,
    });
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };

    assert_eq!(
        host.host_call(900, TcpHostCall::Release { name }),
        TcpHostAnswer::Taken
    );
    assert_eq!(host.status(name), None);
    assert!(host.send_room(name).is_none());
    assert_eq!(host.readable(name), (&[][..], &[][..]));
    for call in [
        TcpHostCall::Release { name },
        TcpHostCall::ReceiveRead { name, count: 0 },
        TcpHostCall::Abort { name },
    ] {
        assert_eq!(
            host.host_call(900, call),
            TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist)
        );
    }

    let _ = host.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &syn, &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert_eq!(host.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(host.rows[0].incarnation.timers.time_wait, deadline);
    assert_eq!(host.rows[1].incarnation.state, State::Listen);
    assert!(
        drain(&mut host, 1_000)
            .iter()
            .all(|(d, _)| d.fields.flags & F_SYN == 0)
    );
}

/// The fresh SYN is handed to the listener, which negotiates Timestamps
/// and keeps its configured Diffserv octet.
#[test]
fn time_wait_reopen_keeps_the_listener_settings() {
    let (_, mut b) = closed_after_timestamp_offer(true, true);
    listen_beside(&mut b, 80);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    let mut options = Summary::absent();
    options.timestamps = Some(segment::Timestamps {
        value: b.rows[0].incarnation.ts_recent.wrapping_add(1_000),
        echo: 0,
    });
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: next.wrapping_add(100_000),
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &syn, &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert!(handed(&b));
    assert_eq!(
        b.rows[1].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    assert_eq!(
        b.rows[1].settings.tos, 0x28,
        "the listener keeps the configured TOS"
    );
    let got = drain(&mut b, 1_000);
    assert!(
        got.iter()
            .any(|(d, _)| d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK
                && d.options.timestamps.is_some()),
        "a SYN,ACK with Timestamps answers the SYN"
    );
}

/// Where both incarnations use Timestamps, a newer timestamp suffices.
/// An equal timestamp still requires a sequence number past the peer FIN.
#[test]
fn time_wait_reopen_uses_timestamp_before_sequence() {
    for (timestamp_advance, sequence_delta, reopens) in
        [(1, -2, true), (1, -1, true), (0, -1, false), (0, 0, true)]
    {
        let (_, mut b) = closed_after_timestamp_offer(true, true);
        listen_beside(&mut b, 80);
        assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
        let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
        let mut options = Summary::absent();
        options.timestamps = Some(segment::Timestamps {
            value: b.rows[0]
                .incarnation
                .ts_recent
                .wrapping_add(timestamp_advance),
            echo: 0,
        });
        let syn = Outgoing {
            source_port: 10000,
            destination_port: 80,
            sequence: next.wrapping_add_signed(sequence_delta),
            acknowledgment: 0,
            flags: F_SYN,
            window: 65535,
            urgent: 0,
            options,
        };
        let _ = b.take(
            &A_TO_B,
            &bytes_of(&A_TO_B, &syn, &[]),
            Syns::Taken,
            0,
            1_000,
            0,
        );
        assert_eq!(
            handed(&b),
            reopens,
            "timestamp advance {timestamp_advance}, sequence delta {sequence_delta}"
        );
        if !reopens {
            assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
        }
        if reopens {
            assert_eq!(
                b.rows[1].incarnation.agreed.stamps,
                fictionet_layer_tcp::Stamps::On
            );
            let got = drain(&mut b, 1_000);
            assert!(got.iter().any(|(d, _)| {
                d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK && d.options.timestamps.is_some()
            }));
        }
    }
}

/// RFC 6191 section 2: whether Timestamps "would be enabled for the new
/// incarnation" is the row's own Timestamps setting, whoever opened it. The
/// actively opened row offered Timestamps, so a SYN with an older TSval is
/// silently dropped even with a sequence number past the peer's FIN.
#[test]
fn time_wait_active_row_with_offer_refuses_older_tsval() {
    let (mut a, _) = closed_after_timestamp_offer(false, true);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let deadline = a.rows[0].incarnation.timers.time_wait;
    let next = fictionet_layer_tcp::wire(a.rows[0].incarnation.recv.next);
    let mut options = Summary::absent();
    options.timestamps = Some(segment::Timestamps {
        value: a.rows[0].incarnation.ts_recent.wrapping_sub(1_000),
        echo: 0,
    });
    let syn = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: next.wrapping_add(100_000),
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    let _ = a.take(
        &B_TO_A,
        &bytes_of(&B_TO_A, &syn, &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(a.rows[0].incarnation.timers.time_wait, deadline);
    assert!(drain(&mut a, 1_000).is_empty());
}

/// The listener offered Timestamps, so the reopened connection would use
/// them: a SYN with an older TSval is not honored (RFC 6191 section 2) and
/// the row stays in TIME-WAIT.
#[test]
fn time_wait_reopen_listener_with_timestamps_refuses_older_tsval() {
    let (_, mut b) = closed_after_timestamp_offer(true, true);
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    let mut options = Summary::absent();
    options.timestamps = Some(segment::Timestamps {
        value: b.rows[0].incarnation.ts_recent.wrapping_sub(1_000),
        echo: 0,
    });
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: next.wrapping_add(100_000),
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &syn, &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    assert!(drain(&mut b, 1_000).is_empty());
}

fn time_wait_syn(row: &Host, sequence_delta: i32, timestamp: Option<u32>) -> Vec<u8> {
    let mut options = Summary::absent();
    options.timestamps = timestamp.map(|value| segment::Timestamps { value, echo: 0 });
    let next = fictionet_layer_tcp::wire(row.rows[0].incarnation.recv.next);
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: next.wrapping_add_signed(sequence_delta),
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    bytes_of(&A_TO_B, &syn, &[])
}

#[test]
fn time_wait_reopen_can_begin_timestamp_negotiation_without_sequence_advance() {
    let (_, mut b) = closed_after_timestamp_offer(true, false);
    listen_beside(&mut b, 80);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    let syn = time_wait_syn(&b, -2, Some(100));
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1_000, 0);

    assert!(handed(&b));
    assert_eq!(
        b.rows[1].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    let replies = drain(&mut b, 1_000);
    assert!(replies.iter().any(|(d, _)| {
        d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK && d.options.timestamps.is_some()
    }));
}

#[test]
fn time_wait_reopen_without_new_timestamps_uses_sequence() {
    for old_timestamps in [false, true] {
        let (_, mut b) = closed_after_timestamp_offer(true, old_timestamps);
        listen_beside(&mut b, 80);
        assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
        let syn = time_wait_syn(&b, 0, None);
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1_000, 0);

        assert!(handed(&b));
        assert_eq!(
            b.rows[1].incarnation.agreed.stamps,
            fictionet_layer_tcp::Stamps::Off
        );
        let replies = drain(&mut b, 1_000);
        assert!(replies.iter().any(|(d, _)| {
            d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK && d.options.timestamps.is_none()
        }));
    }
}

#[test]
fn time_wait_stale_syn_without_new_timestamps_is_silent() {
    for old_timestamps in [false, true] {
        let (_, mut b) = closed_after_timestamp_offer(true, old_timestamps);
        assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
        let deadline = b.rows[0].incarnation.timers.time_wait;
        let syn = time_wait_syn(&b, -1, None);
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1_000, 0);

        assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
        assert_eq!(b.rows[0].incarnation.timers.time_wait, deadline);
        assert!(drain(&mut b, 1_000).is_empty());
    }
}

/// RFC 6191 section 2, both incarnations with Timestamps: a SYN whose TSval
/// is older and whose sequence number is not past the peer's FIN meets no
/// branch: "Otherwise, silently drop the incoming SYN segment, thus leaving
/// the previous incarnation of the connection in the TIME-WAIT state". No
/// ACK and no challenge ACK goes out.
#[test]
fn time_wait_older_tsval_and_old_sequence_is_silent() {
    let (_, mut b) = closed_after_timestamp_offer(true, true);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    let deadline = b.rows[0].incarnation.timers.time_wait;
    let older = b.rows[0].incarnation.ts_recent.wrapping_sub(1_000);
    let syn = time_wait_syn(&b, -1, Some(older));
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1_000, 0);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(b.rows[0].incarnation.timers.time_wait, deadline);
    assert!(drain(&mut b, 1_000).is_empty());
}

/// RFC 6191 section 2 with the row's own setting: the actively opened row
/// offered Timestamps, so a SYN with a newer TSval is honored whatever its
/// sequence number: it is handed to the listener on the row's port, whose
/// SYN,ACK carries Timestamps.
#[test]
fn time_wait_active_row_with_offer_honors_newer_tsval() {
    let (mut a, _) = closed_after_timestamp_offer(false, true);
    listen_beside(&mut a, 10000);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let next = fictionet_layer_tcp::wire(a.rows[0].incarnation.recv.next);
    let mut options = Summary::absent();
    options.timestamps = Some(segment::Timestamps {
        value: a.rows[0].incarnation.ts_recent.wrapping_add(1_000),
        echo: 0,
    });
    let syn = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: next.wrapping_sub(1),
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    let _ = a.take(
        &B_TO_A,
        &bytes_of(&B_TO_A, &syn, &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert!(handed(&a));
    let replies = drain(&mut a, 1_000);
    assert!(replies.iter().any(|(d, _)| {
        d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK && d.options.timestamps.is_some()
    }));
}

/// A listener's SYN,ACK carries the Timestamps option exactly when the
/// listener offers Timestamps and the SYN carried the option (RFC 7323
/// section 3.2; RFC 6191 section 2 reads "would be enabled" from it).
#[test]
fn listener_syn_ack_timestamps_follow_the_offer_and_the_syn() {
    for offer in [false, true] {
        for syn_stamps in [false, true] {
            let mut b = passive_b();
            b.rows[0].set_timestamps(offer);
            let mut options = Summary::absent();
            if syn_stamps {
                options.timestamps = Some(segment::Timestamps { value: 77, echo: 0 });
            }
            let syn = Outgoing {
                source_port: 10000,
                destination_port: 80,
                sequence: 5000,
                acknowledgment: 0,
                flags: F_SYN,
                window: 65535,
                urgent: 0,
                options,
            };
            let _ = b.take(
                &A_TO_B,
                &bytes_of(&A_TO_B, &syn, &[]),
                Syns::Taken,
                0,
                10,
                0,
            );
            assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
            let replies = drain(&mut b, 10);
            let syn_ack = replies
                .iter()
                .find(|(d, _)| d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK)
                .expect("a SYN,ACK answers the SYN");
            assert_eq!(
                syn_ack.0.options.timestamps.is_some(),
                offer && syn_stamps,
                "offer {offer}, SYN with Timestamps {syn_stamps}"
            );
        }
    }
}

/// RFC 9293 section 3.10.7.4, second check, SYN-RECEIVED: "If this
/// connection was initiated with an active OPEN (i.e., came from SYN-SENT
/// state), then the connection was refused; signal the user "connection
/// refused"". A met B's SYN in SYN-SENT (simultaneous open); B's reset
/// then refuses the connection.
#[test]
fn reset_in_active_syn_received_reports_refused() {
    let (mut a, _) = active(0);
    let syn = bytes_of(&B_TO_A, &from_b(5000, 0, F_SYN, Summary::absent()), &[]);
    let _ = a.take(&B_TO_A, &syn, Syns::Taken, 0, 10, 0);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let _ = drain(&mut a, 10);
    let rst = bytes_of(
        &B_TO_A,
        &from_b(5001, 0, fictionet_layer_tcp::RST, Summary::absent()),
        &[],
    );
    let _ = a.take(&B_TO_A, &rst, Syns::Taken, 0, 20, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert_eq!(format!("{:?}", a.rows[0].take_report()), "Some(Refused)");
}

const F_RST: u8 = 0x04;

/// A SYN,ACK for A's SYN from `active`, with these options.
fn syn_ack_for(iss: u32, options: Summary) -> Vec<u8> {
    bytes_of(
        &B_TO_A,
        &from_b(5000, iss.wrapping_add(1), F_SYN | F_ACK, options),
        &[],
    )
}

/// An effective send MSS of 0 (RFC 9293 section 3.7.1) leaves no room for
/// text: the connection could never send. A peer's MSS option counts at
/// least `MIN_SEND_MSS`, so only this end's own device leaves none: a
/// SYN,ACK to a row opened on a device MTU of 40 (local MSS 0) is answered
/// with a reset `<SEQ=SEG.ACK><CTL=RST>` and the user told.
#[test]
fn syn_ack_leaving_no_send_room_is_reset_and_reported() {
    let (mut a, syn) = active_syn_on_device(40, false);
    let iss = syn.fields.sequence;
    let mut options = Summary::absent();
    options.mss = Some(0);
    let _ = a.take(&B_TO_A, &syn_ack_for(iss, options), Syns::Taken, 0, 10, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        a.rows[0].take_report(),
        Some(fictionet_layer_tcp::Report::Aborted)
    );
    let got = drain(&mut a, 10);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_RST | F_SYN), F_RST);
    assert_eq!(got[0].0.fields.sequence, iss.wrapping_add(1));
}

/// The same when this end's MSS of 12 (a device MTU of 52) leaves no room
/// beside the twelve octets of the Timestamps option every segment then
/// carries.
#[test]
fn syn_ack_with_local_mss_twelve_and_timestamps_is_reset_and_reported() {
    let (mut a, syn) = active_syn_on_device(52, true);
    let iss = syn.fields.sequence;
    let tsval = syn.options.timestamps.expect("SYN offers Timestamps").value;
    let mut options = Summary::absent();
    options.mss = Some(1460);
    options.timestamps = Some(segment::Timestamps {
        value: 1,
        echo: tsval,
    });
    let _ = a.take(&B_TO_A, &syn_ack_for(iss, options), Syns::Taken, 0, 10, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        a.rows[0].take_report(),
        Some(fictionet_layer_tcp::Report::Aborted)
    );
    let got = drain(&mut a, 10);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_RST | F_SYN), F_RST);
}

/// That reset is a segment of the connection the row had, and leaves with the
/// type of service of the connection (RFC 9293 section 3.9.1.9, SHLD-22).
#[test]
fn a_reset_that_closes_syn_sent_has_the_connections_type_of_service() {
    let (mut a, syn) = active_syn_on_device(52, true);
    a.rows[0].settings.tos = 0x10;
    let mut options = Summary::absent();
    options.timestamps = Some(segment::Timestamps { value: 1, echo: 0 });
    let syn_ack = syn_ack_for(syn.fields.sequence, options);
    let _ = a.take(&B_TO_A, &syn_ack, Syns::Taken, 0xb8, 10, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    let reset = a.prepare(10).expect("the reset is owed");
    assert_eq!(reset.requested.tos, 0x10);
}

/// A SYN without ACK in SYN-SENT (simultaneous open) making the send MSS 0
/// (Timestamps beside this end's MSS of 12, a device MTU of 52) is
/// answered with `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`. It is not a
/// SYN,ACK with an acceptable ACK, so it is no cause to abort: the row
/// stays in SYN-SENT, unchanged, nothing is reported, and the peer's real
/// SYN,ACK without Timestamps still opens the connection.
#[test]
fn simultaneous_syn_leaving_no_send_room_is_reset_and_row_stays_syn_sent() {
    let (mut a, first) = active_syn_on_device(52, true);
    let iss = first.fields.sequence;
    let mut options = Summary::absent();
    options.mss = Some(0);
    options.timestamps = Some(segment::Timestamps { value: 1, echo: 0 });
    let syn = bytes_of(&B_TO_A, &from_b(5000, 0, F_SYN, options), &[]);
    let _ = a.take(&B_TO_A, &syn, Syns::Taken, 0, 10, 0);
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_eq!(a.rows[0].take_report(), None);
    let got = drain(&mut a, 10);
    assert_eq!(got.len(), 1);
    assert_eq!(
        got[0].0.fields.flags & (F_RST | F_SYN | F_ACK),
        F_RST | F_ACK
    );
    assert_eq!(got[0].0.fields.acknowledgment, 5001);
    let mut options = Summary::absent();
    options.mss = Some(1460);
    let _ = a.take(&B_TO_A, &syn_ack_for(iss, options), Syns::Taken, 0, 20, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 12);
}

/// A SYN,ACK with MSS 0 whose ACK is not acceptable (here ISS + 2, above
/// SND.NXT) gets `<SEQ=SEG.ACK><CTL=RST>` and is discarded (RFC 9293
/// section 3.10.7.3): the row stays in SYN-SENT and nothing is reported.
#[test]
fn syn_ack_with_mss_zero_and_bad_ack_is_reset_and_row_stays_syn_sent() {
    let (mut a, iss) = active(0);
    let mut options = Summary::absent();
    options.mss = Some(0);
    let bad = bytes_of(
        &B_TO_A,
        &from_b(5000, iss.wrapping_add(2), F_SYN | F_ACK, options),
        &[],
    );
    let _ = a.take(&B_TO_A, &bad, Syns::Taken, 0, 10, 0);
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_eq!(a.rows[0].take_report(), None);
    let got = drain(&mut a, 10);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_RST | F_SYN), F_RST);
    assert_eq!(got[0].0.fields.sequence, iss.wrapping_add(2));
}

/// A SYN to a listener on a device MTU of 40 (local MSS 0) is answered
/// with a reset; the listener keeps listening (no connection was made, so
/// nothing is reported).
#[test]
fn listen_syn_on_a_device_leaving_no_send_room_is_reset() {
    let mut b = passive_b();
    let mut options = Summary::absent();
    options.mss = Some(0);
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 7000,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &syn, &[]),
        Syns::Taken,
        0,
        0,
        40,
    );
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert_eq!(b.rows[0].take_report(), None);
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(
        got[0].0.fields.flags & (F_RST | F_SYN | F_ACK),
        F_RST | F_ACK
    );
    assert_eq!(got[0].0.fields.acknowledgment, 7001);
}

/// The send room is the device's: an MTU of 40 leaves a local MSS of 0, one
/// of 52 a local MSS of 12, which Timestamps fill. A peer's MSS of 0 counts
/// as `MIN_SEND_MSS` and leaves room.
#[test]
fn listen_defers_syn_only_if_the_reset_queue_is_full_and_send_room_is_zero() {
    for (mss, mtu, offer_timestamps, needs_reset) in [
        (1460, 40, false, true),
        (1460, 52, true, true),
        (1460, 52, false, false),
        (1460, 53, true, false),
        (0, 1500, true, false),
    ] {
        let mut b = passive_b();
        b.rows[0].set_timestamps(offer_timestamps);
        let syn = Outgoing {
            source_port: 10000,
            destination_port: 80,
            sequence: 7000,
            acknowledgment: 0,
            flags: F_SYN,
            window: 65535,
            urgent: 0,
            options: Summary {
                mss: Some(mss),
                timestamps: Some(segment::Timestamps { value: 1, echo: 0 }),
                ..Summary::absent()
            },
        };
        let to_closed = bytes_of(
            &A_TO_B,
            &Outgoing {
                destination_port: 81,
                ..syn
            },
            &[],
        );
        for _ in 0..RESETS {
            assert_eq!(
                b.take(&A_TO_B, &to_closed, Syns::Taken, 0, 0, 0),
                Arrived::Closed
            );
        }
        assert_eq!(b.owed_len, RESETS);

        let packet = bytes_of(&A_TO_B, &syn, &[]);
        let arrived = b.take(&A_TO_B, &packet, Syns::Taken, 0, 0, mtu);
        if needs_reset {
            assert_eq!(arrived, Arrived::Untaken);
            assert_eq!(b.rows[0].incarnation.state, State::Listen);
            assert_eq!(b.owed_len, RESETS);
            let mut out = [0; 60];
            assert!(crate::common::pull(&mut b, &mut out, 0).is_some());
            assert_eq!(
                b.take(&A_TO_B, &packet, Syns::Taken, 0, 0, mtu),
                Arrived::Row(0)
            );
            assert_eq!(b.rows[0].incarnation.state, State::Listen);
            assert_eq!(b.rows[0].take_report(), None);
            let replies = drain(&mut b, 0);
            assert_eq!(replies.len(), RESETS);
            let reset = replies.last().unwrap().0.fields;
            assert_eq!(reset.source_port, 80);
            assert_eq!(reset.flags & (F_RST | F_SYN | F_ACK), F_RST | F_ACK);
            assert_eq!(reset.acknowledgment, 7001);
        } else {
            assert_eq!(arrived, Arrived::Row(0));
            assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
            assert_eq!(b.owed_len, RESETS);
        }
    }
}

/// The listener has no send room for the SYN (a device MTU of 40), so the
/// donor receives it. The donor negotiated Timestamps and PAWS drops the
/// SYN without one (RFC 7323 section 3.2).
#[test]
fn time_wait_syn_without_listener_send_room_is_not_handed_off() {
    let (_, mut b) = closed_after_timestamp_offer(true, true);
    listen_beside(&mut b, 80);
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    let mut options = Summary::absent();
    options.mss = Some(0);
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: next.wrapping_add(100_000),
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &syn, &[]),
        Syns::Taken,
        0,
        1_000,
        40,
    );
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(b.rows[1].incarnation.state, State::Listen);
    assert!(drain(&mut b, 1_000).is_empty());
}

#[test]
fn time_wait_syn_without_listener_send_room_is_answered_by_the_donor() {
    for (sequence_delta, mtu, timestamp) in [
        (100_000, 40, None),
        (-2, 40, Some(100)),
        (-2, 52, Some(100)),
    ] {
        let (_, mut b) = closed_after_timestamp_offer(true, false);
        listen_beside(&mut b, 80);
        if timestamp.is_some() {
            set_timestamp_offer(&mut b, 21, false);
        }
        let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
        let mut syn = fresh_syn(next.wrapping_add_signed(sequence_delta));
        syn.options.mss = Some(1460);
        syn.options.timestamps = timestamp.map(|value| segment::Timestamps { value, echo: 0 });

        assert_eq!(
            b.take(
                &A_TO_B,
                &bytes_of(&A_TO_B, &syn, &[]),
                Syns::Taken,
                0,
                1_000,
                mtu
            ),
            Arrived::Row(0),
        );
        assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
        assert_eq!(b.rows[1].incarnation.state, State::Listen);
        let out = drain(&mut b, 1_000);
        assert_eq!(out.len(), 1, "the donor answers the SYN at MTU {mtu}");
        assert_eq!(out[0].0.fields.flags & (F_SYN | F_RST | F_ACK), F_ACK);
        assert_eq!(out[0].0.fields.acknowledgment, next);
    }
}

/// RFC 9293 3.10.7.4 / 3.10.7.1: an arriving RST is never answered. An RST
/// that selects a due TIME-WAIT row, which the arrival's tick then removes,
/// finds no listener: it is taken by the CLOSED rules even when the host
/// holds as many resets as it can, since it needs no reset.
#[test]
fn rst_for_a_due_time_wait_row_is_taken_with_the_reset_ring_full() {
    let (mut a, _) = closed_after_timestamp_offer(false, true);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    // Unmatched segments fill A's owed resets.
    let mut port = 20000;
    loop {
        let stray = Outgoing {
            source_port: port,
            destination_port: 9,
            sequence: 1,
            acknowledgment: 1,
            flags: F_ACK,
            window: 65535,
            urgent: 0,
            options: Summary::absent(),
        };
        let got = a.take(
            &B_TO_A,
            &bytes_of(&B_TO_A, &stray, &[]),
            Syns::Taken,
            0,
            30,
            0,
        );
        if got == Arrived::Untaken {
            break;
        }
        assert_eq!(got, Arrived::Closed);
        port += 1;
    }
    let rst = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: fictionet_layer_tcp::wire(a.rows[0].incarnation.recv.next),
        acknowledgment: 0,
        flags: F_RST,
        window: 0,
        urgent: 0,
        options: Summary::absent(),
    };
    let due = 20 + 2 * fictionet_layer_tcp::MSL_MS + 1_000;
    let got = a.take(
        &B_TO_A,
        &bytes_of(&B_TO_A, &rst, &[]),
        Syns::Taken,
        0,
        due,
        0,
    );
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert_eq!(got, Arrived::Closed, "the RST needs no reset slot");
}

fn a_ends() -> Ends {
    Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    }
}

/// A, active from port 10000 to B:80, its SYN not yet gone: SYN-SENT with
/// SND.MAX = ISS.
fn unsent() -> Host {
    let mut a = made(1, 65536, 7);
    a.connect(0, a_ends(), 0).unwrap();
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_eq!(
        a.rows[0].incarnation.send.max,
        a.rows[0].incarnation.send.iss
    );
    a
}

/// As [`unsent`], with the ISS seated and the SYN held by the layer below
/// (`Sending::Later`): still SND.MAX = ISS.
fn deferred() -> Host {
    let mut a = unsent();
    assert!(crate::common::prepare(&mut a, 0).is_some());
    a.deferred_chosen(0);
    assert_eq!(
        a.rows[0].incarnation.send.max,
        a.rows[0].incarnation.send.iss
    );
    a
}

/// RFC 9293 section 3.10.7.3 for a SYN-SENT row whose SYN has not gone:
/// "If the RST bit is set, ... If the ACK was acceptable, then signal to
/// the user "error: connection reset", drop the segment, enter CLOSED
/// state, delete TCB, and return. Otherwise (no ACK), drop the segment and
/// return." No ACK is acceptable while nothing was sent.
#[test]
fn unsent_syn_sent_drops_a_reset() {
    for mut a in [unsent(), deferred()] {
        let rst = bytes_of(&B_TO_A, &from_b(5000, 0, F_RST, Summary::absent()), &[]);
        assert_eq!(a.take(&B_TO_A, &rst, Syns::Taken, 0, 0, 0), Arrived::Row(0));
        assert_eq!(a.rows[0].incarnation.state, State::SynSent);
        assert_eq!(a.owed_len, 0, "a reset is never answered");
        let rst_ack = bytes_of(
            &B_TO_A,
            &from_b(5000, 1, F_RST | F_ACK, Summary::absent()),
            &[],
        );
        assert_eq!(
            a.take(&B_TO_A, &rst_ack, Syns::Taken, 0, 0, 0),
            Arrived::Row(0)
        );
        assert_eq!(a.rows[0].incarnation.state, State::SynSent);
        assert_eq!(a.owed_len, 0, "a reset is never answered");
        a.clear_deferred();
        let got = drain(&mut a, 0);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK | F_RST), F_SYN);
    }
}

/// RFC 9293 section 3.10.7.3 for a SYN-SENT row whose SYN has not gone:
/// "If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset (unless the RST bit
/// is set, if so drop the segment and return) <SEQ=SEG.ACK><CTL=RST>". With
/// nothing sent no ACK is acceptable; the row stays in SYN-SENT and its SYN
/// still goes.
#[test]
fn unsent_syn_sent_resets_any_ack() {
    for flags in [F_ACK, F_SYN | F_ACK] {
        for mut a in [unsent(), deferred()] {
            let ack = bytes_of(&B_TO_A, &from_b(5000, 777, flags, Summary::absent()), &[]);
            assert_eq!(a.take(&B_TO_A, &ack, Syns::Taken, 0, 0, 0), Arrived::Row(0));
            assert_eq!(a.rows[0].incarnation.state, State::SynSent);
            assert_eq!(a.owed_len, 1, "the reset is owed");
            a.clear_deferred();
            let got = drain(&mut a, 0);
            assert_eq!(got.len(), 2);
            assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK | F_RST), F_RST);
            assert_eq!(got[0].0.fields.sequence, 777);
            assert_eq!(got[1].0.fields.flags & (F_SYN | F_ACK | F_RST), F_SYN);
        }
    }
}

/// RFC 9293 section 3.10.7.3 for a SYN-SENT row whose SYN has not gone, a
/// bare SYN: "RCV.NXT is set to SEG.SEQ+1, IRS is set to SEG.SEQ. ...
/// Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment
/// <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK> and send it."
#[test]
fn unsent_syn_sent_takes_a_bare_syn_into_syn_received() {
    for mut a in [unsent(), deferred()] {
        let syn = bytes_of(&B_TO_A, &from_b(5000, 0, F_SYN, Summary::absent()), &[]);
        assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
        assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
        assert_eq!(a.owed_len, 0);
        let iss = a.rows[0].incarnation.send.iss;
        a.clear_deferred();
        let got = drain(&mut a, 0);
        assert_eq!(got.len(), 1);
        assert_eq!(
            got[0].0.fields.flags & (F_SYN | F_ACK | F_RST),
            F_SYN | F_ACK
        );
        assert_eq!(u64::from(got[0].0.fields.sequence), iss & 0xffff_ffff);
        assert_eq!(got[0].0.fields.acknowledgment, 5001);
    }
}

/// RFC 9293 section 3.10.7.3 for a SYN-SENT row whose SYN has not gone:
/// "If neither of the SYN or RST bits is set, then drop the segment and
/// return."
#[test]
fn unsent_syn_sent_drops_a_plain_segment() {
    for mut a in [unsent(), deferred()] {
        let plain = bytes_of(&B_TO_A, &from_b(5000, 0, 0, Summary::absent()), b"hi");
        assert_eq!(
            a.take(&B_TO_A, &plain, Syns::Taken, 0, 0, 0),
            Arrived::Row(0)
        );
        assert_eq!(a.rows[0].incarnation.state, State::SynSent);
        assert_eq!(a.owed_len, 0);
        a.clear_deferred();
        let got = drain(&mut a, 0);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK | F_RST), F_SYN);
    }
}

/// Fills the host's owed resets with segments for no connection.
fn fill_resets(h: &mut Host, now: u64) {
    let mut port = 20000;
    loop {
        let stray = Outgoing {
            source_port: port,
            destination_port: 9,
            sequence: 1,
            acknowledgment: 1,
            flags: F_ACK,
            window: 65535,
            urgent: 0,
            options: Summary::absent(),
        };
        let got = h.take(
            &B_TO_A,
            &bytes_of(&B_TO_A, &stray, &[]),
            Syns::Taken,
            0,
            now,
            0,
        );
        if got == Arrived::Untaken {
            return;
        }
        assert_eq!(got, Arrived::Closed);
        port += 1;
    }
}

fn active_with_stamps(now: u64) -> (Host, u32, u32) {
    let (a, syn) = active_syn(now, true);
    let ts = syn.options.timestamps.expect("the SYN offers Timestamps");
    (a, syn.fields.sequence, ts.value)
}

fn syn_ack_echo(iss: u32, echo: u32) -> Vec<u8> {
    syn_ack_for(
        iss,
        Summary {
            timestamps: Some(segment::Timestamps { value: 900, echo }),
            ..Summary::absent()
        },
    )
}

/// A SYN,ACK whose TSecr is not a TSval this end sent (RFC 7323 section
/// 4.1: TSecr echoes a TSval sent by this TCP; only values from the SYN's
/// TSval up to now were sent) is answered with a reset and leaves the
/// connection in SYN-SENT.
#[test]
fn a_syn_ack_echoing_an_unsent_timestamp_does_not_open_the_connection() {
    let now = 5_000;
    let (mut a, iss, tsval) = active_with_stamps(now);
    let echo = tsval.wrapping_sub(1 << 30);
    let syn_ack = syn_ack_echo(iss, echo);
    let _ = a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, now + 20, 0);
    let state = a.rows[0].incarnation.state;
    let rto = a.rows[0].rto_ms();
    assert_eq!(
        state,
        State::SynSent,
        "the SYN,ACK echoing TSecr {echo:#x} (SYN's TSval {tsval:#x}) opened the \
         connection; RTO now {rto} ms"
    );
    let replies = drain(&mut a, now + 20);
    assert_eq!(replies.len(), 1, "one reset reply");
    assert_eq!(replies[0].0.fields.flags & F_RST, F_RST);
    assert_eq!(replies[0].0.fields.sequence, iss.wrapping_add(1));
}

/// A RST,ACK in SYN-SENT whose TSecr lies outside the TSvals sent is ignored
/// and leaves the connection in SYN-SENT with no reply.
#[test]
fn a_rst_ack_echoing_an_unsent_timestamp_in_syn_sent_is_ignored() {
    let now = 5_000;
    let (mut a, iss, tsval) = active_with_stamps(now);
    let echo = tsval.wrapping_sub(1 << 30);
    let rst_ack = with_flags(&B_TO_A, &syn_ack_echo(iss, echo), F_RST, F_SYN);
    let _ = a.take(&B_TO_A, &rst_ack, Syns::Taken, 0, now + 20, 0);
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert!(drain(&mut a, now + 20).is_empty());
}

/// A SYN,ACK echoing a zero TSecr or the SYN's own TSval still opens the
/// connection.
#[test]
fn a_syn_ack_echoing_zero_or_sent_timestamp_opens_the_connection() {
    for zero_echo in [true, false] {
        let now = 5_000;
        let (mut a, iss, tsval) = active_with_stamps(now);
        let echo = if zero_echo { 0 } else { tsval };
        let syn_ack = syn_ack_echo(iss, echo);
        let _ = a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, now + 20, 0);
        assert_eq!(a.rows[0].incarnation.state, State::Established);
    }
}

#[test]
fn a_syn_ack_timestamp_echo_must_be_inside_the_opening_interval() {
    let now = 5_000;
    let (mut a, iss, first) = active_with_stamps(now);
    let arrival = now + 20;
    let latest = first.wrapping_add(20);
    assert_ne!(latest, 0);
    let at_right_edge = syn_ack_echo(iss, latest);
    let decoded = segment::decode(&B_TO_A, &at_right_edge).expect("the SYN,ACK decodes");
    let ack = crate::arrive::seg_of(&decoded, at_right_edge.len());
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert!(a.row_would_owe_reset(0, &ack));
    let previous_now = a.rows[0].now;
    a.rows[0].now = arrival;
    assert!(!a.row_would_owe_reset(0, &ack));
    a.rows[0].now = previous_now;

    for echo in [first.wrapping_sub(1), latest.wrapping_add(1)] {
        assert_ne!(echo, 0);
        let _ = a.take(
            &B_TO_A,
            &syn_ack_echo(iss, echo),
            Syns::Taken,
            0,
            arrival,
            0,
        );
        assert_eq!(a.rows[0].incarnation.state, State::SynSent);
        let replies = drain(&mut a, arrival);
        assert_eq!(replies.len(), 1);
        assert_eq!(replies[0].0.fields.flags & F_RST, F_RST);
    }
    let _ = a.take(&B_TO_A, &at_right_edge, Syns::Taken, 0, arrival, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
}

#[test]
fn a_syn_ack_can_echo_a_retransmitted_syn_after_the_timestamp_wraps() {
    let mut probe = made(1, 65536, 7);
    probe.connect(0, a_ends(), 0).unwrap();
    let offset = probe.rows[0].incarnation.send_cold.ts_offset;
    let wrap = (1u64 << 32) + u64::from(0u32.wrapping_sub(offset));
    let (mut a, iss, first) = active_with_stamps(wrap - 16);
    assert_eq!(first, u32::MAX - 15);
    let retry_at = a.rows[0].incarnation.timers.wake;
    let retry = drain(&mut a, retry_at);
    assert_eq!(retry.len(), 1);
    assert_eq!(retry[0].0.fields.sequence, iss);
    let echo = retry[0]
        .0
        .options
        .timestamps
        .expect("the retry offers Timestamps")
        .value;
    assert!(echo > 0 && echo < first, "the timestamp clock has wrapped");
    let _ = a.take(
        &B_TO_A,
        &syn_ack_echo(iss, echo),
        Syns::Taken,
        0,
        retry_at + 20,
        0,
    );
    assert_eq!(a.rows[0].incarnation.state, State::Established);
}

/// When the owed-reset ring is full, a SYN,ACK in SYN-SENT whose TSecr was
/// never sent is refused (`Untaken`) rather than dropping its reset reply.
#[test]
fn a_syn_ack_echoing_an_unsent_timestamp_is_untaken_when_reset_ring_is_full() {
    let now = 5_000;
    let (mut a, iss, tsval) = active_with_stamps(now);
    fill_resets(&mut a, now + 10);
    assert_eq!(a.owed_len, RESETS);
    let echo = tsval.wrapping_sub(1 << 30);
    let syn_ack = syn_ack_echo(iss, echo);
    assert_eq!(
        a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, now + 20, 0),
        Arrived::Untaken
    );
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
}

/// RFC 9293 section 3.7.1: a SYN leaving an effective send MSS of 0 (this
/// end on a device MTU of 40) is answered with a reset. With the reset ring
/// full the SYN-SENT row does not take it, as LISTEN does not: the bare SYN
/// and the SYN,ACK alike.
#[test]
fn syn_sent_zero_mss_syn_is_untaken_with_the_reset_ring_full() {
    for flags in [F_SYN, F_SYN | F_ACK] {
        let (mut a, first) = active_syn_on_device(40, false);
        let iss = first.fields.sequence;
        fill_resets(&mut a, 0);
        let owed = a.owed_len;
        let options = Summary {
            mss: Some(0),
            ..Summary::absent()
        };
        let ack = if flags & F_ACK != 0 {
            iss.wrapping_add(1)
        } else {
            0
        };
        let syn = bytes_of(&B_TO_A, &from_b(5000, ack, flags, options), &[]);
        assert_eq!(
            a.take(&B_TO_A, &syn, Syns::Taken, 0, 0, 0),
            Arrived::Untaken
        );
        assert_eq!(a.rows[0].incarnation.state, State::SynSent);
        assert_eq!(a.owed_len, owed);
    }
}

/// A simultaneous open (RFC 9293 section 3.5, figure 7) whose peer SYN
/// carried neither Window Scale nor Timestamps: A is in SYN-RECEIVED with
/// both off. Answers A, its ISS and the peer's ISN.
fn crossed(bytes: usize) -> (Host, u32, u32) {
    crossed_with_mss(bytes, None)
}

fn crossed_with_mss(bytes: usize, mss: Option<u16>) -> (Host, u32, u32) {
    let mut a = made(1, bytes, 7);
    a.connect(0, a_ends(), 0).unwrap();
    a.rows[0].set_timestamps(true);
    let got = drain(&mut a, 0);
    assert_eq!(got.len(), 1);
    assert!(got[0].0.options.window_scale.is_some());
    assert!(got[0].0.options.timestamps.is_some());
    let iss = got[0].0.fields.sequence;
    let irs = 5000;
    let syn = bytes_of(
        &B_TO_A,
        &from_b(
            irs,
            0,
            F_SYN,
            Summary {
                mss,
                ..Summary::absent()
            },
        ),
        &[],
    );
    assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 0, 1, 0), Arrived::Row(0));
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::SynReceived);
    assert_eq!(row.agreed.scaling, fictionet_layer_tcp::Scaling::Off);
    assert_eq!(row.agreed.stamps, fictionet_layer_tcp::Stamps::Off);
    (a, iss, irs)
}

#[test]
fn first_crossing_syn_ack_keeps_the_initial_window() {
    let (mut host, _, _) = crossed(65_536);
    let before = host.rows[0].incarnation.congestion;
    assert!(before.cwnd > before.mss);
    let replies = drain(&mut host, 1);
    assert_eq!(replies.len(), 1);
    assert_eq!(replies[0].0.fields.flags, F_SYN | F_ACK);
    assert_eq!(host.rows[0].incarnation.congestion.cwnd, before.cwnd);
}

#[test]
fn crossing_syn_ack_with_timestamps_keeps_smss_positive() {
    for peer_mss in [1, 12, 13, 536] {
        for text in [&[][..], &b"hello"[..]] {
            let (mut host, iss, irs) = crossed_with_mss(4096, Some(peer_mss));
            assert_eq!(drain(&mut host, 1).len(), 1);
            let options = Summary {
                timestamps: Some(segment::Timestamps { value: 77, echo: 0 }),
                ..Summary::absent()
            };
            let incoming = bytes_of(
                &B_TO_A,
                &from_b(irs, iss.wrapping_add(1), F_SYN | F_ACK, options),
                text,
            );
            assert_eq!(
                host.take(&B_TO_A, &incoming, Syns::Taken, 0, 2, 0),
                Arrived::Row(0)
            );
            let row = &host.rows[0].incarnation;
            assert_eq!(row.state, State::SynReceived);
            assert_eq!(row.agreed.stamps, fictionet_layer_tcp::Stamps::Off);
            let floored = u64::from(peer_mss).max(fictionet_layer_tcp::MIN_SEND_MSS);
            assert_eq!(row.agreed.send_mss, floored);
            assert_eq!(row.congestion.mss, floored);
            assert_eq!(host.owed_len, 0);
        }
    }
}

/// A Window Scale option on the crossed SYN,ACK is not taken, both outside
/// the receive window and on the in-window challenge ACK path: the peer's
/// initial SYN decides Window Scale, as it decides Timestamps (Linux
/// `tcp_parse_options` reads Window Scale only from a SYN taken before the
/// connection is synchronized; rfc/tcp/DEVIATIONS.md).
#[test]
fn crossed_syn_ack_does_not_take_window_scale() {
    let bytes = 4 * 65536;
    assert!(fictionet_layer_tcp::shift_for(bytes) > 0);
    for text in [&[][..], &b"hello"[..]] {
        let (mut a, iss, irs) = crossed(bytes);
        let options = Summary {
            window_scale: Some(3),
            timestamps: Some(segment::Timestamps { value: 77, echo: 0 }),
            ..Summary::absent()
        };
        let syn_ack = bytes_of(
            &B_TO_A,
            &from_b(irs, iss.wrapping_add(1), F_SYN | F_ACK, options),
            text,
        );
        assert_eq!(
            a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, 2, 0),
            Arrived::Row(0)
        );
        let row = &a.rows[0].incarnation;
        assert_eq!(row.state, State::SynReceived);
        assert_eq!(
            row.agreed.scaling,
            fictionet_layer_tcp::Scaling::Off,
            "text {}",
            text.len()
        );
        assert_eq!(row.agreed.send_shift, 0);
        assert_eq!(row.agreed.receive_shift, 0);
        assert_eq!(
            row.agreed.stamps,
            fictionet_layer_tcp::Stamps::Off,
            "text {}",
            text.len()
        );
        assert_eq!(row.ts_recent, 0);
    }
}

/// A crossed SYN,ACK in the window after the RFC 5961 section 7 limit is
/// spent, with an ACK still owed from an earlier arrival: that ACK answers
/// it, and its Window Scale is not taken.
#[test]
fn crossed_syn_ack_with_an_ack_owed_and_the_challenge_limit_spent() {
    let bytes = 4 * 65536;
    let (mut a, iss, irs) = crossed(bytes);
    let sent = drain(&mut a, 1);
    assert!(sent.iter().any(|(d, _)| d.fields.flags == F_SYN | F_ACK));
    let row = &a.rows[0].incarnation;
    assert!(!row.ack_owed);
    assert!(
        row.recv.edge > row.recv.next,
        "the SYN,ACK offered a window"
    );
    a.rows[0].set_challenge_ack_limit(1);
    let syn = bytes_of(
        &B_TO_A,
        &from_b(irs.wrapping_add(1), 0, F_SYN, Summary::absent()),
        &[],
    );
    assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 0, 2, 0), Arrived::Row(0));
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::SynReceived);
    assert!(row.ack_owed, "the SYN's challenge ACK is owed");
    assert_eq!(row.challenge.count, 1, "the limit is spent");
    let options = Summary {
        window_scale: Some(3),
        timestamps: Some(segment::Timestamps { value: 77, echo: 0 }),
        ..Summary::absent()
    };
    let syn_ack = bytes_of(
        &B_TO_A,
        &from_b(irs, iss.wrapping_add(1), F_SYN | F_ACK, options),
        b"hello",
    );
    assert_eq!(
        a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, 3, 0),
        Arrived::Row(0)
    );
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::SynReceived);
    assert_eq!(row.challenge.count, 1);
    assert_eq!(row.agreed.scaling, fictionet_layer_tcp::Scaling::Off);
    assert_eq!(row.agreed.send_shift, 0);
    assert_eq!(row.agreed.receive_shift, 0);
    assert_eq!(row.agreed.stamps, fictionet_layer_tcp::Stamps::Off);
    assert_eq!(row.ts_recent, 0);
    let replies = drain(&mut a, 3);
    assert!(
        replies.iter().any(|(d, _)| d.fields.flags & F_ACK != 0),
        "an ACK goes out"
    );
}

/// Only the first crossed SYN,ACK counts (RFC 7323 section 2.2): one
/// without the options settles them off, and a later one carrying them
/// changes nothing.
#[test]
fn only_the_first_crossed_syn_ack_negotiates() {
    let (mut a, iss, irs) = crossed(4 * 65536);
    let bare = bytes_of(
        &B_TO_A,
        &from_b(irs, iss.wrapping_add(1), F_SYN | F_ACK, Summary::absent()),
        &[],
    );
    assert_eq!(
        a.take(&B_TO_A, &bare, Syns::Taken, 0, 2, 0),
        Arrived::Row(0)
    );
    let options = Summary {
        window_scale: Some(3),
        timestamps: Some(segment::Timestamps { value: 77, echo: 0 }),
        ..Summary::absent()
    };
    let late = bytes_of(
        &B_TO_A,
        &from_b(irs, iss.wrapping_add(1), F_SYN | F_ACK, options),
        &[],
    );
    assert_eq!(
        a.take(&B_TO_A, &late, Syns::Taken, 0, 3, 0),
        Arrived::Row(0)
    );
    let row = &a.rows[0].incarnation;
    assert_eq!(row.agreed.scaling, fictionet_layer_tcp::Scaling::Off);
    assert_eq!(row.agreed.stamps, fictionet_layer_tcp::Stamps::Off);
}

/// RFC 3168 section 6.1.1: a host that received a non-ECN-setup SYN-ACK
/// SHOULD NOT set ECT on data packets. Our ECN-setup SYN crosses the
/// peer's ECN-setup SYN, which turns ECN on; the peer's crossing SYN,ACK
/// then turns it back off unless it too is ECN-setup (ECE set, CWR clear).
#[test]
fn non_ecn_setup_crossed_syn_ack_turns_ecn_off() {
    let ece = fictionet_layer_tcp::ECE;
    let cwr = fictionet_layer_tcp::CWR;
    for (syn_ack_flags, on) in [(0, false), (ece | cwr, false), (cwr, false), (ece, true)] {
        let mut a = made(1, 4 * 65536, 7);
        a.connect(0, a_ends(), 0).unwrap();
        a.rows[0].set_ecn(true);
        let got = drain(&mut a, 0);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].0.fields.flags & (ece | cwr), ece | cwr);
        let iss = got[0].0.fields.sequence;
        let irs = 5000;
        let syn = bytes_of(
            &B_TO_A,
            &from_b(irs, 0, F_SYN | ece | cwr, Summary::absent()),
            &[],
        );
        assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 0, 1, 0), Arrived::Row(0));
        assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
        assert_eq!(
            a.rows[0].incarnation.agreed.ecn,
            fictionet_layer_tcp::Ecn::On
        );
        let syn_ack = bytes_of(
            &B_TO_A,
            &from_b(
                irs,
                iss.wrapping_add(1),
                F_SYN | F_ACK | syn_ack_flags,
                Summary::absent(),
            ),
            &[],
        );
        assert_eq!(
            a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, 2, 0),
            Arrived::Row(0)
        );
        let row = &a.rows[0].incarnation;
        assert_eq!(row.state, State::SynReceived);
        assert_eq!(
            row.agreed.ecn,
            if on {
                fictionet_layer_tcp::Ecn::On
            } else {
                fictionet_layer_tcp::Ecn::Off
            },
            "SYN,ACK flags {syn_ack_flags:#x}",
        );
        if !on {
            assert!(!row.ecn.ece_owed);
        }
    }
}

/// RFC 3168 section 6.1.1 on the challenge path: with the RFC 5961
/// section 7 limit spent and an ACK still owed from an earlier SYN, the
/// owed ACK answers the crossed SYN,ACK, so it is the crossing SYN,ACK. One
/// that is not ECN-setup turns ECN off and clears ECE; an ECN-setup one
/// keeps ECN on. The owed ACK still goes out.
#[test]
fn non_ecn_setup_crossed_syn_ack_turns_ecn_off_with_the_challenge_limit_spent() {
    let ece = fictionet_layer_tcp::ECE;
    let cwr = fictionet_layer_tcp::CWR;
    for (syn_ack_flags, on) in [(0, false), (ece | cwr, false), (ece, true)] {
        let mut a = made(1, 4 * 65536, 7);
        a.connect(0, a_ends(), 0).unwrap();
        a.rows[0].set_ecn(true);
        let got = drain(&mut a, 0);
        assert_eq!(got.len(), 1);
        let iss = got[0].0.fields.sequence;
        let irs = 5000;
        let syn = bytes_of(
            &B_TO_A,
            &from_b(irs, 0, F_SYN | ece | cwr, Summary::absent()),
            &[],
        );
        assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 0, 1, 0), Arrived::Row(0));
        assert_eq!(
            a.rows[0].incarnation.agreed.ecn,
            fictionet_layer_tcp::Ecn::On
        );
        let sent = drain(&mut a, 1);
        assert!(
            sent.iter()
                .any(|(d, _)| d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK)
        );
        a.rows[0].set_challenge_ack_limit(1);
        let again = bytes_of(
            &B_TO_A,
            &from_b(irs.wrapping_add(1), 0, F_SYN, Summary::absent()),
            &[],
        );
        assert_eq!(
            a.take(&B_TO_A, &again, Syns::Taken, 0, 2, 0),
            Arrived::Row(0)
        );
        let row = &a.rows[0].incarnation;
        assert!(row.ack_owed, "the SYN's challenge ACK is owed");
        assert_eq!(row.challenge.count, 1, "the limit is spent");
        let syn_ack = bytes_of(
            &B_TO_A,
            &from_b(
                irs,
                iss.wrapping_add(1),
                F_SYN | F_ACK | syn_ack_flags,
                Summary::absent(),
            ),
            b"hello",
        );
        assert_eq!(
            a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, 3, 0),
            Arrived::Row(0)
        );
        let row = &a.rows[0].incarnation;
        assert_eq!(row.state, State::SynReceived);
        assert_eq!(row.challenge.count, 1);
        assert_eq!(
            row.agreed.ecn,
            if on {
                fictionet_layer_tcp::Ecn::On
            } else {
                fictionet_layer_tcp::Ecn::Off
            },
            "SYN,ACK flags {syn_ack_flags:#x}",
        );
        if !on {
            assert!(!row.ecn.ece_owed);
        }
        let replies = drain(&mut a, 3);
        assert!(
            replies.iter().any(|(d, _)| d.fields.flags & F_ACK != 0),
            "an ACK goes out"
        );
    }
}

/// RFC 7323 section 3.2: Timestamps are on only when both SYNs carried
/// TSopt. Changing this end's Timestamp setting after its SYN has gone
/// affects the next handshake. Exercise both orders of the crossed SYN,ACKs.
#[test]
fn timestamp_setting_in_crossing_syn_received_keeps_the_sent_offer() {
    for offered in [false, true] {
        for syn_ack_sent in [false, true] {
            let mut a = made(1, 4 * 65536, 7);
            a.connect(0, a_ends(), 0).unwrap();
            set_timestamp_offer(&mut a, 0, offered);
            let got = drain(&mut a, 0);
            assert_eq!(got.len(), 1);
            assert_eq!(got[0].0.options.timestamps.is_some(), offered);
            let iss = got[0].0.fields.sequence;
            let irs = 5000;
            let peer_offer = Summary {
                timestamps: Some(segment::Timestamps { value: 50, echo: 0 }),
                ..Summary::absent()
            };
            let syn = bytes_of(&B_TO_A, &from_b(irs, 0, F_SYN, peer_offer), &[]);
            assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 0, 1, 0), Arrived::Row(0));
            assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
            set_timestamp_offer(&mut a, 1, !offered);
            if syn_ack_sent {
                let ours = drain(&mut a, 1);
                assert_eq!(ours.len(), 1);
                assert_eq!(ours[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
                assert_eq!(ours[0].0.options.timestamps.is_some(), offered);
            }
            let options = Summary {
                timestamps: Some(segment::Timestamps { value: 77, echo: 0 }),
                ..Summary::absent()
            };
            let syn_ack = bytes_of(
                &B_TO_A,
                &from_b(irs, iss.wrapping_add(1), F_SYN | F_ACK, options),
                &[],
            );
            assert_eq!(
                a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, 2, 0),
                Arrived::Row(0)
            );
            let row = &a.rows[0];
            assert_eq!(
                row.incarnation.agreed.stamps,
                if offered {
                    fictionet_layer_tcp::Stamps::On
                } else {
                    fictionet_layer_tcp::Stamps::Off
                },
                "offered {offered}, SYN,ACK sent {syn_ack_sent}",
            );
            assert_eq!(row.settings.offer_timestamps, !offered);
        }
    }
}

/// B in SYN-RECEIVED from a SYN with Timestamps and Window Scale, its
/// SYN,ACK chosen (the ISS seated) and held by the layer below. Answers B,
/// its seated ISS and A's ISN.
fn unsent_syn_ack() -> (Host, u32, u32) {
    let mut b = made(1, 4 * 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(true);
    let irs = 7000;
    let options = Summary {
        mss: Some(1460),
        window_scale: Some(7),
        timestamps: Some(segment::Timestamps {
            value: 1000,
            echo: 0,
        }),
        ..Summary::absent()
    };
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: irs,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    assert_eq!(
        b.take(&A_TO_B, &bytes_of(&A_TO_B, &syn, &[]), Syns::Taken, 0, 0, 0),
        Arrived::Row(0)
    );
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert!(crate::common::prepare(&mut b, 0).is_some());
    b.deferred_chosen(0);
    let row = &b.rows[0].incarnation;
    assert_eq!(row.send.max, row.send.iss, "the SYN,ACK has not gone");
    let iss = fictionet_layer_tcp::wire(row.send.iss);
    (b, iss, irs)
}

fn from_a(seq: u32, ack: u32, flags: u8, options: Summary) -> Vec<u8> {
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    };
    bytes_of(&A_TO_B, &out, &[])
}

/// RFC 9293 section 3.10.7.2: the SYN,ACK goes in the step that chooses the
/// ISS. Until it has actually gone, SYN-RECEIVED answers as if no SYN of
/// its own exists (SND.UNA = SND.NXT = 0, MAX.SND.WND = 0): an ACK of 0
/// is answered with <SEQ=0><CTL=RST>, any other ACK (the seated ISS
/// included) with an ACK; Timestamps are not in force (no PAWS, no drop for
/// a missing TSopt); and the receive window is unscaled.
#[test]
fn syn_received_answers_as_if_no_syn_of_ours_exists_before_its_syn_ack_goes() {
    let stale = Summary {
        timestamps: Some(segment::Timestamps { value: 1, echo: 0 }),
        ..Summary::absent()
    };
    let fresh = Summary {
        timestamps: Some(segment::Timestamps {
            value: 2000,
            echo: 0,
        }),
        ..Summary::absent()
    };
    {
        let (b, _, _) = unsent_syn_ack();
        let row = &b.rows[0].incarnation;
        assert!(row.recv.edge - row.recv.next < 65536, "unscaled window");
    }
    for (ack, options, reset) in [
        (0, fresh, true),
        (0, stale, true),
        (0, Summary::absent(), true),
        (1, fresh, false),
    ] {
        let (mut b, _, irs) = unsent_syn_ack();
        let owed = b.owed_len;
        let seg = from_a(irs.wrapping_add(1), ack, F_ACK, options);
        assert_eq!(b.take(&A_TO_B, &seg, Syns::Taken, 0, 1, 0), Arrived::Row(0));
        assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
        if reset {
            assert_eq!(b.owed_len, owed + 1, "ack {ack} {options:?}");
            let i = (b.owed_start + b.owed_len - 1) % b.owed.len();
            assert_eq!((b.owed[i].seq, b.owed[i].flags), (0, F_RST));
        } else {
            assert_eq!(b.owed_len, owed, "ack {ack} {options:?}");
            assert!(b.rows[0].incarnation.ack_owed);
        }
    }
    let (mut b, iss, irs) = unsent_syn_ack();
    let owed = b.owed_len;
    let seg = from_a(irs.wrapping_add(1), iss, F_ACK, fresh);
    assert_eq!(b.take(&A_TO_B, &seg, Syns::Taken, 0, 1, 0), Arrived::Row(0));
    if iss != 0 {
        assert_eq!(b.owed_len, owed, "the seated ISS is not ours yet");
    }
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
}

/// RFC 9293 section 3.10.7.4 trims off "any portions that lie outside the
/// window (including SYN and FIN)" before the fourth check. A
/// <SEQ=IRS><ACK=ISS+1><CTL=SYN,ACK> with one octet of text is that octet
/// with an ACK of our SYN once its SYN is trimmed, and opens the connection.
#[test]
fn passive_syn_received_opens_on_an_old_syn_with_text_and_our_ack() {
    let mut b = passive_b();
    let irs = 7000;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
    let iss = got[0].0.fields.sequence;
    let again = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: irs,
        acknowledgment: iss.wrapping_add(1),
        flags: F_SYN | F_ACK,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let seg = bytes_of(&A_TO_B, &again, b"x");
    assert_eq!(b.take(&A_TO_B, &seg, Syns::Taken, 0, 1, 0), Arrived::Row(0));
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(crate::common::received(&b), b"x");
}

/// The peer lost our SYN,ACK and sends its SYN again, now with octets. As in
/// Linux (`tcp_check_req`, "Check for pure retransmitted SYN", which reads only
/// RST, SYN and ACK and drops the text), the SYN,ACK goes again and the
/// handshake completes.
#[test]
fn a_repeated_passive_syn_with_octets_keeps_the_handshake() {
    for flags in [F_SYN, F_SYN | F_FIN] {
        let mut b = passive_b();
        let syn = from_a(7000, 0, F_SYN, Summary::absent());
        assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
        let iss = drain(&mut b, 0)[0].0.fields.sequence;
        let segment = |sequence, acknowledgment, flags| Outgoing {
            source_port: 10000,
            destination_port: 80,
            sequence,
            acknowledgment,
            flags,
            window: 65535,
            urgent: 0,
            options: Summary::absent(),
        };

        let again = bytes_of(&A_TO_B, &segment(7000, 0, flags), b"hello");
        let _ = b.take(&A_TO_B, &again, Syns::Taken, 0, 900, 0);
        assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
        let out = drain(&mut b, 900);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
        assert_eq!(out[0].0.fields.sequence, iss);

        let ack = bytes_of(
            &A_TO_B,
            &segment(7001, iss.wrapping_add(1), F_ACK),
            b"hello",
        );
        let _ = b.take(&A_TO_B, &ack, Syns::Taken, 0, 950, 0);
        assert_eq!(b.rows[0].incarnation.state, State::Established);
        assert_eq!(crate::common::received(&b), b"hello");
    }
}

/// The peer's SYN again with a FIN, a PSH or an URG and no text: the SYN,ACK
/// goes again (Linux `tcp_check_req` reads only RST, SYN and ACK) and the
/// handshake completes.
#[test]
fn a_repeated_passive_syn_with_more_flags_and_no_text_is_answered_again() {
    const F_PSH: u8 = 0x08;
    const F_URG: u8 = 0x20;
    let v6 = Network::V6 {
        source: 0x2001_0db8_0000_0000_0000_0000_0000_0001,
        destination: 0x2001_0db8_0000_0000_0000_0000_0000_0002,
    };
    for network in [A_TO_B, v6] {
        for more in [F_FIN, F_PSH, F_URG] {
            let mut b = passive_b();
            let mut send = |sequence, acknowledgment, flags, text: &[u8], now| {
                let segment = Outgoing {
                    source_port: 10000,
                    destination_port: 80,
                    sequence,
                    acknowledgment,
                    flags,
                    window: 65535,
                    urgent: 0,
                    options: Summary::absent(),
                };
                let bytes = bytes_of(&network, &segment, text);
                let _ = b.take(&network, &bytes, Syns::Taken, 0, now, 0);
                let sent = drain(&mut b, now);
                let sent = sent
                    .iter()
                    .map(|(s, _)| (s.fields.flags, s.fields.sequence));
                (sent.collect::<Vec<_>>(), crate::common::received(&b))
            };
            let (first, _) = send(7000, 0, F_SYN, b"", 0);
            let iss = first[0].1;
            assert_eq!(first, [(F_SYN | F_ACK, iss)]);
            let (again, _) = send(7000, 0, F_SYN | more, b"", 900);
            assert_eq!(again, first, "flags {more:#x} on {network:?}");
            let (_, taken) = send(7001, iss.wrapping_add(1), F_ACK, b"hello", 950);
            assert_eq!(taken, b"hello", "flags {more:#x} on {network:?}");
        }
    }
}

/// RFC 6582 section 3.2 step 1: "When the TCP protocol control block is
/// initialized, recover is set to the initial send sequence number." The
/// ISS is chosen when the first SYN goes, so recover follows it there.
fn assert_recover_at_iss(h: &Host, sent_iss: u32) {
    let row = &h.rows[0].incarnation;
    assert_eq!(fictionet_layer_tcp::wire(row.send.iss), sent_iss);
    assert_eq!(
        row.congestion.recover, row.send.iss,
        "recover {} is not the ISS {}",
        row.congestion.recover, row.send.iss
    );
}

/// The clause checker's zero_window.a step 1: an active OPEN at 1 ms and
/// its SYN pulled at 1 ms, in SYN-SENT.
#[test]
fn active_syn_seats_recover_at_iss() {
    let (a, iss) = active(1);
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_recover_at_iss(&a, iss);
}

/// The passive side: the SYN,ACK seats the ISS, and recover with it.
#[test]
fn passive_syn_ack_seats_recover_at_iss() {
    let mut b = passive_b();
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 7000,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let _ = b.take(&A_TO_B, &bytes_of(&A_TO_B, &syn, &[]), Syns::Taken, 0, 1, 0);
    let got = drain(&mut b, 1);
    assert_eq!(got.len(), 1);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_recover_at_iss(&b, got[0].0.fields.sequence);
}

/// A SYN handed from a TIME-WAIT row to the listener: its SYN,ACK seats
/// the new ISS, and recover with it.
#[test]
fn time_wait_reopen_seats_recover_at_iss() {
    let mut a = made(1, 65536, 7);
    let mut b = passive_b2();
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        },
        0,
    )
    .unwrap();
    settle(&mut a, &mut b, 0);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 10);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    listen_beside(&mut b, 80);
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: next.wrapping_add(100_000),
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &syn, &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert!(handed(&b));
    let got = drain(&mut b, 1_000);
    let syn_ack = got
        .iter()
        .find(|(d, _)| d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK)
        .expect("a SYN,ACK answers the SYN");
    let row = &b.rows[1].incarnation;
    assert_eq!(
        fictionet_layer_tcp::wire(row.send.iss),
        syn_ack.0.fields.sequence
    );
    assert_eq!(row.congestion.recover, row.send.iss);
}

/// RFC 9293 section 3.10.7.4, fourth check, SYN-RECEIVED: "If the
/// connection was initiated with a passive OPEN, then return this connection
/// to the LISTEN state and return." A bare SYN inside the receive window
/// (not the first SYN again) sends the row back to LISTEN and is not taken
/// as a new connection attempt: nothing is sent in reply, and the ACK that
/// completes the first handshake finds a listener, which resets it
/// (section 3.10.7.2, an ACK in LISTEN).
#[test]
fn passive_syn_received_in_window_syn_returns_to_listen_without_reply() {
    let mut b = passive_b();
    let irs = 7000;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
    let iss = got[0].0.fields.sequence;
    let forged = from_a(irs.wrapping_add(1000), 0, F_SYN, Summary::absent());
    let _ = b.take(&A_TO_B, &forged, Syns::Taken, 0, 1, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    let after = drain(&mut b, 1);
    assert!(
        after.is_empty(),
        "the SYN that sent the row back to LISTEN is not answered: {:?}",
        after
            .iter()
            .map(|(d, _)| (d.fields.flags, d.fields.sequence, d.fields.acknowledgment))
            .collect::<Vec<_>>()
    );
    let ack = from_a(
        irs.wrapping_add(1),
        iss.wrapping_add(1),
        F_ACK,
        Summary::absent(),
    );
    let _ = b.take(&A_TO_B, &ack, Syns::Taken, 0, 2, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
}

/// RFC 9293 section 3.10.2, SEND in SYN-RECEIVED: "Queue the data for
/// transmission after entering ESTABLISHED state"; section 3.10.7.4,
/// second check, SYN-RECEIVED: a reset returns a connection from a passive
/// OPEN to LISTEN, and "The user need not be informed". The octets SEND
/// queued go with that connection, so the user is told
/// (`Report::Abandoned`), apart from the listener's own close reports. The
/// shape of DST seed 34012 (lwIP peer): our SYN,ACK is lost, the
/// application writes, the peer's SYN again gets the first check's ACK, and
/// the peer, still in SYN-SENT, resets at RCV.NXT. The notice waits through
/// the next connection on the listener, adds a second abandoned
/// connection's octets, and survives that connection's own close report.
#[test]
fn passive_syn_received_reset_reports_queued_send() {
    let mut b = passive_b();
    let irs: u32 = 1_419_372_320;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let lost = drain(&mut b, 0);
    assert_eq!(lost.len(), 1);
    assert_eq!(lost[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
    assert_eq!(crate::common::row_send(&mut b, 0, &[7u8; 4096]), Ok(4096));
    let again = from_a(irs, 0, F_SYN, Summary::absent());
    let _ = b.take(&A_TO_B, &again, Syns::Taken, 0, 2_750_000, 0);
    let _ = drain(&mut b, 2_750_000);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let rst = from_a(irs.wrapping_add(1), 0, F_RST, Summary::absent());
    let _ = b.take(&A_TO_B, &rst, Syns::Taken, 0, 2_750_262, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert_eq!(
        b.rows[0].send_buffer.len, 0,
        "the queued octets are dropped"
    );
    assert!(b.rows[0].reports.pending);
    assert_eq!(b.rows[0].reports.abandoned, 4096);
    // A second connection on the listener before the user looks: it too
    // queues SENDs and is reset in SYN-RECEIVED.
    let irs2 = irs.wrapping_add(5000);
    let next = from_a(irs2, 0, F_SYN, Summary::absent());
    assert_eq!(
        b.take(&A_TO_B, &next, Syns::Taken, 0, 2_750_300, 0),
        Arrived::Row(0)
    );
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let _ = drain(&mut b, 2_750_300);
    assert_eq!(crate::common::row_send(&mut b, 0, &[8u8; 100]), Ok(100));
    let rst2 = from_a(irs2.wrapping_add(1), 0, F_RST, Summary::absent());
    let _ = b.take(&A_TO_B, &rst2, Syns::Taken, 0, 2_750_400, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert_eq!(b.rows[0].reports.abandoned, 4196);
    // A third connection is established and reset by its peer: its own
    // abort report does not erase the notice.
    let irs3 = irs.wrapping_add(9000);
    let third = from_a(irs3, 0, F_SYN, Summary::absent());
    let _ = b.take(&A_TO_B, &third, Syns::Taken, 0, 2_750_500, 0);
    let got = drain(&mut b, 2_750_500);
    let iss = got[0].0.fields.sequence;
    let ack = from_a(
        irs3.wrapping_add(1),
        iss.wrapping_add(1),
        F_ACK,
        Summary::absent(),
    );
    let _ = b.take(&A_TO_B, &ack, Syns::Taken, 0, 2_750_600, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    let rst3 = from_a(irs3.wrapping_add(1), 0, F_RST, Summary::absent());
    let _ = b.take(&A_TO_B, &rst3, Syns::Taken, 0, 2_750_700, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        b.rows[0].take_report(),
        Some(fictionet_layer_tcp::Report::Aborted)
    );
    assert_eq!(
        b.rows[0].take_report(),
        Some(fictionet_layer_tcp::Report::Abandoned { octets: 4196 })
    );
    assert_eq!(b.rows[0].take_report(), None);
    assert!(!b.rows[0].reports.pending);
}

/// RFC 9293 section 3.10.7.4, second check, SYN-RECEIVED, passive OPEN:
/// with no SEND queued nothing is lost, and the user is not told ("The user
/// need not be informed").
#[test]
fn passive_syn_received_reset_without_queued_send_reports_nothing() {
    let mut b = passive_b();
    let irs: u32 = 7000;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let _ = drain(&mut b, 0);
    let rst = from_a(irs.wrapping_add(1), 0, F_RST, Summary::absent());
    let _ = b.take(&A_TO_B, &rst, Syns::Taken, 0, 10, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert!(!b.rows[0].reports.pending);
    assert_eq!(b.rows[0].take_report(), None);
}

/// Section 3.10.7.4, fourth check, SYN-RECEIVED from a passive OPEN: an
/// in-window SYN returns the row to LISTEN, as a reset does in the second
/// check. The octets SEND queued in SYN-RECEIVED (section 3.10.2) go with
/// that connection, so the user is told (`Report::Abandoned`), as on the
/// reset. DST seeds 422108, 131633 and 243551: a forged SYN sent the row
/// back to LISTEN, the queued octets were dropped with no report, and the
/// next connection on the listener sent the octets written after them as
/// its first.
#[test]
fn passive_syn_received_in_window_syn_reports_queued_send() {
    let mut b = passive_b();
    let irs: u32 = 7000;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let _ = drain(&mut b, 0);
    assert_eq!(crate::common::row_send(&mut b, 0, &[7u8; 932]), Ok(932));
    let forged = from_a(irs.wrapping_add(1000), 0, F_SYN, Summary::absent());
    let _ = b.take(&A_TO_B, &forged, Syns::Taken, 0, 1, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert_eq!(b.rows[0].send_buffer.len, 0);
    assert_eq!(
        b.rows[0].take_report(),
        Some(fictionet_layer_tcp::Report::Abandoned { octets: 932 })
    );
    assert_eq!(b.rows[0].take_report(), None);
}

/// Section 3.8.3, R2 for a SYN, in SYN-RECEIVED from a passive OPEN: the
/// row goes back to LISTEN. The octets SEND queued for the connection go
/// with it, and the user is told (`Report::Abandoned`).
#[test]
fn passive_syn_received_r2_reports_queued_send() {
    let mut b = passive_b();
    let syn = from_a(7000, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let _ = drain(&mut b, 0);
    assert_eq!(crate::common::row_send(&mut b, 0, &[7u8; 100]), Ok(100));
    let mut now = 0;
    while b.rows[0].incarnation.state == State::SynReceived && now < 600_000 {
        now += 500;
        let _ = drain(&mut b, now);
    }
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert_eq!(b.rows[0].send_buffer.len, 0);
    let mut abandoned = None;
    while let Some(r) = b.rows[0].take_report() {
        if let fictionet_layer_tcp::Report::Abandoned { octets } = r {
            abandoned = Some(octets);
        }
    }
    assert_eq!(abandoned, Some(100));
}

/// The user timeout in SYN-RECEIVED from a passive OPEN does not end the
/// half-open connection before its SYN,ACK has been resent, as Linux
/// resends a request's SYN,ACK whatever `TCP_USER_TIMEOUT` says. When the
/// peer's ACK of the first SYN,ACK is lost, the connection waits for the
/// resend at 1 s, and an ACK answering the resent SYN,ACK completes the
/// handshake.
#[test]
fn passive_syn_received_user_timeout_waits_for_syn_ack_resend() {
    let mut b = passive_b();
    b.rows[0].set_user_timeout(1_500);
    let irs: u32 = 7000;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let first = drain(&mut b, 0);
    let syn_ack = first
        .iter()
        .find(|(d, _)| d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK)
        .expect("SYN,ACK sent");
    let iss = syn_ack.0.fields.sequence;
    // The peer's ACK of that SYN,ACK is lost.
    let mut now = 0;
    let mut resent_at = None;
    while resent_at.is_none() && now < 10_000 {
        now += 1;
        let out = drain(&mut b, now);
        assert_eq!(
            b.rows[0].incarnation.state,
            State::SynReceived,
            "the handshake ended at {now} ms, before its SYN,ACK was resent"
        );
        if out.iter().any(|(d, _)| d.fields.flags & F_SYN != 0) {
            resent_at = Some(now);
        }
    }
    let resent_at = resent_at.expect("the SYN,ACK was resent");
    // The peer answers the resent SYN,ACK one 5 ms round trip later.
    while now < resent_at + 5 {
        now += 1;
        let _ = drain(&mut b, now);
        assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    }
    let ack = from_a(
        irs.wrapping_add(1),
        iss.wrapping_add(1),
        F_ACK,
        Summary::absent(),
    );
    let _ = b.take(&A_TO_B, &ack, Syns::Taken, 0, now, 0);
    let _ = drain(&mut b, now);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
}

/// With a short user timeout in passive SYN-RECEIVED and a silent peer, the
/// connection stays in SYN-RECEIVED until its SYN,ACK is resent at 1 s, and
/// then closes on the user timeout with `Report::UserTimeout`.
#[test]
fn passive_syn_received_user_timeout_closes_after_syn_ack_resend() {
    let mut b = passive_b();
    b.rows[0].set_user_timeout(697);
    let irs: u32 = 7000;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let _ = drain(&mut b, 0);
    let mut now = 0;
    let mut resends = 0;
    while b.rows[0].incarnation.state == State::SynReceived && now < 10_000 {
        now += 100;
        let out = drain(&mut b, now);
        if out.iter().any(|(d, _)| d.fields.flags & F_SYN != 0) {
            resends += 1;
        }
    }
    assert_eq!(
        resends, 1,
        "exactly one SYN,ACK resend before user timeout closes"
    );
    assert_eq!(now, 1_000, "user timeout closes once the SYN,ACK is resent");
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    let mut saw_user_timeout = false;
    while let Some(r) = b.rows[0].take_report() {
        if matches!(r, fictionet_layer_tcp::Report::UserTimeout) {
            saw_user_timeout = true;
        }
    }
    assert!(saw_user_timeout, "Report::UserTimeout reported on close");
}

/// Calling CLOSE in passive SYN-RECEIVED queues the FIN so the row no longer
/// returns to LISTEN; if a finite user timeout is configured, arm_idle must
/// arm `user_timeout_at` immediately instead of leaving it at `FAR`.
#[test]
fn passive_syn_received_close_arms_user_timeout() {
    let mut b = passive_b();
    b.rows[0].set_user_timeout(697);
    let irs: u32 = 7000;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let _ = drain(&mut b, 0);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(b.rows[0].close(), Ok(()));
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(b.rows[0].incarnation.user_timeout_at, 697);
}

/// B listening on port 80 has taken A's SYN (SYN-RECEIVED from a passive
/// OPEN), sent its SYN,ACK, queued 4096 octets of SEND and then the user's
/// CLOSE (RFC 9293 section 3.10.4, SYN-RECEIVED: the FIN is queued behind
/// the SENDs). Answers B and A's initial sequence number.
fn passive_syn_received_closed() -> (Host, u32) {
    let mut b = passive_b();
    let irs: u32 = 7000;
    let syn = from_a(irs, 0, F_SYN, Summary::absent());
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0), Arrived::Row(0));
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
    assert_eq!(crate::common::row_send(&mut b, 0, &[7u8; 4096]), Ok(4096));
    assert_eq!(b.rows[0].close(), Ok(()));
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    (b, irs)
}

/// After the user's CLOSE (section 3.10.4) the user has let the socket go,
/// so a reset in passive SYN-RECEIVED does not return the connection to
/// LISTEN (section 3.10.7.4, second check): with no user left to take a
/// connection on the port, it is handled as an actively opened one, CLOSED
/// with "connection refused". DST seed 200000000103 (ours against ours):
/// the listener's user closed in SYN-RECEIVED of a flooding SYN, whose
/// reset then sent the row back to LISTEN with the CLOSE forgotten; the
/// peer's own SYN made a connection on the closed socket, and its FIN left
/// it in CLOSE-WAIT for good with 60,830 octets the user meant to send.
#[test]
fn passive_syn_received_reset_after_close_closes() {
    let (mut b, irs) = passive_syn_received_closed();
    let rst = from_a(irs.wrapping_add(1), 0, F_RST, Summary::absent());
    let _ = b.take(&A_TO_B, &rst, Syns::Taken, 0, 1_000, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        b.rows[0].send_buffer.len, 0,
        "the queued octets are flushed"
    );
    assert_eq!(
        b.rows[0].take_report(),
        Some(fictionet_layer_tcp::Report::Refused)
    );
    // A new SYN to port 80 finds no listener: no connection is made.
    let next = from_a(irs.wrapping_add(5000), 0, F_SYN, Summary::absent());
    let _ = b.take(&A_TO_B, &next, Syns::Taken, 0, 1_002, 0);
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
}

/// After the user's CLOSE, a SYN in passive SYN-RECEIVED does not return
/// the connection to LISTEN (section 3.10.7.4, fourth check): it is
/// answered as in an actively opened SYN-RECEIVED, with the RFC 5961
/// section 4.2 challenge ACK, and the connection with its queued SENDs and
/// FIN stays.
#[test]
fn passive_syn_received_syn_after_close_is_challenged() {
    let (mut b, irs) = passive_syn_received_closed();
    let forged = from_a(irs.wrapping_add(1000), 0, F_SYN, Summary::absent());
    let _ = b.take(&A_TO_B, &forged, Syns::Taken, 0, 1_000, 0);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(b.rows[0].send_buffer.len, 4096);
    // SYN-RECEIVED's acknowledgment repeats its SYN,ACK (section 3.10.7.2):
    // one reply, at RCV.NXT, no reset.
    let replies = drain(&mut b, 1_000);
    assert_eq!(replies.len(), 1);
    let reply = &replies[0].0.fields;
    assert_eq!(reply.flags & (F_ACK | F_RST), F_ACK);
    assert_eq!(reply.acknowledgment, irs.wrapping_add(1));
}

/// After the user's CLOSE, the R2 timeout in passive SYN-RECEIVED (section
/// 3.8.3) does not return the connection to LISTEN: it closes it as in an
/// actively opened one, and the user is told it was aborted.
#[test]
fn passive_syn_received_r2_after_close_closes() {
    let (mut b, _) = passive_syn_received_closed();
    let mut now = 0;
    while now < 3_600_000 && b.rows[0].incarnation.state == State::SynReceived {
        now += 1_000;
        let _ = drain(&mut b, now);
    }
    assert_eq!(b.rows[0].incarnation.state, State::Closed, "at {now} ms");
    let reports: Vec<_> = std::iter::from_fn(|| b.rows[0].take_report()).collect();
    assert!(
        reports.contains(&fictionet_layer_tcp::Report::Aborted),
        "{reports:?}"
    );
}

/// The peer's initial SYN carried no Window Scale; its crossed SYN,ACK did.
/// The crossed SYN,ACK's Window Scale is not taken: scaling stays off, the
/// SYN,ACK sent again at ISS carries no Window Scale (RFC 7323 section 2.2:
/// a <SYN,ACK> carries it only if the initial <SYN> did), and the window of
/// a later ACK is read unscaled.
#[test]
fn crossed_syn_ack_window_scale_is_not_taken() {
    let (mut a, iss, irs) = crossed(4 * 65536);
    let first = drain(&mut a, 1);
    let sa: Vec<_> = first
        .iter()
        .filter(|(d, _)| d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK)
        .collect();
    assert_eq!(sa.len(), 1);
    assert!(
        sa[0].0.options.window_scale.is_none(),
        "first SYN,ACK: no WS"
    );
    let options = Summary {
        window_scale: Some(3),
        ..Summary::absent()
    };
    let syn_ack = bytes_of(
        &B_TO_A,
        &from_b(irs, iss.wrapping_add(1), F_SYN | F_ACK, options),
        &[],
    );
    assert_eq!(
        a.take(&B_TO_A, &syn_ack, Syns::Taken, 0, 2, 0),
        Arrived::Row(0)
    );
    let row = &a.rows[0].incarnation;
    assert_eq!(row.agreed.scaling, fictionet_layer_tcp::Scaling::Off);
    assert_eq!(row.agreed.send_shift, 0);
    assert_eq!(row.agreed.receive_shift, 0);
    let _ = drain(&mut a, 2);
    let mut found = None;
    for t in (3..20_000).step_by(50) {
        for (d, _) in drain(&mut a, t) {
            if d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK {
                found = Some(d);
            }
        }
        if found.is_some() {
            break;
        }
    }
    let d = found.expect("a SYN,ACK is sent again");
    assert_eq!(d.fields.sequence, iss, "the SYN,ACK again at ISS");
    assert!(d.options.window_scale.is_none(), "no Window Scale on it");
    let mut ack = from_b(
        irs.wrapping_add(1),
        iss.wrapping_add(1),
        F_ACK,
        Summary::absent(),
    );
    ack.window = 1000;
    let ack = bytes_of(&B_TO_A, &ack, &[]);
    assert_eq!(
        a.take(&B_TO_A, &ack, Syns::Taken, 0, 20_001, 0),
        Arrived::Row(0)
    );
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::Established);
    assert_eq!(row.send.window, 1000, "the window is read unscaled");
}

/// A SYN that also carries FIN to a listener is dropped without a reply,
/// leaving the row in LISTEN.
#[test]
fn a_syn_with_fin_to_a_listener_is_dropped() {
    const F_FIN: u8 = 0x01;
    let mut b = passive_b();
    let probe = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 5_000,
        acknowledgment: 0,
        flags: F_SYN | F_FIN,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &probe, &[]),
        Syns::Taken,
        0,
        100,
        0,
    );
    let sent = drain(&mut b, 100);
    let state = b.rows[0].incarnation.state;
    assert!(
        state == State::Listen && sent.is_empty(),
        "SYN,FIN to a listener: state {state:?}, {} segment(s) sent",
        sent.len(),
    );
}

/// A SYN with FIN and MSS 0 to a listener is dropped rather than answered
/// with a reset, so it is taken even when the reset queue is full.
#[test]
fn a_syn_with_fin_and_mss_zero_to_a_listener_is_dropped_even_when_reset_queue_is_full() {
    const F_FIN: u8 = 0x01;
    let mut b = passive_b();
    let to_closed = Outgoing {
        source_port: 10000,
        destination_port: 81,
        sequence: 7_000,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let closed_bytes = bytes_of(&A_TO_B, &to_closed, &[]);
    for _ in 0..RESETS {
        assert_eq!(
            b.take(&A_TO_B, &closed_bytes, Syns::Taken, 0, 0, 0),
            Arrived::Closed
        );
    }
    assert_eq!(b.owed_len, RESETS);
    let probe = Outgoing {
        destination_port: 80,
        flags: F_SYN | F_FIN,
        options: Summary {
            mss: Some(0),
            ..Summary::absent()
        },
        ..to_closed
    };
    assert_eq!(
        b.take(
            &A_TO_B,
            &bytes_of(&A_TO_B, &probe, &[]),
            Syns::Taken,
            0,
            0,
            0
        ),
        Arrived::Row(0)
    );
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert_eq!(b.owed_len, RESETS);
}

#[test]
fn active_and_passive_open_use_the_configured_initial_retransmission_timeout() {
    let config = fictionet_core::rtt::TcpConfig::new(1, 2500, 1500, Some(90_000)).unwrap();
    let mut a = made(1, 65536, 7);
    let mut b = passive_b();
    a.rows[0].set_rtt_config(config);
    b.rows[0].set_rtt_config(config);
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        },
        100,
    )
    .unwrap();

    let mut syn = [0; 60];
    let (len, network) = crate::common::pull(&mut a, &mut syn, 100).unwrap();
    assert_eq!(a.rows[0].incarnation.timers.retransmit, 2600);
    let _ = b.take(&network, &syn[..len], Syns::Taken, 0, 100, 0);
    assert_eq!(drain(&mut b, 100).len(), 1);
    assert_eq!(b.rows[0].incarnation.timers.retransmit, 2600);

    assert!(drain(&mut a, 2599).is_empty());
    assert!(drain(&mut b, 2599).is_empty());
    assert_eq!(drain(&mut a, 2600).len(), 1);
    assert_eq!(drain(&mut b, 2600).len(), 1);
}

/// A and B connected, B closed first and in TIME-WAIT; with `listener` a
/// second record of B listens on port 80. Answers a fresh ISN for A.
fn time_wait_pair(listener: bool) -> (Host, Host, u32) {
    let mut a = made(1, 65536, 7);
    let mut b = made(2, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        },
        0,
    )
    .unwrap();
    settle(&mut a, &mut b, 0);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 10);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    while b.rows[0].take_report().is_some() {}
    if listener {
        b.listen(1, 80, Bound::Any).unwrap();
    }
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    (a, b, next.wrapping_add(100_000))
}

fn fresh_syn(isn: u32) -> Outgoing {
    Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: isn,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    }
}

/// B closed first and is in TIME-WAIT; a second record of B listens on
/// port 80. A fresh SYN from the old peer socket (RFC 9293 3.6.1 MAY-2,
/// RFC 6191) ends the TIME-WAIT record and is handed to the listener as a
/// new connection, whose ISS is above the old connection's SND.MAX: the
/// TIME-WAIT socket the user closed never reopens. A reset that shows the
/// SYN an old duplicate sends the listener's SYN-RECEIVED back to LISTEN;
/// the TIME-WAIT record stays ended.
#[test]
fn time_wait_syn_is_handed_to_the_listener() {
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};

    let (_a, mut b, isn) = time_wait_pair(true);
    let old_max = fictionet_layer_tcp::wire(b.rows[0].incarnation.send.max);
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &fresh_syn(isn), &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    assert_eq!(b.rows[1].incarnation.state, State::SynReceived);
    assert_eq!(b.rows[1].incarnation.ends.remote_port, 10000);
    let mut closed_normally = false;
    while let Some(r) = b.rows[0].take_report() {
        closed_normally |= matches!(r, fictionet_layer_tcp::Report::ClosedNormally);
    }
    assert!(
        closed_normally,
        "the TIME-WAIT record ends as at its timeout"
    );
    let out = drain(&mut b, 1_000);
    let synack = out
        .iter()
        .find(|(d, _)| d.fields.flags & (F_SYN | F_ACK) == (F_SYN | F_ACK))
        .expect("the listener answers the SYN");
    assert!(
        fictionet_layer_tcp::lt32(old_max.wrapping_sub(1), synack.0.fields.sequence),
        "ISS {} above the old SND.MAX {old_max}",
        synack.0.fields.sequence
    );
    let name = TcpName {
        row: 1,
        generation: b.rows[1].generation,
    };
    let old_limit = b.rows[0].settings.challenge_limit;
    for setting in [
        TcpSetting::ChallengeAckLimit(11),
        TcpSetting::ChallengeAckIntervalMs(1800),
    ] {
        assert_eq!(
            b.host_call(1_000, TcpHostCall::Set { name, setting }),
            TcpHostAnswer::Taken
        );
    }
    let rst = Outgoing {
        flags: F_RST,
        sequence: isn.wrapping_add(1),
        window: 0,
        ..fresh_syn(isn)
    };
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &rst, &[]),
        Syns::Taken,
        0,
        1_001,
        0,
    );
    assert_eq!(b.rows[1].incarnation.state, State::Listen);
    assert_eq!(b.rows[1].settings.challenge_limit, 11);
    assert_eq!(b.rows[1].settings.challenge_interval_ms, 1800);
    assert_eq!(b.rows[1].incarnation.challenge.count, 0);
    assert!(!b.rows[1].reopen.from_tw);
    assert_eq!(b.rows[0].settings.challenge_limit, old_limit);
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
}

/// As above with no listener on port 80: the SYN does not reopen the
/// TIME-WAIT record; it is answered as TIME-WAIT answers a SYN, with an
/// ACK (RFC 9293 3.10.7.4, RFC 5961 4), never a reset or a <SYN,ACK>.
#[test]
fn time_wait_syn_with_no_listener_is_answered_with_an_ack() {
    let (_a, mut b, isn) = time_wait_pair(false);
    let _ = b.take(
        &A_TO_B,
        &bytes_of(&A_TO_B, &fresh_syn(isn), &[]),
        Syns::Taken,
        0,
        1_000,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    let out = drain(&mut b, 1_000);
    assert_eq!(out.len(), 1, "one answer");
    assert_eq!(out[0].0.fields.flags & (F_SYN | F_RST | F_ACK), F_ACK);
}

/// A passive SYN retry after R1 SYN,ACK timeouts sends the SYN,ACK
/// again; RFC 9293 section 3.8.3 (b) asks for negative advice before that
/// transmission of the same segment.
#[test]
fn passive_retry_after_r1_owes_negative_advice() {
    let mut b = passive_b();
    let syn = from_a(7000, 0, F_SYN, Summary::absent());
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert!(
        !b.rows[0].incarnation.retrans.negative_advice_owed,
        "a passive accept seats a row that owes no advice"
    );
    assert_eq!(drain(&mut b, 0).len(), 1);
    for k in 1..=fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = b.rows[0].incarnation.timers.retransmit;
        let again = drain(&mut b, at);
        assert_eq!(again.len(), 1, "SYN,ACK again at timeout {k}");
        assert_eq!(b.rows[0].incarnation.retrans.retransmissions, k);
        assert_eq!(
            crate::common::take_advice(&mut b),
            k == fictionet_layer_tcp::R1_RETRANSMISSIONS,
            "advice at R1, timeout {k}"
        );
    }
    let now = b.rows[0].now + 1;
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, now, 0);
    let pending = b.rows[0].incarnation;
    assert_eq!(pending.state, State::SynReceived);
    assert_eq!(
        pending.send.next, pending.send.iss,
        "the retry rewound SND.NXT"
    );
    let retry = drain(&mut b, now);
    assert_eq!(retry.len(), 1, "the SYN,ACK goes again");
    assert_eq!(retry[0].0.fields.flags & (F_SYN | F_ACK), F_SYN | F_ACK);
    assert!(
        crate::common::take_advice(&mut b),
        "no negative advice for the SYN,ACK sent again after R1"
    );
}

/// Both initial SYNs have crossed, and neither SYN,ACK has been handed down.
fn crossed_before_reply() -> (
    crate::common::two_hosts::World,
    fictionet_interface_streams::tcp::TcpName,
    u32,
    u32,
) {
    use crate::common::seq_of;
    use crate::common::two_hosts::{World, address};
    use fictionet_core::Address;
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpState};

    let mut w = World::new(2414);
    let mut peer = None;
    let ports = [10000, 80];
    for host in 0..2 {
        let TcpHostAnswer::Named(name) = w.call(
            host,
            TcpHostCall::OpenActive {
                row: 0,
                local_address: Address::v4(address(host)),
                local_port: ports[host],
                remote_address: Address::v4(address(1 - host)),
                remote_port: ports[1 - host],
            },
        ) else {
            panic!("both active OPENs are taken")
        };
        if host == 1 {
            peer = Some(name);
        }
    }
    let a_syn = w.send_one(0).expect("A's SYN");
    let b_syn = w.send_one(1).expect("B's SYN");
    assert!(segment::decode(&A_TO_B, &a_syn).unwrap().fields.window > 0);
    w.now += 1;
    let _ = w.arrive(0, &b_syn);
    let _ = w.arrive(1, &a_syn);
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::SynReceived));

    (w, peer.expect("B's name"), seq_of(&a_syn), seq_of(&b_syn))
}

#[test]
fn a_crossed_open_keeps_the_window_for_the_peers_fin() {
    use crate::common::{ack_of, flags_of, seq_of};
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpState};

    let (mut w, peer, a_iss, b_iss) = crossed_before_reply();
    // B closes in SYN-RECEIVED. The network delivers its FIN ahead of its
    // SYN,ACK, and A has still not pulled its own SYN,ACK.
    let b_syn_ack = w.send_one(1).expect("B's SYN,ACK");
    assert_eq!(flags_of(&b_syn_ack) & (F_SYN | F_ACK), F_SYN | F_ACK);
    assert_eq!(
        w.call(1, TcpHostCall::Close { name: peer }),
        TcpHostAnswer::Taken
    );
    let b_fin = w.send_one(1).expect("B's FIN");
    assert_eq!(flags_of(&b_fin) & (F_FIN | F_ACK), F_FIN | F_ACK);
    assert_eq!(ack_of(&b_fin), a_iss.wrapping_add(1));
    assert_eq!(seq_of(&b_fin), b_iss.wrapping_add(1));

    w.now += 1;
    let _ = w.arrive(0, &b_fin);
    let reply = w.send_one(0).expect("A answers the FIN");
    assert_eq!(ack_of(&reply), seq_of(&b_fin).wrapping_add(1));
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::CloseWait));
}

#[test]
fn a_crossed_open_accepts_text_on_the_ack_of_its_syn() {
    use crate::common::ack_of;
    use fictionet_interface_streams::tcp::TcpState;

    let (mut w, _, a_iss, b_iss) = crossed_before_reply();
    let next = b_iss.wrapping_add(1);
    let data = bytes_of(
        &B_TO_A,
        &from_b(next, a_iss.wrapping_add(1), F_ACK, Summary::absent()),
        b"text",
    );
    w.now += 1;
    let _ = w.arrive(0, &data);
    let reply = w.send_one(0).expect("A acknowledges the text");
    assert_eq!(ack_of(&reply), next.wrapping_add(4));
    assert_eq!(w.hosts[0].row_unread(0), 4);
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::Established));
}
