//! A SYN from an IPv4-mapped IPv6 source (`::ffff:a.b.c.d`, RFC 4291
//! section 2.5.5.2) opens nothing: a listener drops it with no reply, as
//! Linux's `tcp_v6_conn_request` does ("if
//! (ipv6_addr_v4mapped(&ipv6_hdr(skb)->saddr)) ... return 0;"), and no
//! cookie answers it either, since Linux makes cookies past that check.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, made_rows as made};
use crate::{Arrived, Bound, Ends, State, Syns, wire};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

const HOST: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0002;
const PEER: Network = Network::V6 {
    source: 0x2001_0db8_0000_0000_0000_0000_0000_0001,
    destination: HOST,
};
const MAPPED_ADDRESS: u128 = 0xffff_0a00_0001;
const MAPPED: Network = Network::V6 {
    source: MAPPED_ADDRESS,
    destination: HOST,
};
const F_SYN: u8 = 0x02;

fn syn(network: &Network, port: u16, seq: u32) -> Vec<u8> {
    let out = Outgoing {
        source_port: port,
        destination_port: 80,
        sequence: seq,
        acknowledgment: 0,
        flags: F_SYN,
        window: 4096,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(network, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

fn sent(h: &mut Host, now: u64) -> usize {
    let mut out = vec![0u8; 70000];
    let mut n = 0;
    while crate::common::pull(h, &mut out, now).is_some() {
        n += 1;
    }
    n
}

#[test]
fn a_listener_drops_a_syn_from_a_mapped_source() {
    let mut host = made(1, 2048, 1);
    host.listen(0, 80, Bound::Any).unwrap();
    let _ = host.take(&MAPPED, &syn(&MAPPED, 10000, 100), Syns::Taken, 1);
    assert_eq!(host.rows[0].incarnation.state, State::Listen);
    assert_eq!(sent(&mut host, 1), 0, "a reply to a mapped source");
    // The same SYN from an IPv6 source opens the connection.
    let got = host.take(&PEER, &syn(&PEER, 10000, 100), Syns::Taken, 2);
    assert!(matches!(got, Arrived::Row(0)), "{got:?}");
    assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(sent(&mut host, 2), 1, "no SYN,ACK");
}

#[test]
fn no_cookie_answers_a_syn_from_a_mapped_source() {
    let mut host = made(2, 2048, 9);
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    let _ = host.take(&PEER, &syn(&PEER, 10000, 100), Syns::Taken, 0);
    sent(&mut host, 0);
    let got = host.take(&MAPPED, &syn(&MAPPED, 10001, 200), Syns::Taken, 1);
    assert_ne!(got, Arrived::Cookie);
    assert_eq!(sent(&mut host, 1), 0, "a reply to a mapped source");
    let got = host.take(&PEER, &syn(&PEER, 10002, 300), Syns::Taken, 2);
    assert_eq!(got, Arrived::Cookie);
}

fn deliver(from: &mut Host, to: &mut Host, now: u64) {
    let mut packet = [0; 128];
    let (n, network) = crate::common::pull(from, &mut packet, now).expect("a control segment");
    assert_eq!(
        to.take(&network, &packet[..n], Syns::Taken, now),
        Arrived::Row(0)
    );
}

/// A listener on the port of an active open to a mapped peer, after both
/// ends close. The old connection is still in TIME-WAIT.
fn waiting_for_mapped_peer() -> (Host, u64) {
    let mut host = made(2, 4096, 9);
    let mut peer = made(1, 4096, 7);
    peer.listen(0, 10000, Bound::Any).unwrap();
    let ends = Ends {
        network: Network::V6 {
            source: HOST,
            destination: MAPPED_ADDRESS,
        },
        local_port: 80,
        remote_port: 10000,
    };
    host.connect(0, ends, 0).unwrap();
    deliver(&mut host, &mut peer, 0);
    deliver(&mut peer, &mut host, 0);
    deliver(&mut host, &mut peer, 0);
    assert_eq!(host.rows[0].incarnation.state, State::Established);
    host.rows[0].close().unwrap();
    deliver(&mut host, &mut peer, 10);
    deliver(&mut peer, &mut host, 10);
    peer.rows[0].close().unwrap();
    deliver(&mut peer, &mut host, 20);
    deliver(&mut host, &mut peer, 20);
    assert_eq!(host.rows[0].incarnation.state, State::TimeWait);
    let until = host.rows[0].incarnation.timers.time_wait;
    let seq = wire(host.rows[0].incarnation.recv.next);
    crate::common::drain_reports(&mut host);
    host.listen(1, 80, Bound::Any).unwrap();
    let _ = host.take(&MAPPED, &syn(&MAPPED, 10000, seq), Syns::Taken, 21);
    assert_eq!(host.rows[1].incarnation.state, State::Listen);
    (host, until)
}

fn only_the_time_wait_ack(host: &mut Host) {
    let mut packet = [0; 128];
    let (n, _) = crate::common::pull(host, &mut packet, 21).expect("the old connection's ACK");
    assert_eq!(crate::common::flags_of(&packet[..n]), crate::common::F_ACK);
    assert_eq!(sent(host, 21), 0);
}

#[test]
fn a_mapped_syn_preserves_time_wait_in_its_row() {
    let (mut host, until) = waiting_for_mapped_peer();
    assert_eq!(host.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(host.rows[0].incarnation.timers.time_wait, until);
    only_the_time_wait_ack(&mut host);
}

/// The same SYN once the TIME-WAIT row's 2 MSL deadline has passed: the
/// arrival's timeout closes the old row, the second lookup finds the
/// listener, and the listener drops the SYN from the mapped peer with no
/// reply and stays in LISTEN, as Linux's `tcp_v6_conn_request` does.
#[test]
fn a_mapped_syn_after_time_wait_expires_is_dropped_by_the_listener() {
    let mut host = made(2, 4096, 9);
    let mut peer = made(1, 4096, 7);
    peer.listen(0, 10000, Bound::Any).unwrap();
    host.connect(0, crate::ends_of(&MAPPED, 10000, 80), 0)
        .unwrap();
    deliver(&mut host, &mut peer, 0);
    deliver(&mut peer, &mut host, 0);
    deliver(&mut host, &mut peer, 0);
    assert_eq!(host.rows[0].incarnation.state, State::Established);
    host.rows[0].close().unwrap();
    deliver(&mut host, &mut peer, 10);
    deliver(&mut peer, &mut host, 10);
    peer.rows[0].close().unwrap();
    deliver(&mut peer, &mut host, 20);
    deliver(&mut host, &mut peer, 20);
    assert_eq!(host.rows[0].incarnation.state, State::TimeWait);
    let until = host.rows[0].incarnation.timers.time_wait;
    let seq = wire(host.rows[0].incarnation.recv.next);
    crate::common::drain_reports(&mut host);
    host.listen(1, 80, Bound::Any).unwrap();
    let later = until + 1;
    let got = host.take(
        &MAPPED,
        &syn(&MAPPED, 10000, seq.wrapping_add(100_000)),
        Syns::Taken,
        later,
    );
    assert_eq!(
        host.rows[0].incarnation.state,
        State::Closed,
        "the timeout did not run"
    );
    assert_eq!(host.rows[1].incarnation.state, State::Listen);
    assert_eq!(sent(&mut host, later), 0, "a reply to a mapped source");
    assert_eq!(got, Arrived::Row(1));
}
