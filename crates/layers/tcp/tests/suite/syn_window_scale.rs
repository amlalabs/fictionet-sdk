//! Every SYN this end sends carries Window Scale, except a SYN,ACK to a peer
//! whose own SYN had none (RFC 7323 2.2): the first one and each that goes
//! again, on IPv4 and IPv6.

use fictionet_layer_tcp::{Bound, Ends, Network, Syns};
use fictionet_proto_tcp::segment::{Outgoing, Summary, decode};

use crate::common::{A_TO_B, B_TO_A, F_ACK, F_RST, F_SYN, Host, Opens, bytes_of, drain, made};

const PEER_ISS: u32 = 5000;

/// The network of A's segments and of the peer's.
const fn networks() -> [(Network, Network); 2] {
    const A6: u128 = (0xfd00 << 112) | 1;
    const B6: u128 = (0xfd00 << 112) | 2;
    let out = Network::V6 {
        source: A6,
        destination: B6,
    };
    let back = Network::V6 {
        source: B6,
        destination: A6,
    };
    [(A_TO_B, B_TO_A), (out, back)]
}

/// A segment of the peer (port 80) to A (port 10000).
fn from_peer(net: &Network, flags: u8, sequence: u32, acknowledgment: u32, scale: bool) -> Vec<u8> {
    let segment = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence,
        acknowledgment,
        flags,
        window: 4000,
        urgent: 0,
        options: Summary {
            window_scale: scale.then_some(3),
            ..Summary::absent()
        },
    };
    bytes_of(net, &segment, &[])
}

/// A sends SYNs with `flags`, one at `now` and then again: each has Window
/// Scale if `scale`. The sequence number of the first.
fn syns(a: &mut Host, net: &Network, now: u64, flags: u8, scale: bool) -> u32 {
    let mut first = None;
    let mut count = 0;
    let mut t = now;
    while count < 3 {
        for bytes in drain(a, t) {
            let d = decode(net, &bytes).expect("a segment");
            if d.fields.flags & F_SYN != 0 {
                assert_eq!(d.fields.flags & (F_SYN | F_ACK), flags);
                assert_eq!(d.options.window_scale.is_some(), scale, "{net:?} at {t}");
                assert_eq!(*first.get_or_insert(d.fields.sequence), d.fields.sequence);
                count += 1;
            }
        }
        t += 50;
        assert!(t < now + 60_000, "a SYN goes again");
    }
    first.expect("a SYN")
}

fn connect(a: &mut Host, net: Network) {
    let ends = Ends {
        network: net,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
}

#[test]
fn an_open_offers_it() {
    for (out, _) in networks() {
        let mut a = made(65536, 3);
        connect(&mut a, out);
        syns(&mut a, &out, 1, F_SYN, true);
    }
}

#[test]
fn a_syn_ack_repeats_the_peers_offer() {
    for (out, back) in networks() {
        for scale in [false, true] {
            let mut a = made(65536, 3);
            a.listen(0, 10000, Bound::Any).unwrap();
            let syn = from_peer(&back, F_SYN, PEER_ISS, 0, scale);
            let _ = a.take(&back, &syn, Syns::Taken, 0, 1, 0);
            syns(&mut a, &out, 1, F_SYN | F_ACK, scale);
        }
    }
}

/// The peer resets the first connection of the listener, and its next SYN has
/// the other offer.
#[test]
fn a_syn_ack_after_a_reset_repeats_the_new_offer() {
    for (out, back) in networks() {
        for scale in [false, true] {
            let mut a = made(65536, 3);
            a.listen(0, 10000, Bound::Any).unwrap();
            let syn = from_peer(&back, F_SYN, PEER_ISS, 0, !scale);
            let _ = a.take(&back, &syn, Syns::Taken, 0, 1, 0);
            syns(&mut a, &out, 1, F_SYN | F_ACK, !scale);
            let reset = from_peer(&back, F_RST, PEER_ISS + 1, 0, false);
            let _ = a.take(&back, &reset, Syns::Taken, 0, 70_000, 0);
            let again = from_peer(&back, F_SYN, PEER_ISS + 90_000, 0, scale);
            let _ = a.take(&back, &again, Syns::Taken, 0, 70_001, 0);
            syns(&mut a, &out, 70_001, F_SYN | F_ACK, scale);
        }
    }
}

/// The SYNs cross: A's SYN offered it, and its SYN,ACK repeats the offer of the
/// peer's SYN, whatever the peer's SYN,ACK has.
#[test]
fn a_syn_ack_to_a_crossed_syn_repeats_the_peers_offer() {
    for (out, back) in networks() {
        for scale in [false, true] {
            for answer in [None, Some(false), Some(true)] {
                let mut a = made(65536, 3);
                connect(&mut a, out);
                let iss = syns(&mut a, &out, 1, F_SYN, true);
                let syn = from_peer(&back, F_SYN, PEER_ISS, 0, scale);
                let _ = a.take(&back, &syn, Syns::Taken, 0, 61_000, 0);
                if let Some(scale) = answer {
                    // It acknowledges nothing, so A's SYN stays outstanding.
                    let old = from_peer(&back, F_SYN | F_ACK, PEER_ISS, iss, scale);
                    let _ = a.take(&back, &old, Syns::Taken, 0, 61_000, 0);
                }
                syns(&mut a, &out, 61_000, F_SYN | F_ACK, scale);
            }
        }
    }
}

/// A scaled connection and the peer's next segment.
fn scaled_receiver(bytes: usize) -> (Host, u8, u16, Outgoing) {
    let mut host = made(bytes, 3);
    connect(&mut host, A_TO_B);
    let syn = drain(&mut host, 1).pop().expect("the SYN");
    let syn = decode(&A_TO_B, &syn).unwrap();
    let shift = syn.options.window_scale.expect("window scaling");
    assert!(shift > 0);
    let peer = from_peer(
        &B_TO_A,
        F_SYN | F_ACK,
        PEER_ISS,
        syn.fields.sequence.wrapping_add(1),
        true,
    );
    let _ = host.take(&B_TO_A, &peer, Syns::Taken, 0, 2, 0);
    let ack = drain(&mut host, 2).pop().expect("the handshake ACK");
    let ack = decode(&A_TO_B, &ack).unwrap();
    let incoming = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: PEER_ISS + 1,
        acknowledgment: syn.fields.sequence.wrapping_add(1),
        flags: F_ACK,
        window: 4000,
        urgent: 0,
        options: Summary::absent(),
    };
    (host, shift, ack.fields.window, incoming)
}

fn data_ack(host: &mut Host, incoming: &Outgoing, now: u64, read: usize) -> u16 {
    use fictionet_core::layer::Layer;

    let data = bytes_of(&B_TO_A, incoming, &[7]);
    let _ = host.take(&B_TO_A, &data, Syns::Taken, 0, now, 0);
    if read > 0 {
        crate::common::row_receive(host, 0, read).unwrap();
    }
    let due = host.wake().max(now);
    let ack = drain(host, due).pop().expect("the data ACK");
    let ack = decode(&A_TO_B, &ack).unwrap();
    assert_eq!(ack.fields.acknowledgment, incoming.sequence.wrapping_add(1));
    ack.fields.window
}

#[test]
fn a_scaled_ack_keeps_the_right_edge_when_there_is_room() {
    let (mut host, _, initial, incoming) = scaled_receiver((1 << 20) + 1);
    assert_eq!(data_ack(&mut host, &incoming, 3, 0), initial);
}

#[test]
fn a_scaled_ack_rounds_down_without_room_and_keeps_that_edge_next() {
    let (mut host, shift, initial, mut incoming) = scaled_receiver(1 << 20);
    let first = data_ack(&mut host, &incoming, 3, 0);
    assert_eq!(first, initial - 1, "the next encodable window cannot fit");
    incoming.sequence += 1;
    let second = data_ack(&mut host, &incoming, 4, 2);
    let kept = (u32::from(first) << shift) - 1;
    let unit = 1u32 << shift;
    assert_eq!(u32::from(second), kept.div_ceil(unit));
}

/// The peer's SYN,ACK carries text, which takes the first octets of the window.
/// Our ACK then offers a window again, and what this end takes from there on is
/// no wider (RFC 9293 section 3.8.6).
#[test]
fn text_with_the_syn_ack_leaves_no_window_that_was_not_offered() {
    let mut host = made(1 << 20, 3);
    connect(&mut host, A_TO_B);
    let syn = drain(&mut host, 1).pop().expect("the SYN");
    let syn = decode(&A_TO_B, &syn).unwrap();
    let shift = syn.options.window_scale.expect("window scaling");
    let ours = syn.fields.sequence.wrapping_add(1);
    let answer = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: PEER_ISS,
        acknowledgment: ours,
        flags: F_SYN | F_ACK,
        window: 4000,
        urgent: 0,
        options: Summary {
            window_scale: Some(3),
            ..Summary::absent()
        },
    };
    let answer = bytes_of(&B_TO_A, &answer, &[1, 2, 3]);
    let _ = host.take(&B_TO_A, &answer, Syns::Taken, 0, 2, 0);
    let ack = drain(&mut host, 2).pop().expect("the handshake ACK");
    let ack = decode(&A_TO_B, &ack).unwrap();
    assert_eq!(ack.fields.acknowledgment, PEER_ISS + 4);
    let recv = &host.rows[0].incarnation.recv;
    let offered = u64::from(ack.fields.window) << shift;
    assert!(
        recv.edge - recv.next <= offered,
        "{} taken, {offered} offered",
        recv.edge - recv.next
    );
}

/// The ACK that ends our handshake offers the whole receive buffer, scaled.
#[test]
fn our_first_ack_offers_the_whole_scaled_window() {
    let (host, shift, window, _) = scaled_receiver(1 << 20);
    let recv = &host.rows[0].incarnation.recv;
    assert_eq!(u64::from(window) << shift, 1 << 20);
    assert_eq!(recv.edge - recv.next, 1 << 20);
}
