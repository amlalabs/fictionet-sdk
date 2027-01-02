//! A dial of a pair a reset is still owed for opens, and the reset leaves
//! before its SYN (RFC 9293 section 3.5.2, group 1; section 3.10.1). A SYN of
//! the peer for such a pair is answered after the reset (section 3.10.5).

use crate::common::two_hosts::{World, address};
use crate::common::{A, F_ACK, F_RST, F_SYN, bytes_of, flags_of, prepare, seq_of};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState,
};
use fictionet_layer_tcp::Syns;
use fictionet_proto_tcp::segment::{Network, Outgoing, Summary};

const PORTS: [u16; 2] = [1000, 80];

fn dial(w: &mut World, h: usize, row: usize) -> TcpHostAnswer {
    w.call(
        h,
        TcpHostCall::OpenActive {
            row,
            local_address: Address::v4(address(h)),
            local_port: PORTS[h],
            remote_address: Address::v4(address(1 - h)),
            remote_port: PORTS[1 - h],
        },
    )
}

fn listen(w: &mut World, h: usize, row: usize) -> TcpHostAnswer {
    let open = TcpHostCall::OpenPassive {
        row,
        local_port: PORTS[h],
        bound: TcpBound::Any,
    };
    w.call(h, open)
}

fn named(answer: TcpHostAnswer) -> TcpName {
    let TcpHostAnswer::Named(name) = answer else {
        panic!("{answer:?}")
    };
    name
}

fn abort(w: &mut World, h: usize, name: TcpName) {
    let answer = w.call(h, TcpHostCall::Abort { name });
    assert_eq!(answer, TcpHostAnswer::Taken);
}

/// A segment from another host to the host 0, to a port nothing opens: TCP
/// owes that host a reset.
fn stray(w: &mut World) {
    let network = Network::V4 {
        source: A + 8,
        destination: A,
    };
    let stray = Outgoing {
        source_port: 80,
        destination_port: 9,
        sequence: 1,
        acknowledgment: 7,
        flags: F_ACK,
        window: 0,
        urgent: 0,
        options: Summary::absent(),
    };
    let bytes = bytes_of(&network, &stray, &[]);
    let _ = w.hosts[0].take(&network, &bytes, Syns::Taken, 0, w.now, 0);
}

/// Every segment each host owes arrives at the other, until none is owed.
fn exchange(w: &mut World) {
    while let Some((h, segment)) = (0..2).find_map(|h| Some((h, w.send_one(h)?))) {
        w.arrive(1 - h, &segment);
    }
}

/// The old connection's reset has the sequence number the peer expects after
/// the new SYN: after it, it would end the new connection.
#[test]
fn a_dial_after_an_abort_opens() {
    let mut w = World::new(5);
    named(listen(&mut w, 1, 0));
    let old = named(dial(&mut w, 0, 0));
    exchange(&mut w);
    // A millisecond later the ISN is 250 further, as SND.NXT is.
    w.send(0, old, &[7; 250], false);
    exchange(&mut w);
    w.now += 1;
    named(listen(&mut w, 1, 1));
    abort(&mut w, 0, old);
    // The first dial puts the reset with the replies owed; the program aborts
    // it and dials again.
    let first = named(dial(&mut w, 0, 0));
    abort(&mut w, 0, first);
    named(dial(&mut w, 0, 0));
    let reset = w.send_one(0).expect("the reset");
    let syn = w.send_one(0).expect("the SYN");
    assert_eq!((flags_of(&reset), flags_of(&syn)), (F_RST, F_SYN));
    assert_eq!(seq_of(&reset), seq_of(&syn).wrapping_add(1));
    w.arrive(1, &reset);
    w.arrive(1, &syn);
    exchange(&mut w);
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::Established));
    assert_eq!(w.hosts[1].row_state(1), Some(TcpState::Established));
}

/// Both ends dial, the peer first. An older reply to another host waits for
/// its link address: the reset still leaves before the SYN.
#[test]
fn the_reset_leaves_first_past_another_hosts() {
    let mut w = World::new(5);
    stray(&mut w);
    named(dial(&mut w, 1, 0));
    let syn = w.send_one(1).expect("the peer's SYN");
    w.arrive(0, &syn);
    named(dial(&mut w, 0, 0));
    assert!(prepare(&mut w.hosts[0], w.now).is_some());
    Layer::deferred(&mut w.hosts[0], w.now);
    let sent = [(); 2].map(|()| w.send_one(0).map(|s| flags_of(&s)));
    assert_eq!(sent, [Some(F_RST | F_ACK), Some(F_SYN)]);
}

/// A reply that is put off when the host's clock can go no further is dropped,
/// and had its turn: the segment of a connection goes next.
#[test]
fn a_reply_dropped_at_the_last_time_had_its_turn() {
    let mut w = World::new(5);
    w.now = u64::MAX;
    stray(&mut w);
    stray(&mut w);
    named(dial(&mut w, 0, 0));
    assert!(prepare(&mut w.hosts[0], w.now).is_some());
    Layer::deferred(&mut w.hosts[0], w.now);
    assert_eq!(w.hosts[0].owed_len, 1);
    let sent = [(); 2].map(|()| w.send_one(0).map(|s| flags_of(&s)));
    assert_eq!(sent, [Some(F_SYN), Some(F_RST)]);
}

/// The aborted connection keeps its place, and the new one has another.
#[test]
fn a_dial_in_another_place_leaves_after_the_reset() {
    let mut w = World::new(5);
    named(listen(&mut w, 1, 0));
    let old = named(dial(&mut w, 0, 0));
    exchange(&mut w);
    // The reset of the peer's ABORT is lost.
    let peer = w.names[1][0];
    abort(&mut w, 1, peer);
    let lost = w.send_one(1).expect("the peer's reset");
    assert_eq!(flags_of(&lost) & F_RST, F_RST);
    named(listen(&mut w, 1, 1));
    abort(&mut w, 0, old);
    named(dial(&mut w, 0, 1));
    let sent = [(); 2].map(|()| w.send_one(0).expect("a segment"));
    assert_eq!(sent.each_ref().map(|s| flags_of(s)), [F_RST, F_SYN]);
    for segment in &sent {
        w.arrive(1, segment);
    }
    exchange(&mut w);
    assert_eq!(w.hosts[0].row_state(1), Some(TcpState::Established));
    assert_eq!(w.hosts[1].row_state(1), Some(TcpState::Established));
}

/// Two closed places owe a reset for the pair. The first aborted a connection
/// of the pair; the second is given what the first owes.
fn two_resets() -> World {
    let mut w = World::new(5);
    named(dial(&mut w, 1, 0));
    let syn = w.send_one(1).expect("the peer's SYN");
    let name = named(listen(&mut w, 0, 1));
    w.arrive(0, &syn);
    abort(&mut w, 0, name);
    let rows = &mut w.hosts[0].rows;
    (rows[2].reset, rows[2].owes) = (rows[1].reset, rows[1].owes);
    w
}

#[test]
fn a_dial_leaves_after_every_reset_of_its_pair() {
    let mut w = two_resets();
    named(dial(&mut w, 0, 0));
    let sent = [(); 3].map(|()| w.send_one(0).map(|s| flags_of(&s) & (F_RST | F_SYN)));
    assert_eq!(sent, [Some(F_RST), Some(F_RST), Some(F_SYN)]);
}

/// The queue has room for one of the two resets: the dial is refused, and
/// changes nothing.
#[test]
fn a_dial_without_room_for_the_resets_of_its_pair_is_refused() {
    let mut w = two_resets();
    let places = w.hosts[0].owed.len();
    while w.hosts[0].owed_len + 1 < places {
        stray(&mut w);
    }
    let refused = TcpHostAnswer::Refused(TcpError::InsufficientResources);
    assert_eq!(dial(&mut w, 0, 0), refused);
    assert_eq!(w.hosts[0].owed_len + 1, places);
    assert!(w.send_one(0).is_some());
    named(dial(&mut w, 0, 0));
}

/// The peer aborts its connection `old` with the host 0, the reset of that is
/// lost, and the peer dials again. Its SYN.
fn redial(w: &mut World, old: TcpName) -> Vec<u8> {
    abort(w, 1, old);
    let lost = w.send_one(1).expect("the peer's reset");
    assert_eq!(flags_of(&lost) & F_RST, F_RST);
    named(dial(w, 1, 0));
    w.send_one(1).expect("the peer's SYN")
}

/// The peer's SYN arrives when the keep-alives of the old connection have
/// gone unanswered: its timer ends it then, and owes its reset.
#[test]
fn a_syn_ack_leaves_after_the_reset_of_a_connection_its_syn_finds_dead() {
    let mut w = World::new(5);
    let kept = named(listen(&mut w, 0, 0));
    let old = named(dial(&mut w, 1, 0));
    exchange(&mut w);
    for setting in [
        TcpSetting::KeepAliveMs(1000),
        TcpSetting::KeepAliveIntvlMs(1000),
        TcpSetting::KeepAliveProbes(2),
    ] {
        let set = TcpHostCall::Set {
            name: kept,
            setting,
        };
        assert_eq!(w.call(0, set), TcpHostAnswer::Taken);
    }
    for _ in 0..2 {
        w.now += 1001;
        w.send_one(0).expect("a keep-alive");
    }
    w.now += 1001;
    let syn = redial(&mut w, old);
    named(listen(&mut w, 0, 1));
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::Established));
    w.arrive(0, &syn);
    assert_eq!(w.hosts[0].row_state(0), None);
    let sent = [(); 2].map(|()| w.send_one(0).map(|s| flags_of(&s) & (F_RST | F_SYN)));
    assert_eq!(sent, [Some(F_RST), Some(F_SYN)]);
}

/// The queue has room for one of the two resets: the peer's SYN is not taken.
/// Sent again when there is room, it is answered after them.
#[test]
fn a_syn_without_room_for_the_resets_of_its_pair_is_not_taken() {
    let mut w = two_resets();
    let syn = w.sent[1].clone().expect("the peer's SYN");
    named(listen(&mut w, 0, 0));
    let places = w.hosts[0].owed.len();
    while w.hosts[0].owed_len + 1 < places {
        stray(&mut w);
    }
    w.arrive(0, &syn);
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::Listen));
    assert_eq!(w.hosts[0].owed_len + 1, places);
    assert!(w.send_one(0).is_some());
    w.arrive(0, &syn);
    let sent: Vec<_> = std::iter::from_fn(|| w.send_one(0))
        .map(|s| flags_of(&s) & (F_RST | F_SYN))
        .collect();
    assert_eq!(sent[sent.len() - 3..], [F_RST, F_RST, F_SYN]);
}
