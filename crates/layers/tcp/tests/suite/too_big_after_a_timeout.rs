//! A router reports that a segment the retransmission timer sent again is too
//! big for the path: the segment goes again at once, smaller (RFC 1191 section
//! 6.4, "in immediate response to a notification that the Path MTU has
//! changed"), and does not wait for the next timeout.

use crate::common::two_hosts::{World, address};
use crate::common::{made, prepare, seq_of, take_advice, text_len};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};

/// A connection of host 0 to host 1, with the Nagle algorithm off.
fn connected() -> (World, TcpName) {
    let mut w = World::new(5);
    w.hosts = [made(16384, 5), made(16384, 6)];
    let listen = TcpHostCall::OpenPassive {
        row: 0,
        local_port: 80,
        bound: TcpBound::Any,
    };
    let _ = w.call(1, listen);
    let open = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(0)),
        local_port: 1000,
        remote_address: Address::v4(address(1)),
        remote_port: 80,
    };
    let TcpHostAnswer::Named(name) = w.call(0, open) else {
        panic!("the OPEN is taken")
    };
    for h in [0, 1, 0] {
        let sent = w.send_one(h).expect("the handshake");
        let _ = w.arrive(1 - h, &sent);
    }
    let setting = TcpSetting::Nagle(false);
    let _ = w.call(0, TcpHostCall::Set { name, setting });
    (w, name)
}

/// Host 0 has written `octets` to host 1, which gets none of them. Its timer
/// has sent the first segment again `timeouts` times, the last one at the time
/// in `now`. Answers that segment's sequence number.
fn time_out(w: &mut World, name: TcpName, octets: usize, timeouts: usize) -> u32 {
    let taken = w.send(0, name, &vec![5; octets], false);
    assert_eq!(taken, TcpHostAnswer::Taken);
    let first = w.send_one(0).expect("the first segment");
    assert_eq!(text_len(&first), 1460);
    while w.send_one(0).is_some() {}
    for _ in 0..timeouts {
        w.now = Layer::wake(&w.hosts[0]);
        let again = w.send_one(0).expect("the timer sends");
        assert_eq!(again[4..8], first[4..8]);
        assert_eq!(text_len(&again), 1460);
        assert_eq!(w.send_one(0), None, "one segment after a timeout");
    }
    seq_of(&first)
}

fn after_timeouts(octets: usize, timeouts: usize) -> (World, u32) {
    let (mut w, name) = connected();
    let seq = time_out(&mut w, name, octets, timeouts);
    (w, seq)
}

/// The octets of text host 0 sends at the time in `now`.
fn text_sent(w: &mut World) -> usize {
    std::iter::from_fn(|| w.send_one(0))
        .map(|s| text_len(&s))
        .sum()
}

#[test]
fn a_segment_its_timer_sent_goes_again_smaller_at_once() {
    let mut late = Vec::new();
    for octets in [1460, 2920, 6000] {
        for timeouts in 0..6 {
            let (mut w, seq) = after_timeouts(octets, timeouts);
            let reported = w.now;
            let _ = w.icmp(0, 4, 576);
            let smaller = loop {
                if let Some(s) = w.send_one(0) {
                    break s;
                }
                w.now = Layer::wake(&w.hosts[0]).max(w.now + 1);
            };
            assert_eq!((seq_of(&smaller), text_len(&smaller)), (seq, 536));
            if w.now > reported {
                late.push((octets, timeouts, w.now - reported));
            }
        }
    }
    assert!(
        late.is_empty(),
        "(octets written, timeouts before, milliseconds to the resend): {late:?}"
    );
}

/// After a timeout the loss window is one segment (RFC 5681 section 3.1), so
/// one goes, and the timer runs from it with the timeout it had.
#[test]
fn after_a_timeout_one_smaller_segment_goes() {
    for timeouts in 1..6 {
        let (mut w, _) = after_timeouts(6000, timeouts);
        let left = Layer::wake(&w.hosts[0]) - w.now;
        w.now += 1;
        let _ = w.icmp(0, 4, 576);
        assert_eq!(text_sent(&mut w), 536, "{timeouts}");
        assert_eq!(Layer::wake(&w.hosts[0]) - w.now, left, "{timeouts}");
    }
}

/// "One MUST not retransmit in response to every Datagram Too Big message"
/// (RFC 1191 section 6.4): only one that lowers the size sends anything.
#[test]
fn a_report_that_lowers_nothing_sends_nothing() {
    for timeouts in 0..6 {
        let (mut w, _) = after_timeouts(2920, timeouts);
        let _ = w.icmp(0, 4, 900);
        assert!(text_sent(&mut w) > 0, "{timeouts}");
        for mtu in [900, 1400, 900] {
            let _ = w.icmp(0, 4, mtu);
            assert_eq!(text_sent(&mut w), 0, "{timeouts}, {mtu}");
        }
    }
}

/// The link below takes less than the path the router reported, and says so
/// after the timer's segment has gone at the reported size. That segment does
/// not go once more without negative advice before it (RFC 9293 section 3.8.3
/// (b)): it waits for its timer.
#[test]
fn a_refusal_by_the_link_sends_nothing_again_past_r1() {
    let (mut w, name) = connected();
    let taken = w.send(0, name, &[4; 100], false);
    assert_eq!(taken, TcpHostAnswer::Taken);
    let data = w.send_one(0).expect("the data");
    let _ = w.arrive(1, &data);
    w.now = Layer::wake(&w.hosts[1]).max(w.now);
    let ack = w.send_one(1).expect("its acknowledgment");
    let _ = w.arrive(0, &ack);
    let seq = time_out(&mut w, name, 6000, 3);
    w.now = Layer::wake(&w.hosts[0]);
    let _ = prepare(&mut w.hosts[0], w.now).expect("the timer expires");
    let _ = w.icmp(0, 4, 576);
    while take_advice(&mut w.hosts[0]) {}
    let first = w.send_one(0).expect("the timer sends");
    assert_eq!((seq_of(&first), text_len(&first)), (seq, 536));
    let _ = prepare(&mut w.hosts[0], w.now).expect("the segment after it");
    let refusal = fictionet_interface_datagrams::SendRefusal::TooLarge(420);
    w.hosts[0].unsent(w.now, refusal);
    while let Some(next) = w.send_one(0) {
        assert_ne!(seq_of(&next), seq, "again without advice");
    }
}
