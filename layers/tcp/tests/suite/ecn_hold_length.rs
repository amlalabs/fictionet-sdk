//! RFC 3168 section 6.1.2: an ECN-Echo at a congestion window of one segment
//! resets the retransmit timer, and "the sending TCP will then be able to send a
//! new packet only when the retransmit timer expires". The timer runs for the
//! current RTO (RFC 6298 section 5.3), the one the echo's own sample gives: that
//! sample may end a back-off (section 5).

use super::nothing_left::{PEER_ISS, arrive, dial};
use crate::common::{F_ACK, F_ECE, F_SYN, Host, made, pull, text_len};
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};
use fictionet_proto_tcp::segment::{Outgoing, Summary};

fn from_peer(a: &mut Host, now: u64, seq: u32, ack: u32, flags: u8) {
    let out = Outgoing {
        source_port: 80,
        destination_port: 10_000,
        sequence: seq,
        acknowledgment: ack,
        flags: flags | F_ACK,
        window: 60_000,
        urgent: 0,
        options: Summary::absent(),
    };
    arrive(a, now, &out, &[]);
}

fn send(a: &mut Host, now: u64, name: TcpName) {
    let send = TcpHostCall::SendWritten {
        name,
        count: 100,
        urgent: false,
    };
    assert_eq!(a.host_call(now, send), TcpHostAnswer::Taken);
}

/// The octets of text that go at `now`.
fn pulled(a: &mut Host, now: u64) -> usize {
    let mut out = [0; 2_048];
    let mut text = 0;
    while let Some((len, _)) = pull(a, &mut out, now) {
        text += text_len(&out[..len]);
    }
    text
}

/// An open connection with ECN at time 1, and its first sequence number.
fn open() -> (Host, TcpName, u32) {
    let mut a = made(1 << 16, 2);
    let name = dial(&mut a, 1);
    for setting in [
        TcpSetting::Ecn(true),
        TcpSetting::Timestamps(false),
        TcpSetting::Nagle(false),
    ] {
        let set = TcpHostCall::Set { name, setting };
        assert_eq!(a.host_call(1, set), TcpHostAnswer::Taken);
    }
    let mut out = [0; 2_048];
    let (len, _) = pull(&mut a, &mut out, 1).expect("the SYN");
    let first = crate::common::seq_of(&out[..len]).wrapping_add(1);
    from_peer(&mut a, 1, PEER_ISS, first, F_SYN | F_ECE);
    pulled(&mut a, 1);
    (a, name, first)
}

/// A segment is lost three times, so the timeout is backed off to eight
/// seconds. Then 200 octets go, and an echo for `taken` of them comes 30 ms later.
/// Gives the host with 100 octets more to send, and the time of the echo.
fn echo_after_a_back_off(taken: u32) -> (Host, u64) {
    let (mut a, name, first) = open();
    let mut now = 20;
    send(&mut a, now, name);
    assert_eq!(pulled(&mut a, now), 100);
    for _ in 0..3 {
        now = Layer::wake(&a);
        assert_eq!(pulled(&mut a, now), 100, "sent again at {now}");
    }
    // No sample from a segment sent twice, and an echo keeps the window at one segment.
    now += 30;
    from_peer(&mut a, now, PEER_ISS + 1, first + 100, F_ECE);
    for _ in 0..2 {
        send(&mut a, now, name);
        assert_eq!(pulled(&mut a, now), 100);
    }
    now += 30;
    from_peer(&mut a, now, PEER_ISS + 1, first + 100 + taken, F_ECE);
    send(&mut a, now, name);
    (a, now)
}

/// New data waits for one second here, not for the eight of the back-off.
#[test]
fn data_goes_one_timeout_after_an_echo_that_ends_a_back_off() {
    let (mut a, echo) = echo_after_a_back_off(200);
    assert_eq!(pulled(&mut a, echo), 0);
    assert_eq!(pulled(&mut a, echo + 999), 0);
    assert_eq!(
        pulled(&mut a, echo + 1_000),
        100,
        "echo at {echo}, wake {}",
        Layer::wake(&a)
    );
}

/// The octets the echo leaves in flight are sent again after that second too.
#[test]
fn data_in_flight_goes_again_one_timeout_after_an_echo_that_ends_a_back_off() {
    let (mut a, echo) = echo_after_a_back_off(100);
    assert_eq!(pulled(&mut a, echo), 0);
    assert_eq!(pulled(&mut a, echo + 999), 0);
    assert!(
        pulled(&mut a, echo + 1_000) > 0,
        "echo at {echo}, wake {}",
        Layer::wake(&a)
    );
}

/// Echoes bring the window to one segment, and the hold of the last one ends.
/// Then 200 octets go, an echo that takes none of them starts the hold again, and
/// 100 octets more wait. Gives the host, the first sequence number in flight, and
/// the time of the echo. The timeout is one second all along.
fn echo_that_takes_nothing() -> (Host, u32, u64) {
    let (mut a, name, mut una) = open();
    let mut now = 20;
    while Layer::wake(&a) == u64::MAX {
        send(&mut a, now, name);
        assert_eq!(pulled(&mut a, now), 100);
        now += 10;
        una += 100;
        from_peer(&mut a, now, PEER_ISS + 1, una, F_ECE);
    }
    assert_eq!(Layer::wake(&a), now + 1_000);
    now += 1_000;
    assert_eq!(pulled(&mut a, now), 0);
    for _ in 0..2 {
        send(&mut a, now, name);
        assert_eq!(pulled(&mut a, now), 100);
    }
    now += 10;
    from_peer(&mut a, now, PEER_ISS + 1, una, F_ECE);
    send(&mut a, now, name);
    assert_eq!(pulled(&mut a, now), 0);
    assert_eq!(Layer::wake(&a), now + 1_000);
    (a, una, now)
}

/// An ACK of all that was in flight leaves the end of the hold where the echo
/// put it: with nothing outstanding no timer is started (RFC 6298 section 5.2).
#[test]
fn an_ack_of_all_data_in_flight_does_not_start_the_hold_again() {
    let (mut a, una, echo) = echo_that_takes_nothing();
    let end = echo + 1_000;
    from_peer(&mut a, echo + 500, PEER_ISS + 1, una + 200, 0);
    assert_eq!(pulled(&mut a, echo + 500), 0);
    assert_eq!(pulled(&mut a, end - 1), 0);
    assert_eq!(
        pulled(&mut a, end),
        100,
        "end {end}, wake {}",
        Layer::wake(&a)
    );
}

/// An ACK that leaves octets in flight starts their timer again (RFC 6298
/// section 5.3), and the hold ends with that timer.
#[test]
fn an_ack_of_a_part_of_the_data_in_flight_starts_the_timer_again() {
    let (mut a, una, echo) = echo_that_takes_nothing();
    let part = echo + 500;
    from_peer(&mut a, part, PEER_ISS + 1, una + 100, 0);
    assert_eq!(pulled(&mut a, part), 0);
    assert_eq!(pulled(&mut a, part + 999), 0);
    assert!(pulled(&mut a, part + 1_000) > 0, "wake {}", Layer::wake(&a));
}
