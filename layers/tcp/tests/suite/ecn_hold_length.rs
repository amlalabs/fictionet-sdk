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
