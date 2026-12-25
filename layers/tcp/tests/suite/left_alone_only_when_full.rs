//! A segment TCP leaves alone is one it had no room to answer: the queue of
//! control replies was full before the call. With room for one more reply the
//! same segment is taken and answered. One run for each place in the code
//! that leaves a segment alone, by the calls a stack makes only.

use crate::common::two_hosts::{Did, World, address};
use crate::common::{A_TO_B, F_ACK, F_SYN, fix};
use fictionet_core::{Address, CookieKey};
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};
use fictionet_layer_tcp::RESETS;

const PORT: u16 = 80;

/// Brings the host 1 to one of the places and answers the segment for it.
type SetUp = fn(&mut World) -> Vec<u8>;

/// A segment for the host 1 without text or options.
fn segment(from: u16, to: u16, seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    let mut s = vec![0u8; 20];
    s[..2].copy_from_slice(&from.to_be_bytes());
    s[2..4].copy_from_slice(&to.to_be_bytes());
    s[4..8].copy_from_slice(&seq.to_be_bytes());
    s[8..12].copy_from_slice(&ack.to_be_bytes());
    s[12] = 5 << 4;
    s[13] = flags;
    s[14..16].copy_from_slice(&4096u16.to_be_bytes());
    fix(&A_TO_B, &mut s);
    s
}

fn named(answer: TcpHostAnswer) -> TcpName {
    match answer {
        TcpHostAnswer::Named(name) => name,
        other => panic!("no name: {other:?}"),
    }
}

fn listen(w: &mut World) -> TcpName {
    named(w.call(
        1,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: PORT,
            bound: TcpBound::Any,
        },
    ))
}

fn connect(w: &mut World, h: usize) -> TcpName {
    let at = |h: usize| Address::V4(address(h).to_be_bytes());
    named(w.call(
        h,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: at(h),
            local_port: 5000,
            remote_address: at(1 - h),
            remote_port: PORT,
        },
    ))
}

/// Both hosts send until neither has anything to say.
fn talk(w: &mut World) {
    let mut said = true;
    while said {
        said = false;
        for h in 0..2 {
            while let Some(s) = w.send_one(h) {
                said = true;
                assert!(matches!(w.arrive(1 - h, &s), Did::Took(_)));
            }
        }
    }
}

/// No connection has the segment's ports.
fn no_connection(_: &mut World) -> Vec<u8> {
    segment(8, 998, 1, 1, F_ACK)
}

/// The only listener on the port has a connection and cookies are on.
fn cookie(w: &mut World) -> Vec<u8> {
    w.hosts[1].set_cookie_key(CookieKey::new([11; 32]));
    let _ = listen(w);
    let _ = w.arrive(1, &segment(10000, PORT, 100, 0, F_SYN));
    assert!(w.send_one(1).is_some(), "the SYN,ACK of the listener");
    segment(10001, PORT, 200, 0, F_SYN)
}

/// The connection's user timeout has passed when its peer's text comes.
fn past_user_timeout(w: &mut World) -> Vec<u8> {
    let there = listen(w);
    let here = connect(w, 0);
    talk(w);
    let setting = TcpSetting::UserTimeoutMs(1_000);
    let _ = w.call(
        1,
        TcpHostCall::Set {
            name: there,
            setting,
        },
    );
    let _ = w.send(1, there, b"lost", false);
    assert!(w.send_one(1).is_some(), "text that is lost");
    let _ = w.send(0, here, b"late", false);
    let late = w.send_one(0).expect("the peer's text");
    w.now += 2_000;
    late
}

/// TIME-WAIT is over when the peer's FIN comes once more.
fn past_time_wait(w: &mut World) -> Vec<u8> {
    let there = listen(w);
    let here = connect(w, 0);
    talk(w);
    let _ = w.call(1, TcpHostCall::Close { name: there });
    talk(w);
    let _ = w.call(0, TcpHostCall::Close { name: here });
    let fin = w.send_one(0).expect("the peer's FIN");
    let _ = w.arrive(1, &fin);
    talk(w);
    w.now += 241_000;
    fin
}

/// An ACK of what the opening connection never sent.
fn opening(w: &mut World) -> Vec<u8> {
    let _ = connect(w, 1);
    assert!(w.send_one(1).is_some(), "the SYN");
    segment(PORT, 5000, 1, 1, F_ACK)
}

/// The user aborted the connection and its reset has not gone yet.
fn aborted(w: &mut World) -> Vec<u8> {
    let there = listen(w);
    let here = connect(w, 0);
    talk(w);
    let _ = w.send(0, here, b"late", false);
    let late = w.send_one(0).expect("the peer's text");
    let _ = w.call(1, TcpHostCall::Abort { name: there });
    late
}

/// How many segments the host 1 owes now go to the port `to`.
fn owed_to(w: &mut World, to: u16) -> usize {
    let mut count = 0;
    while let Some(s) = w.send_one(1) {
        count += usize::from(s[2..4] == to.to_be_bytes());
    }
    count
}

#[test]
fn a_segment_is_left_alone_only_when_the_reply_queue_was_full() {
    let places: [(&str, SetUp, usize); 6] = [
        ("no connection", no_connection, 0),
        ("cookie", cookie, 0),
        ("past the user timeout", past_user_timeout, 0),
        ("past TIME-WAIT", past_time_wait, 0),
        ("opening", opening, 0),
        // The reset of the ABORT goes there too, outside the queue.
        ("aborted", aborted, 1),
    ];
    for (what, set_up, others) in places {
        for strays in 0..=RESETS {
            let mut w = World::new(9);
            let packet = set_up(&mut w);
            let from = u16::from_be_bytes([packet[0], packet[1]]);
            for _ in 0..strays {
                w.arrive_for_nothing(1);
            }
            let _ = w.arrive(1, &packet);
            let mut resets = 0;
            let mut replies = 0;
            while let Some(s) = w.send_one(1) {
                let to = u16::from_be_bytes([s[2], s[3]]);
                resets += usize::from(to == 7);
                replies += usize::from(to == from);
            }
            assert_eq!(resets, strays, "{what}: every reply owed before is kept");
            let taken = usize::from(strays < RESETS);
            assert_eq!(replies, others + taken, "{what} with {strays} owed");
            if taken == 0 {
                let _ = w.arrive(1, &packet);
                assert_eq!(owed_to(&mut w, from), 1, "{what}: taken once there is room");
            }
        }
    }
}
