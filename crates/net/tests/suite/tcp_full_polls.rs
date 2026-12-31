//! A poll that finds the device full starts the timer of a first segment (RFC 9293 3.8.3) and
//! leaves the rest of the connection as it is: how often a program polls a full device changes
//! nothing of what goes afterwards. Through public calls alone.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, Host, ISS, SYN, Wire, peer};
use fictionet_core::{Address, Cidr};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::Medium;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, TcpStream};
use std::collections::BTreeSet;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);

/// What a connection owes when the device is full, or what comes while its segment waits.
#[derive(Clone, Copy, Debug)]
enum Case {
    /// Text waits until its timer ran out twice.
    Time,
    /// Text waits, and the peer sends text with an ACK.
    Ack,
    /// Text waits, and the program writes more.
    Write,
    /// A SYN,ACK waits.
    PassiveOpen,
    /// Text waits, and the window closes.
    WindowCloses,
    /// Text waits behind a window closed for long and behind a reset the device refused before
    /// it, and the window then opens a little.
    WindowOpens,
    BareAck,
    Fin,
    Abort,
    /// The reset for a segment to a port with no connection.
    StrayReset,
    KeepAlive,
}

/// The frames that went in the poll at a time, and the next poll then asked for.
type Went = (i64, Vec<Vec<u8>>, Option<i64>);

struct Run {
    host: Host,
    /// How often the program polls at each time the device is full.
    polls: usize,
}

impl Run {
    fn full(&mut self, at: i64) {
        self.host.wire.room = 0;
        for _ in 0..self.polls {
            self.host
                .net
                .poll(Instant::from_millis(at), &mut self.host.wire);
        }
    }

    fn room(&mut self, at: i64) -> Went {
        self.host.wire.room = usize::MAX;
        let at = Instant::from_millis(at);
        self.host.net.poll(at, &mut self.host.wire);
        let next = self.host.net.poll_at(at).map(|next| next.total_millis());
        (
            at.total_millis(),
            std::mem::take(&mut self.host.wire.tx),
            next,
        )
    }

    /// The poll at `at`, when the device has room again, and the next ten the host asks for.
    fn goes(&mut self, at: i64) -> Vec<Went> {
        let mut went = vec![self.room(at)];
        while let Some(&(_, _, Some(next))) = went.last()
            && went.len() <= 10
        {
            went.push(self.room(next));
        }
        went
    }

    fn write(&mut self, stream: &TcpStream, octets: usize) {
        let text = vec![7; octets];
        assert_eq!(self.host.net.tcp_mut(stream).send(&text), Ok(octets));
    }
}

/// What goes from the time the device has room again, when the program polled `polls` times at
/// each time it was full.
fn after(case: Case, polls: usize) -> Vec<Went> {
    let mut run = Run {
        host: Host::new(),
        polls,
    };
    if matches!(case, Case::PassiveOpen) {
        let _listener = run
            .host
            .net
            .listen(40_000, 1, TCP, TcpOptions::new())
            .unwrap();
        (run.host.wire.rx).push(peer(40_000, ISS, 0, SYN, 4000, b""));
        run.full(10);
        run.full(1100);
        return run.goes(1200);
    }
    let (stream, port, nxt) = run.host.open(0, 4000);
    let from_peer = |window, text: &[u8]| peer(port, ISS + 1, nxt, ACK, window, text);
    match case {
        Case::PassiveOpen => unreachable!(),
        Case::Time => {
            run.write(&stream, 100);
            run.full(10);
            run.full(1100);
            run.full(3500);
            run.goes(3600)
        }
        Case::Ack => {
            run.write(&stream, 100);
            run.full(10);
            run.host.wire.rx.push(from_peer(4000, b"text"));
            run.full(11);
            run.goes(20)
        }
        Case::Write => {
            run.write(&stream, 100);
            run.full(10);
            run.write(&stream, 1000);
            run.full(11);
            run.goes(20)
        }
        Case::WindowCloses => {
            run.write(&stream, 100);
            run.full(10);
            run.host.wire.rx.push(from_peer(0, b""));
            run.full(11);
            run.goes(20)
        }
        Case::WindowOpens => {
            run.host.wire.rx.push(from_peer(0, b""));
            run.host.poll(1);
            run.write(&stream, 100);
            run.host.wire.rx.push(peer(9, 1, 1, ACK, 9, b""));
            run.full(5000);
            run.host.wire.rx.push(from_peer(60, b""));
            run.goes(5100)
        }
        Case::BareAck => {
            run.host.wire.rx.push(from_peer(4000, b"text"));
            run.full(10);
            run.full(300);
            run.goes(400)
        }
        Case::Fin => {
            run.host.net.tcp_mut(&stream).shutdown().unwrap();
            run.full(10);
            run.goes(20)
        }
        Case::Abort => {
            run.host.net.abort(stream).unwrap();
            run.full(10);
            run.goes(20)
        }
        Case::StrayReset => {
            run.host.wire.rx.push(peer(9, 1, 1, ACK, 9, b""));
            run.full(10);
            run.goes(20)
        }
        Case::KeepAlive => {
            let options = run.host.net.tcp(&stream).options().unwrap();
            let options = options.keep_alive(Some(Duration::from_secs(3)));
            run.host.net.tcp_mut(&stream).set_options(options).unwrap();
            run.full(3100);
            run.full(3200);
            run.goes(3300)
        }
    }
}

#[test]
fn many_polls_of_a_full_device_are_as_one() {
    for case in [
        Case::Time,
        Case::Ack,
        Case::Write,
        Case::PassiveOpen,
        Case::WindowCloses,
        Case::WindowOpens,
        Case::BareAck,
        Case::Fin,
        Case::Abort,
        Case::StrayReset,
        Case::KeepAlive,
    ] {
        let once = after(case, 1);
        println!("{case:?}: {once:?}");
        assert!(once.iter().any(|went| !went.1.is_empty()), "{case:?}");
        for polls in [2, 3, 10] {
            assert_eq!(after(case, polls), once, "{case:?}, {polls} polls");
        }
    }
}

/// RFC 1122 4.2.3.4: text goes at once when a maximum-sized segment fits the window, when all of
/// it does, or when half the largest window seen can be sent. Else it waits for the override
/// timeout, "in the range 0.1 - 1.0 seconds". A full device before the window opens changes
/// neither.
#[test]
fn text_a_full_device_put_off_uses_a_window_that_opens_enough_at_once() {
    // The largest window seen is 1000 octets, and a maximum-sized segment has 536.
    for (written, window, goes) in [
        (900, 536, Some(536)),
        (900, 500, Some(500)),
        (100, 100, Some(100)),
        (900, 60, None),
        (100, 60, None),
    ] {
        let mut run = Run {
            host: Host::new(),
            polls: 3,
        };
        let (stream, port, nxt) = run.host.open(0, 1000);
        let from_peer = |window| peer(port, ISS + 1, nxt, ACK, window, b"");
        run.host.wire.rx.push(from_peer(0));
        run.host.poll(1);
        run.write(&stream, written);
        run.host.wire.rx.push(peer(9, 1, 1, ACK, 9, b""));
        run.full(5000);
        run.host.wire.room = usize::MAX;
        run.host.wire.rx.push(from_peer(window));
        let mut first = |at| {
            let sent = run.host.poll(at);
            sent.iter()
                .map(|s| s.1.text.len())
                .find(|&octets| octets > 0)
        };
        assert_eq!(first(5100), goes, "{written} octets, window {window}");
        if goes.is_none() {
            let after = (1..=1000).find(|ms| first(5100 + ms) == Some(usize::from(window)));
            assert!(after.is_some_and(|ms| ms >= 100), "{after:?}");
        }
    }
}

/// `count` connections, and a device with room for `room` frames in some polls and for none in
/// the `full` polls between two of them. Each connection always has text, but with `seldom` the
/// first writes only before every tenth poll with room. Gives which one sent, in 80 polls with
/// room.
fn turns(count: usize, room: usize, full: usize, seldom: bool) -> Vec<usize> {
    let mut wire = Wire::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_capacity(count)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    let mut run = Run {
        host: Host { net, wire },
        polls: 1,
    };
    let open: Vec<_> = (0..count).map(|_| run.host.open(0, 4000)).collect();
    let mut waits = vec![false; count];
    let mut turns = Vec::new();
    let mut at = 1;
    for poll in 0..80 {
        for (one, waits) in waits.iter_mut().enumerate() {
            if !*waits && (one > 0 || !seldom || poll % 10 == 0) {
                run.write(&open[one].0, 100);
                *waits = true;
            }
        }
        for _ in 0..full {
            run.full(at);
            at += 1;
        }
        run.host.wire.room = room;
        for (port, sent) in run.host.poll(at) {
            assert_eq!(sent.text.len(), 100);
            let one = open.iter().position(|open| open.1 == port).unwrap();
            turns.push(one);
            waits[one] = false;
            let last = sent.seq.wrapping_add(100);
            (run.host.wire.rx).push(peer(port, ISS + 1, last, ACK, 4000, b""));
        }
        assert_eq!(run.host.wire.room, 0);
        at += 1;
    }
    turns
}

#[test]
fn each_connection_has_its_turn_with_full_polls_in_between() {
    for (count, room) in [(4, 1), (4, 2), (4, 3), (16, 1), (16, 2), (16, 3)] {
        for full in 0..6 {
            let turns = turns(count, room, full, false);
            // Of so many frames in a row, one is each connection's.
            for round in turns.windows(count) {
                let all: BTreeSet<_> = round.iter().collect();
                assert_eq!(
                    all.len(),
                    count,
                    "{room} frames, {full} full polls: {turns:?}"
                );
            }
        }
    }
}

/// A connection that writes only now and then waits for no more than one frame of each busy one.
#[test]
fn a_connection_that_writes_seldom_has_its_turn_beside_busy_ones() {
    for full in 0..6 {
        let turns = turns(4, 1, full, true);
        for ten in turns.chunks(10) {
            assert!(ten[..4].contains(&0), "{full} full polls: {turns:?}");
        }
        let busy = [1, 2, 3].map(|one| turns.iter().filter(|&&turn| turn == one).count());
        assert_eq!(busy, [24; 3], "{full} full polls: {turns:?}");
    }
}

/// RFC 5681 4.1: after a time without text, cwnd falls to the initial window "before beginning
/// transmission". That is when the text is first given to the device. As it goes on waiting for a
/// full one, a poll in between changes nothing.
#[test]
fn a_poll_of_a_full_device_does_not_lower_the_congestion_window() {
    let went = |between: &[i64]| {
        let mut run = Run {
            host: Host::new(),
            polls: 1,
        };
        let (stream, port, nxt) = run.host.open(0, 0xffff);
        run.write(&stream, 4 * 536);
        assert_eq!(run.host.poll(1).len(), 4);
        (run.host.wire.rx).push(peer(port, ISS + 1, nxt + 4 * 536, ACK, 0xffff, b""));
        run.host.poll(1);
        run.write(&stream, 6 * 536);
        run.full(10);
        run.full(1100);
        for &at in between {
            run.full(at);
        }
        run.full(3300);
        run.goes(3310)
    };
    let none = went(&[]);
    assert_eq!(none[0].1.len(), 5);
    assert_eq!(went(&[2200]), none);
}
