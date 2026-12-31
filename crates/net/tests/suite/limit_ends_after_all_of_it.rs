//! A time limit that starts within a millisecond ends the connection only when all of it has passed, and
//! `poll_at` names the moment.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, FIN, Host, ISS, RST, SYN, peer};
use fictionet_net::TcpStream;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};

const TCP: TcpBuffers = TcpBuffers::new();

fn set_limit(host: &mut Host, stream: &TcpStream, limit: Duration) {
    let options = host.net.tcp(stream).options().unwrap().timeout(Some(limit));
    host.net.tcp_mut(stream).set_options(options).unwrap();
}

/// When the next poll is needed, after the one at `now`.
fn due(host: &mut Host, now: i64) -> i64 {
    host.net
        .poll_at(Instant::from_micros(now))
        .unwrap()
        .total_micros()
}

/// Polls and gives the flags of the segments that go.
fn poll(host: &mut Host, now: i64) -> Vec<u8> {
    host.net.poll(Instant::from_micros(now), &mut host.wire);
    host.wire.tx.drain(..).map(|packet| packet[33]).collect()
}

/// Polls whenever `poll_at` says, from `now` on, until the connection ends: not before `limit` has passed since
/// `start`, and by two milliseconds after. A poll before the end sends something. Gives when the connection is over.
fn ends_after(
    host: &mut Host,
    stream: &TcpStream,
    start: i64,
    mut now: i64,
    limit: Duration,
) -> i64 {
    let end = start + limit.total_micros() as i64;
    loop {
        now = due(host, now);
        host.net.poll(Instant::from_micros(now), &mut host.wire);
        let sent = host.wire.tx.drain(..).count();
        if !host.net.tcp(stream).status().unwrap().is_open {
            break;
        }
        assert!(sent > 0, "nothing to do at {now} us");
        assert!(
            now < end + 2000,
            "open at {now} us, the limit was up at {end}"
        );
    }
    assert!(now >= end, "over at {now} us, the limit is up at {end}");
    now
}

/// Dials 900 us into a millisecond, where nobody answers. Gives when the connection is over.
fn dials(limit: Duration) -> i64 {
    let mut host = Host::new();
    host.net.poll(Instant::from_micros(900), &mut host.wire);
    let stream = host.dial();
    set_limit(&mut host, &stream, limit);
    host.net.poll(Instant::from_micros(900), &mut host.wire);
    ends_after(&mut host, &stream, 900, 900, limit)
}

/// Sends octets 900 us into a millisecond on a connection that is up, and the peer acknowledges none. The limit is
/// set at `set`.
fn sends(limit: Duration, set: i64) {
    let mut host = Host::new();
    let (stream, ..) = host.open(0, 1000);
    let start = 10_900;
    if set < start {
        set_limit(&mut host, &stream, limit);
    }
    host.net.tcp_mut(&stream).send(b"abc").unwrap();
    host.net.poll(Instant::from_micros(start), &mut host.wire);
    assert_eq!(host.wire.tx.drain(..).count(), 1);
    if set > start {
        host.net.poll(Instant::from_micros(set), &mut host.wire);
        set_limit(&mut host, &stream, limit);
    }
    ends_after(&mut host, &stream, start, set.max(start), limit);
}

/// RFC 9293 3.9.1.1: "If data is not successfully delivered to the destination within the timeout period, the TCP
/// endpoint will abort the connection."
#[test]
fn a_dial_ends_when_all_of_the_time_set_for_it_has_passed() {
    dials(Duration::from_millis(1002));
}

/// The SYN goes again in the millisecond before the limit is up.
#[test]
fn a_dial_ends_after_a_limit_as_long_as_the_first_retransmission_timeout() {
    dials(Duration::from_millis(1000));
}

#[test]
fn a_dial_ends_after_a_limit_that_is_no_whole_number_of_milliseconds() {
    dials(Duration::from_micros(1_002_700));
}

/// RFC 9293 3.8.3: "R2 for a SYN segment MUST be set large enough to provide retransmission of the segment for at
/// least 3 minutes".
#[test]
fn a_dial_without_a_limit_goes_on_for_three_minutes() {
    let mut host = Host::new();
    host.net.poll(Instant::from_micros(900), &mut host.wire);
    let stream = host.dial();
    for at in [900, 1_001_000, 3_002_000, 7_003_000, 180_000_000] {
        host.net.poll(Instant::from_micros(at), &mut host.wire);
    }
    assert!(host.net.tcp(&stream).status().unwrap().is_open);
}

#[test]
fn data_without_an_answer_ends_the_connection_when_all_of_the_limit_has_passed() {
    sends(Duration::from_millis(1002), 0);
}

#[test]
fn a_limit_set_with_data_in_flight_runs_from_when_the_data_went() {
    sends(Duration::from_millis(1002), 500_300);
}

/// What the program reads back is its limit in whole milliseconds, rounded down. Setting that again changes nothing.
/// The dial ends at `ends`: TCP counts the limit rounded up and a millisecond more, from the millisecond the dial is
/// in. A dial is over after three minutes, so none shows the end of the longest.
#[test]
fn a_limit_read_back_and_set_again_stays() {
    for (set, whole, ends) in [
        (0, 0, Some(1_000)),
        (999, 0, Some(2_000)),
        (1_000_000, 1_000_000, Some(1_001_000)),
        (1_001_300, 1_001_000, Some(1_003_000)),
        (u64::MAX, u64::MAX / 1000 * 1000, None),
    ] {
        if let Some(ends) = ends {
            assert_eq!(dials(Duration::from_micros(set)), ends, "{set} us set");
        }
        let mut host = Host::new();
        host.net.poll(Instant::from_micros(900), &mut host.wire);
        let stream = host.dial();
        let mut limit = Duration::from_micros(set);
        for _ in 0..2 {
            set_limit(&mut host, &stream, limit);
            limit = host
                .net
                .tcp(&stream)
                .options()
                .unwrap()
                .get_timeout()
                .unwrap();
            assert_eq!(limit, Duration::from_micros(whole), "{set} us set");
        }
        if set == 1_001_300 {
            host.net.poll(Instant::from_micros(900), &mut host.wire);
            host.wire.tx.clear();
            ends_after(&mut host, &stream, 900, 900, limit);
        }
    }
}

/// Polls so late that a retransmission timer runs out three minutes less 900 us after the first segment. What waits
/// goes again.
fn goes_on_for_three_minutes(host: &mut Host) {
    for at in [900, 1_001_000, 3_002_000, 7_003_000, 180_000_000] {
        assert_eq!(poll(host, at).len(), 1, "at {at} us");
    }
}

#[test]
fn a_listeners_syn_ack_goes_on_for_three_minutes() {
    let mut host = Host::new();
    let _listener = host.net.listen(4000, 1, TCP, TcpOptions::new()).unwrap();
    host.wire.rx.push(peer(4000, ISS, 0, SYN, 1000, b""));
    goes_on_for_three_minutes(&mut host);
}

/// The answer to the SYN and the data come in the millisecond of the dial, and the peer acknowledges no data.
#[test]
fn data_goes_on_for_three_minutes_after_the_dial() {
    let mut host = Host::new();
    host.net.poll(Instant::from_micros(900), &mut host.wire);
    let stream = host.dial();
    host.net.poll(Instant::from_micros(900), &mut host.wire);
    let syn = host.wire.tx.remove(0);
    let port = u16::from_be_bytes([syn[20], syn[21]]);
    let nxt = u32::from_be_bytes([syn[24], syn[25], syn[26], syn[27]]).wrapping_add(1);
    host.wire
        .rx
        .push(peer(port, ISS, nxt, SYN | ACK, 1000, b""));
    assert_eq!(poll(&mut host, 900), [ACK]);
    host.net.tcp_mut(&stream).send(b"abc").unwrap();
    goes_on_for_three_minutes(&mut host);
}

/// The peer is heard last at `HEARD`. Keep-alives go `every` so often, but for the first no sooner than the
/// retransmission timeout of a second after the one before, and each 900 us into a millisecond. Gives when the last
/// one went and when the connection is over.
const HEARD: i64 = 10_900;
fn keeps_alive(every: Duration, limit: Option<Duration>) -> (i64, i64) {
    let mut host = Host::new();
    let (stream, port, nxt) = host.open(0, 1000);
    host.wire.rx.push(peer(port, ISS + 1, nxt, ACK, 1000, b""));
    assert_eq!(poll(&mut host, HEARD), []);
    let options = host
        .net
        .tcp(&stream)
        .options()
        .unwrap()
        .keep_alive(Some(every))
        .timeout(limit);
    host.net.tcp_mut(&stream).set_options(options).unwrap();
    poll(&mut host, HEARD);
    let mut last = HEARD;
    let mut wait = every.total_micros() as i64;
    loop {
        let at = due(&mut host, last);
        let sent = poll(&mut host, at + 900);
        if !host.net.tcp(&stream).status().unwrap().is_open {
            return (last, at);
        }
        assert_eq!(sent, [ACK]);
        assert!(
            (last + wait..last + wait + 2000).contains(&at),
            "at {at} us, {wait} us after {last}"
        );
        last = at + 900;
        wait = wait.max(1_000_000);
    }
}

/// RFC 9293 3.8.4: keep-alives go when nothing came "within an interval (MUST-26)". Without a limit the connection ends
/// an interval after the ninth.
#[test]
fn keep_alives_wait_for_all_of_the_interval() {
    for every in [1_000, 1_002_000] {
        let (last, over) = keeps_alive(Duration::from_micros(every), None);
        let end = last + every.max(1_000_000) as i64;
        assert!(
            (end..end + 2000).contains(&over),
            "over at {over}, not {end}"
        );
    }
}

/// With a limit the connection ends when nothing came for that long, but no sooner than a second after the last
/// keep-alive.
#[test]
fn a_limit_with_keep_alives_ends_the_connection_when_all_of_it_has_passed() {
    for limit in [7_005_000, 7_005_700, 6_500_000] {
        let (last, over) = keeps_alive(Duration::from_secs(3), Some(Duration::from_micros(limit)));
        let end = (HEARD + limit as i64).max(last + 1_000_000);
        assert!(
            (end..end + 2000).contains(&over),
            "over at {over}, not {end}"
        );
    }
}

/// A connection the program gave up waits in FIN-WAIT-2 for a minute, or for three and a half retransmission timeouts
/// if that is longer. It is over when a segment gets a reset.
#[test]
fn a_connection_given_up_waits_for_all_of_the_time_for_the_peers_fin() {
    for (resends, wait) in [(0, 60_000_000), (5, 112_000_000)] {
        let mut host = Host::new();
        let (stream, port, nxt) = host.open(0, 1000);
        host.net.close(stream).unwrap();
        let mut at = 10_900;
        assert_eq!(poll(&mut host, at), [FIN | ACK]);
        for _ in 0..resends {
            at = due(&mut host, at) + 900;
            assert_eq!(poll(&mut host, at), [FIN | ACK]);
        }
        let ack = peer(port, ISS + 1, nxt.wrapping_add(1), ACK, 1000, b"");
        host.wire.rx.push(ack.clone());
        assert_eq!(poll(&mut host, at), []);
        let over = due(&mut host, at);
        let end = at + wait;
        assert!(
            (end..end + 2000).contains(&over),
            "over at {over}, not {end}"
        );
        poll(&mut host, over);
        host.wire.rx.push(ack);
        assert_eq!(poll(&mut host, over), [RST]);
    }
}
