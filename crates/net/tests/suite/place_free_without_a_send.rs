//! A place of the Neighbor Cache comes free by time alone, in a call that
//! runs the timers and sends nothing: a router that no longer answers is
//! forgotten (RFC 4861 section 7.3.3). What waited for a place can go, so
//! the host asks to be polled at once.

use fictionet_core::Endpoint;
use fictionet_net::OwnedNet;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;

use super::neighbour_given_up::{ROUTERS, answer, behind, host, send, silent};
use super::no_neighbour_place_free::{frames, put};
use super::support::fixed_pipe::FixedPipe;

const TCP: TcpBuffers = TcpBuffers::new();

/// The router's entry is STALE by now, and a packet to it goes.
const PACKET: i64 = 60_000;
/// Five seconds in DELAY and three probes a second apart: the router is
/// forgotten.
const FORGOTTEN: i64 = PACKET + 8000;
/// Lookups for as many connections take every other place.
const FILLED: i64 = FORGOTTEN - 500;
/// One host more is asked for.
const WAITS: i64 = FORGOTTEN - 400;

/// What waits for a place.
#[derive(Clone, Copy, Debug)]
enum Waits {
    Connection,
    Datagram,
}

/// The last octet of the target of each solicitation, which ends 78 octets
/// into the frame.
fn asked_for(frames: &[Vec<u8>]) -> Vec<u8> {
    let target = frames.iter().filter_map(|frame| frame.get(77));
    target.copied().collect()
}

fn connect(net: &mut OwnedNet, host: u16) {
    let _ = net
        .connect(
            Endpoint::new(silent(host), 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
}

/// When the host asks to be polled at [`FORGOTTEN`], its timers run then by
/// a poll that `sends`, or by one that does not.
fn wake_after(waits: Waits, sends: bool) -> Option<Instant> {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = host(&mut port, &mut wire);
    let _ = send(&mut net, behind(ROUTERS[0]));
    net.poll(Instant::from_millis(5000), &mut port);
    let asked = frames(&mut wire);
    assert_eq!(asked.len(), 1, "control: the router is looked up");
    put(&mut wire, &answer(&asked[0], true));
    for ms in 5000..FORGOTTEN {
        match (ms, waits) {
            (PACKET, _) => drop(send(&mut net, behind(ROUTERS[0]))),
            (FILLED, _) => (0..7).for_each(|host| connect(&mut net, host)),
            (WAITS, Waits::Datagram) => drop(send(&mut net, silent(7))),
            (WAITS, Waits::Connection) => connect(&mut net, 7),
            _ => {}
        }
        net.poll(Instant::from_millis(ms), &mut port);
        let sent = asked_for(&frames(&mut wire));
        if ms == WAITS {
            assert_eq!(sent, [], "control: no place is free");
        }
    }
    let now = Instant::from_millis(FORGOTTEN);
    if sends {
        net.poll(now, &mut port);
        let sent = asked_for(&frames(&mut wire));
        assert_eq!(sent, [107], "control: a place is free");
    } else {
        let _ = net.poll_ingress_single(now, &mut super::NoFrames);
    }
    net.poll_at(now)
}

#[test]
fn a_datagram_goes_once_a_place_is_free() {
    goes(Waits::Datagram);
}

#[test]
fn a_connection_goes_once_a_place_is_free() {
    goes(Waits::Connection);
}

fn goes(waits: Waits) {
    let now = Instant::from_millis(FORGOTTEN);
    let rests = wake_after(waits, true);
    assert!(rests.is_some_and(|at| at > now), "control: {rests:?}");
    assert_eq!(wake_after(waits, false), Some(now));
}
