//! The client under a server that refuses it or gives it a lease too
//! short to use: DHCPNAKs back off as dhcpcd's do (src/dhcp.c,
//! `dhcp_handledhcp`: "If we constantly get NAKS then we should slowly
//! back off", `nakoff` 0, 1, 2, 4 ... seconds up to `NAKOFF_MAX` 60,
//! reset by a DHCPACK), and a lease below dhcpcd's `DHCP_MIN_LEASE` of 20
//! seconds is raised to it (`dhcp_bind`), so neither can make the client
//! send a DHCPDISCOVER every few seconds.

use std::net::Ipv4Addr;

use crate::support;

use fictionet_engine_dhcp::{Phase, SendType};
use support::*;

const MY_IP: Ipv4Addr = ip(192, 168, 1, 42);
const SERVER_IP: Ipv4Addr = ip(192, 168, 1, 1);
const MY_MAC: [u8; 6] = [2, 2, 2, 2, 2, 2];

fn reply(kind: u8, xid: u32, lease_s: u32) -> Vec<u8> {
    Reply::new(kind, xid, MY_IP, MY_MAC)
        .server(SERVER_IP)
        .option(1, &[255, 255, 255, 0])
        .seconds(51, lease_s)
        .bytes()
}

fn nak(xid: u32) -> Vec<u8> {
    Reply::new(NAK, xid, Ipv4Addr::UNSPECIFIED, MY_MAC)
        .server(SERVER_IP)
        .bytes()
}

/// From a DHCPDISCOVER just sent to REQUESTING: the DHCPREQUEST's 'xid'
/// and moment.
fn request(run: &mut Run, discover_xid: u32) -> (u32, u64) {
    run.receive(reply(OFFER, discover_xid, 3600));
    assert_eq!(run.c.phase(), Phase::Requesting);
    let request = only(&run.drain(), SendType::Request);
    (request.xid, run.now())
}

/// After a DHCPNAK: the moment of the next DHCPDISCOVER and its 'xid'.
fn next_discover(run: &mut Run) -> (u64, u32) {
    let at = run.now();
    let events = run.until(at + 120_000, discovered);
    let (moment, outputs) = events.last().expect("a DHCPDISCOVER");
    (*moment, only(outputs, SendType::Discover).xid)
}

/// dhcpcd's delay before the DHCPDISCOVER after the `n`th DHCPNAK in a
/// row (from 1): 0, then 1, 2, 4 ... seconds, at most 60.
fn nakoff_ms(n: u32) -> u64 {
    if n == 1 {
        return 0;
    }
    (1000u64 << (n - 2)).min(60_000)
}

#[test]
fn naks_in_a_row_back_off_to_a_minute() {
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(MY_MAC), draw);
        let mut xid = run.discover().xid;
        for n in 1..=10 {
            let (request_xid, _) = request(&mut run, xid);
            run.receive(nak(request_xid));
            assert_eq!(run.c.phase(), Phase::Init);
            let naked = run.now();
            let (moment, next) = next_discover(&mut run);
            // The RFC 2131 section 4.4.1 wait of one to ten seconds, after
            // the backoff.
            let wait = nakoff_ms(n);
            assert!(
                (naked + wait + 1000..=naked + wait + 10_000).contains(&moment),
                "NAK {n}: DHCPDISCOVER {} ms after it",
                moment - naked
            );
            xid = next;
        }
    }
}

#[test]
fn an_ack_resets_the_backoff() {
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(MY_MAC), draw);
        let mut xid = run.discover().xid;
        for _ in 0..5 {
            let (request_xid, _) = request(&mut run, xid);
            run.receive(nak(request_xid));
            xid = next_discover(&mut run).1;
        }
        let (request_xid, _) = request(&mut run, xid);
        run.receive(reply(ACK, request_xid, 3600));
        run.clear(MY_IP);
        let t1 = run.c.wake().unwrap().as_millis();
        let events = run.timeline(t1);
        let renewal = only(&events[0].1, SendType::Request);
        run.receive(nak(renewal.xid));
        assert!(stopped(&run.drain(), MY_IP));
        let naked = run.now();
        let (moment, _) = next_discover(&mut run);
        assert!((naked + 1000..=naked + 10_000).contains(&moment));
    }
}

#[test]
fn naks_send_few_discovers() {
    // Every DHCPREQUEST refused for ten minutes: dhcpcd's backoff allows
    // the eight DHCPDISCOVERs up to its 60 second cap and then one a
    // minute, where a fixed one to ten second restart sends one every few
    // seconds.
    let horizon = 600_000;
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(MY_MAC), draw);
        let begun = run.now();
        let mut xid = run.discover().xid;
        let mut discovers = 1;
        while run.now() < begun + horizon {
            let (request_xid, _) = request(&mut run, xid);
            run.receive(nak(request_xid));
            let (_, next) = next_discover(&mut run);
            discovers += 1;
            xid = next;
        }
        assert!(discovers <= 18, "{discovers} DHCPDISCOVERs");
    }
}

#[test]
fn a_zero_lease_is_raised_to_twenty_seconds() {
    // dhcpcd `dhcp_bind`: "minimum lease is 20 seconds". The client binds
    // and keeps the address until 20 seconds after its DHCPREQUEST.
    for lease_s in [0, 1, 19, 20] {
        for draw in ALL_DRAWS {
            let mut run = Run::new(config(MY_MAC), draw);
            let xid = run.discover().xid;
            let (request_xid, sent) = request(&mut run, xid);
            run.receive(reply(ACK, request_xid, lease_s));
            run.clear(MY_IP);
            let events = run.until(sent + 60_000, |o| stopped(o, MY_IP));
            let (end, outputs) = events.last().expect("the lease ends");
            assert!(stopped(outputs, MY_IP));
            assert_eq!(*end, sent + 20_000, "lease of {lease_s} s");
        }
    }
}
