//! smoltcp 0.14.0's DHCPv4 client tests (src/socket/dhcpv4.rs, mod test)
//! and its captured messages (src/wire/dhcpv4.rs), ported as scenarios on
//! our public step API. smoltcp compares whole emitted packets and fixed
//! retry moments of its own policy; these check what RFC 2131 and RFC 2132
//! fix: the state reached, the fields Table 5 fixes for each send, the
//! RFC 2131 section 4.1 backoff and section 4.4.5 renewal schedule, and
//! lease times summed from the DHCPREQUEST's send. Where smoltcp's own
//! policy differs and the RFC allows both, the RFC's property is checked.
//!
//! Not ported: `test_bind_different_ports` (RFC 2131 section 4.1 fixes
//! ports 67 and 68, and our sends carry no port) and
//! `test_min_max_renew_timeout` (a smoltcp setting with no RFC
//! counterpart; the section 4.4.5 rule it bounds is checked below).

use std::net::Ipv4Addr;

use crate::support;

use fictionet_engine_dhcp::{Builder, ClientId, Command, Notice, Output, Phase, SendType};
use support::*;

const MY_IP: Ipv4Addr = ip(192, 168, 1, 42);
const SERVER_IP: Ipv4Addr = ip(192, 168, 1, 1);
const DNS_IPS: [Ipv4Addr; 3] = [ip(1, 1, 1, 1), ip(1, 1, 1, 2), ip(1, 1, 1, 3)];
const MY_MAC: [u8; 6] = [2, 2, 2, 2, 2, 2];
const LEASE: u64 = 1000 * 1000;

/// smoltcp's client sends a client identifier of type 1 and its MAC. Its
/// test server echoes none, as servers before RFC 6842 did; such replies
/// are matched on 'chaddr' (RFC 2131 section 4.4.1).
fn smoltcp_config() -> Builder<'static> {
    config(MY_MAC).client_id(ClientId::Hardware)
}

fn dns() -> Vec<u8> {
    DNS_IPS.iter().flat_map(|a| a.octets()).collect()
}

/// smoltcp's `dhcp_offer()` and `dhcp_ack()`.
fn reply(kind: u8, xid: u32) -> Vec<u8> {
    Reply::new(kind, xid, MY_IP, MY_MAC)
        .server(SERVER_IP)
        .option(3, &SERVER_IP.octets())
        .option(1, &[255, 255, 255, 0])
        .option(6, &dns())
        .seconds(51, 1000)
        .bytes()
}

/// smoltcp's `DHCP_NAK`.
fn nak(xid: u32) -> Vec<u8> {
    Reply::new(NAK, xid, Ipv4Addr::UNSPECIFIED, MY_MAC)
        .server(SERVER_IP)
        .bytes()
}

/// To REQUESTING: the DHCPDISCOVER, the offer, the DHCPREQUEST and its
/// moment.
fn requesting(run: &mut Run) -> (u32, u64) {
    let discover = run.discover();
    run.receive(reply(OFFER, discover.xid));
    assert_eq!(run.c.phase(), Phase::Requesting);
    let request = only(&run.drain(), SendType::Request);
    select_shape(&request, SERVER_IP, MY_IP);
    // RFC 2131 section 4.4.1: the same 'xid' as the DHCPOFFER.
    assert_eq!(request.xid, discover.xid);
    (request.xid, run.now())
}

/// A lease's moments, seen from outside: T1, T2 and expiry are the first
/// RENEWING send, the first REBINDING send and the address withdrawal,
/// with no answer to either.
#[derive(Debug)]
struct Seen {
    t1: u64,
    t2: u64,
    expires: u64,
    renewals: Vec<u64>,
    rebinds: Vec<u64>,
}

fn unanswered(run: &mut Run, horizon: u64) -> Seen {
    let mut renewals = Vec::new();
    let mut rebinds = Vec::new();
    let mut expires = None;
    for (moment, outputs) in run.until(horizon, |o| stopped(o, MY_IP)) {
        for send in sends(&outputs) {
            if send.link_broadcast {
                if send.kind == SendType::Discover {
                    continue;
                }
                rebind_shape(&send, MY_IP);
                rebinds.push(moment);
            } else {
                renew_shape(&send, MY_IP, SERVER_IP);
                renewals.push(moment);
            }
        }
        if stopped(&outputs, MY_IP) {
            expires = Some(moment);
            break;
        }
    }
    Seen {
        t1: renewals[0],
        t2: rebinds[0],
        expires: expires.expect("the lease expires"),
        renewals,
        rebinds,
    }
}

/// RFC 2131 section 4.4.5: retransmit halfway to `target`, at least 60
/// seconds later, while that is before it.
fn halfway_schedule(first: u64, target: u64) -> Vec<u64> {
    let mut moments = vec![first];
    loop {
        let last = *moments.last().unwrap();
        let next = last + ((target - last) / 2).max(60_000);
        if next >= target {
            return moments;
        }
        moments.push(next);
    }
}

fn bound(run: &mut Run) -> u64 {
    let (xid, sent) = requesting(run);
    run.receive(reply(ACK, xid));
    run.clear(MY_IP);
    sent
}

#[test]
fn test_bind() {
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        let (xid, sent) = requesting(&mut run);
        run.receive(reply(ACK, xid));
        let cfg = run.clear(MY_IP);
        assert_eq!(cfg.address, MY_IP);
        assert_eq!(
            option_value(&cfg, 3).map(|v| addresses(&v)),
            Some(vec![SERVER_IP])
        );
        assert_eq!(
            option_value(&cfg, 6).map(|v| addresses(&v)),
            Some(DNS_IPS.to_vec())
        );
        assert_eq!(option_value(&cfg, 1), Some(vec![255, 255, 255, 0]));
        // RFC 2131 section 4.4.1: expiry is the DHCPREQUEST's send plus
        // the lease. Section 4.4.5: T1 and T2 default to 0.5 and 0.875 of
        // it, with fuzz, ordered T1 < T2 < expiry.
        let seen = unanswered(&mut run, sent + 2 * LEASE);
        assert_eq!(seen.expires, sent + LEASE);
        assert!(sent < seen.t1 && seen.t1 < seen.t2 && seen.t2 < seen.expires);
    }
}

#[test]
fn test_discover_retransmit() {
    // smoltcp retransmits every 10 seconds. RFC 2131 section 4.1: 4
    // seconds, doubled up to 64, each randomized by -1 to +1 second.
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        let first = run.discover();
        let mut last = run.now();
        for center in [4_000, 8_000, 16_000, 32_000, 64_000, 64_000] {
            let events = run.timeline(last + center + 1000);
            assert_eq!(events.len(), 1, "{draw:?} {events:?}");
            let (moment, outputs) = &events[0];
            assert!(
                (last + center - 1000..=last + center + 1000).contains(moment),
                "{draw:?}: {moment} after {last}"
            );
            let again = only(outputs, SendType::Discover);
            selecting_shape(&again);
            assert_eq!(again.xid, first.xid);
            last = *moment;
        }
        // It still works after the retransmissions.
        run.receive(reply(OFFER, first.xid));
        let request = only(&run.drain(), SendType::Request);
        select_shape(&request, SERVER_IP, MY_IP);
    }
}

#[test]
fn test_request_retransmit() {
    // smoltcp retransmits at 5, 10 and 20 seconds; RFC 2131 section 4.1
    // gives the same backoff as for DHCPDISCOVER.
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        let (xid, sent) = requesting(&mut run);
        let mut last = sent;
        for center in [4_000, 8_000, 16_000] {
            let events = run.timeline(last + center + 1000);
            assert_eq!(events.len(), 1, "{draw:?} {events:?}");
            let (moment, outputs) = &events[0];
            assert!((last + center - 1000..=last + center + 1000).contains(moment));
            let again = only(outputs, SendType::Request);
            select_shape(&again, SERVER_IP, MY_IP);
            assert_eq!(again.xid, xid);
            last = *moment;
        }
        // An ACK after the last retransmission binds. With one 'xid' for
        // every retransmission, the ACK may answer any of them: the lease
        // runs from the first DHCPREQUEST at the earliest and from the
        // ACK at the latest.
        run.receive(reply(ACK, xid));
        run.clear(MY_IP);
        let seen = unanswered(&mut run, last + 2 * LEASE);
        assert!(
            (sent + LEASE..=last + LEASE).contains(&seen.expires),
            "{seen:?}"
        );
    }
}

#[test]
fn test_request_timeout() {
    // RFC 2131 sections 3.1 and 4.4.1: with no DHCPACK or DHCPNAK after
    // the retransmissions, back to INIT and discovery again.
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        requesting(&mut run);
        let mut requests = 1;
        let mut failed = None;
        let gave_up = |o: &[Output<Buf>]| {
            o.iter()
                .any(|o| matches!(o, Output::Notice(Notice::FailedAndRestarting)))
        };
        let horizon = run.now() + 200_000;
        for (moment, outputs) in run.until(horizon, gave_up) {
            requests += sends(&outputs)
                .iter()
                .filter(|s| s.kind == SendType::Request)
                .count();
            if outputs
                .iter()
                .any(|o| matches!(o, Output::Notice(Notice::FailedAndRestarting)))
            {
                failed = Some(moment);
                break;
            }
        }
        let failed = failed.expect("gives up");
        assert_eq!(requests, 4);
        assert_eq!(run.c.phase(), Phase::Init);
        assert_eq!(run.c.address(), None);
        // RFC 2131 section 4.4.1: SHOULD wait one to ten seconds in INIT.
        let events = run.until(failed + 10_000, discovered);
        assert_eq!(events.len(), 1);
        let (moment, outputs) = &events[0];
        assert!((failed + 1000..=failed + 10_000).contains(moment));
        let discover = only(outputs, SendType::Discover);
        // It still works.
        run.receive(reply(OFFER, discover.xid));
        only(&run.drain(), SendType::Request);
    }
}

#[test]
fn test_request_nak() {
    // RFC 2131 section 4.4.1: a DHCPNAK restarts configuration. smoltcp
    // sends the DHCPDISCOVER at once; the RFC's one to ten second INIT
    // delay applies to ours.
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        let (xid, _) = requesting(&mut run);
        run.receive(nak(xid));
        assert_eq!(run.c.phase(), Phase::Init);
        assert_eq!(run.c.address(), None);
        let at = run.now();
        let events = run.until(at + 10_000, discovered);
        assert_eq!(events.len(), 1);
        assert!((at + 1000..=at + 10_000).contains(&events[0].0));
        selecting_shape(&only(&events[0].1, SendType::Discover));
    }
}

#[test]
fn test_renew() {
    // RFC 2131 section 4.4.5: at T1 a unicast DHCPREQUEST; the lease is not
    // extended until the DHCPACK, which restarts it from that request.
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        let sent = bound(&mut run);
        let t1 = run.c.wake().unwrap().as_millis();
        assert!(sent < t1 && t1 < sent + LEASE);
        let events = run.timeline(t1);
        assert_eq!(events.len(), 1);
        assert_eq!(run.c.phase(), Phase::Renewing);
        let renewal = only(&events[0].1, SendType::Request);
        renew_shape(&renewal, MY_IP, SERVER_IP);
        assert!(initialized(&events[0].1).is_none());
        run.receive(reply(ACK, renewal.xid));
        assert_eq!(run.c.phase(), Phase::Bound);
        assert_eq!(initialized(&run.drain()).map(|c| c.address), Some(MY_IP));
        let seen = unanswered(&mut run, t1 + 2 * LEASE);
        assert_eq!(seen.expires, t1 + LEASE);
        assert!(t1 < seen.t1 && seen.t1 < seen.t2);
    }
}

#[test]
fn test_renew_rebind_retransmit() {
    // RFC 2131 section 4.4.5: in RENEWING, retransmit after half the time
    // to T2, at least 60 seconds; in REBINDING, half the time to expiry.
    // smoltcp's moments (500, 687.5, 781.25, 841.25, then 875, 937.5,
    // 997.5) are this rule on its unfuzzed T1 and T2.
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        let sent = bound(&mut run);
        let seen = unanswered(&mut run, sent + 2 * LEASE);
        assert_eq!(
            seen.renewals,
            halfway_schedule(seen.t1, seen.t2),
            "{draw:?}"
        );
        assert_eq!(
            seen.rebinds,
            halfway_schedule(seen.t2, seen.expires),
            "{draw:?}"
        );

        // It still works: an ACK to the last rebinding request binds again.
        let mut run = Run::new(smoltcp_config(), draw);
        bound(&mut run);
        let last = *seen.rebinds.last().unwrap();
        let mut xid = None;
        for (_, outputs) in run.timeline(last) {
            for send in sends(&outputs) {
                xid = Some(send.xid);
            }
        }
        assert_eq!(run.c.phase(), Phase::Rebinding);
        run.receive(reply(ACK, xid.unwrap()));
        assert_eq!(run.c.phase(), Phase::Bound);
        assert_eq!(run.c.address(), Some(MY_IP));
        assert_eq!(initialized(&run.drain()).map(|c| c.address), Some(MY_IP));
        // Timed from the first rebinding request at the earliest (one
        // 'xid' throughout) and this one at the latest.
        let again = unanswered(&mut run, last + 2 * LEASE);
        assert!((seen.t2 + LEASE..=last + LEASE).contains(&again.expires));
    }
}

#[test]
fn test_renew_rebind_timeout() {
    // RFC 2131 section 4.4.5: at expiry, stop using the address, go to
    // INIT and discover again (after the section 4.4.1 INIT delay).
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        let sent = bound(&mut run);
        let seen = unanswered(&mut run, sent + 2 * LEASE);
        assert_eq!(seen.expires, sent + LEASE);
        assert_eq!(run.c.phase(), Phase::Init);
        assert_eq!(run.c.address(), None);
        let events = run.until(seen.expires + 10_000, discovered);
        assert_eq!(events.len(), 1);
        assert!((seen.expires + 1000..=seen.expires + 10_000).contains(&events[0].0));
        selecting_shape(&only(&events[0].1, SendType::Discover));
        assert_eq!(run.c.phase(), Phase::Selecting);
    }
}

#[test]
fn test_renew_nak() {
    // RFC 2131 section 4.4.5 and 3.2: a DHCPNAK halts use of the address
    // and returns to INIT.
    for draw in ALL_DRAWS {
        let mut run = Run::new(smoltcp_config(), draw);
        bound(&mut run);
        let t1 = run.c.wake().unwrap().as_millis();
        let events = run.timeline(t1);
        let renewal = only(&events[0].1, SendType::Request);
        run.receive(nak(renewal.xid));
        assert!(stopped(&run.drain(), MY_IP));
        assert_eq!(run.c.address(), None);
        assert_eq!(run.c.phase(), Phase::Init);
        let at = run.now();
        let events = run.until(at + 10_000, discovered);
        assert_eq!(events.len(), 1);
        assert!((at + 1000..=at + 10_000).contains(&events[0].0));
        selecting_shape(&only(&events[0].1, SendType::Discover));
    }
}

// Captures from smoltcp src/wire/dhcpv4.rs (0BSD).

/// `ACK_DNS_SERVER_BYTES`: a captured DHCPACK with 'ciaddr' 10.255.6.145,
/// no 'yiaddr' and no lease time: the answer to a DHCPINFORM (RFC 2131
/// section 4.3.5).
fn ack_dns_server_bytes() -> Vec<u8> {
    let mut bytes = vec![0; 236];
    bytes[..34].copy_from_slice(&[
        0x02, 0x01, 0x06, 0x00, 0xcc, 0x34, 0x75, 0xab, 0x00, 0x00, 0x80, 0x00, 0x0a, 0xff, 0x06,
        0x91, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0xff, 0x06, 0xfe, 0x34, 0x17,
        0xeb, 0xc9, 0xaa, 0x2f,
    ]);
    bytes.extend_from_slice(&[
        0x63, 0x82, 0x53, 0x63, 0x35, 0x01, 0x05, 0x36, 0x04, 0xa3, 0x01, 0x4a, 0x16, 0x01, 0x04,
        0xff, 0xff, 0xff, 0x00, 0x2b, 0x05, 0xdc, 0x03, 0x4e, 0x41, 0x50, 0x0f, 0x15, 0x6e, 0x61,
        0x74, 0x2e, 0x70, 0x68, 0x79, 0x73, 0x69, 0x63, 0x73, 0x2e, 0x6f, 0x78, 0x2e, 0x61, 0x63,
        0x2e, 0x75, 0x6b, 0x00, 0x03, 0x04, 0x0a, 0xff, 0x06, 0xfe, 0x06, 0x10, 0xa3, 0x01, 0x4a,
        0x06, 0xa3, 0x01, 0x4a, 0x07, 0xa3, 0x01, 0x4a, 0x03, 0xa3, 0x01, 0x4a, 0x04, 0x2c, 0x10,
        0xa3, 0x01, 0x4a, 0x03, 0xa3, 0x01, 0x4a, 0x04, 0xa3, 0x01, 0x4a, 0x06, 0xa3, 0x01, 0x4a,
        0x07, 0x2e, 0x01, 0x08, 0xff,
    ]);
    bytes
}

/// `ACK_LEASE_TIME_BYTES`: a captured DHCPACK of 10.34.16.11 from server
/// 10.34.16.10 with a 598-second lease, padded to 300 octets.
fn ack_lease_time_bytes() -> Vec<u8> {
    let mut bytes = vec![0; 236];
    bytes[..34].copy_from_slice(&[
        0x02, 0x01, 0x06, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x0a, 0x22, 0x10, 0x0b, 0x0a, 0x22, 0x10, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x04, 0x91,
        0x62, 0xd2, 0xa8, 0x6f,
    ]);
    bytes.extend_from_slice(&[
        0x63, 0x82, 0x53, 0x63, 0x35, 0x01, 0x05, 0x36, 0x04, 0x0a, 0x22, 0x10, 0x0a, 0x33, 0x04,
        0x00, 0x00, 0x02, 0x56, 0x01, 0x04, 0xff, 0xff, 0xff, 0x00, 0x03, 0x04, 0x0a, 0x22, 0x10,
        0x0a, 0xff,
    ]);
    bytes.resize(300, 0);
    bytes
}

/// `DISCOVER_BYTES`: a client's DHCPDISCOVER, padded as captured.
fn discover_bytes() -> Vec<u8> {
    let mut bytes = vec![0; 236];
    bytes[..34].copy_from_slice(&[
        0x01, 0x01, 0x06, 0x00, 0x00, 0x00, 0x3d, 0x1d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0b,
        0x82, 0x01, 0xfc, 0x42,
    ]);
    bytes.extend_from_slice(&[
        0x63, 0x82, 0x53, 0x63, 0x35, 0x01, 0x01, 0x3d, 0x07, 0x01, 0x00, 0x0b, 0x82, 0x01, 0xfc,
        0x42, 0x32, 0x04, 0x00, 0x00, 0x00, 0x00, 0x39, 0x2, 0x5, 0xdc, 0x37, 0x04, 0x01, 0x03,
        0x06, 0x2a, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    ]);
    bytes
}

#[test]
fn test_parse_ack_dns_servers_as_inform_answer() {
    // smoltcp keeps the first three of the four DNS servers (its issue
    // 305). RFC 2132 section 3.8: the option lists servers in order of
    // preference; the configuration must keep all four.
    let client = ip(10, 255, 6, 145);
    let hw = [0x34, 0x17, 0xeb, 0xc9, 0xaa, 0x2f];
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(hw), draw);
        run.command(Command::Inform(client));
        let inform = only(&run.drain(), SendType::Inform);
        assert_eq!(inform.ciaddr, client);
        let mut bytes = ack_dns_server_bytes();
        bytes[4..8].copy_from_slice(&inform.xid.to_be_bytes());
        run.receive(bytes);
        assert_eq!(run.c.phase(), Phase::Informed);
        // RFC 2131 section 3.4: no lease, so no address to withdraw later.
        assert_eq!(run.c.address(), None);
        assert_eq!(run.c.wake(), None);
        let cfg = initialized(&run.drain()).expect("configured");
        assert_eq!(cfg.address, client);
        assert_eq!(
            option_value(&cfg, 6).map(|v| addresses(&v)),
            Some(vec![
                ip(163, 1, 74, 6),
                ip(163, 1, 74, 7),
                ip(163, 1, 74, 3),
                ip(163, 1, 74, 4)
            ])
        );
        assert_eq!(
            option_value(&cfg, 3).map(|v| addresses(&v)),
            Some(vec![ip(10, 255, 6, 254)])
        );
        assert_eq!(
            option_value(&cfg, 15).as_deref(),
            Some(&b"nat.physics.ox.ac.uk\0"[..])
        );
        // RFC 2132 section 3.3 and RFC 1122 section 3.3.6: the subnet
        // broadcast address from the mask.
        assert_eq!(cfg.broadcast, Some(ip(10, 255, 6, 255)));
        // RFC 2132 section 8.4: vendor information (option 43) only for a
        // recognized vendor class; this client has none.
        assert!(!cfg.vendor);
    }
}

#[test]
fn test_parse_ack_lease_duration_binds_for_598_seconds() {
    let address = ip(10, 34, 16, 11);
    let server = ip(10, 34, 16, 10);
    let hw = [0x04, 0x91, 0x62, 0xd2, 0xa8, 0x6f];
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(hw), draw);
        let discover = run.discover();
        run.receive(
            Reply::new(OFFER, discover.xid, address, hw)
                .server(server)
                .seconds(51, 598)
                .bytes(),
        );
        let request = only(&run.drain(), SendType::Request);
        select_shape(&request, server, address);
        let sent = run.now();
        let mut bytes = ack_lease_time_bytes();
        bytes[4..8].copy_from_slice(&request.xid.to_be_bytes());
        run.receive(bytes);
        let cfg = run.clear(address);
        assert_eq!(
            option_value(&cfg, 3).map(|v| addresses(&v)),
            Some(vec![server])
        );
        // RFC 2131 section 4.4.1: expiry at the DHCPREQUEST plus 598 s.
        let mut expires = None;
        for (moment, outputs) in run.until(sent + 2_000_000, |o| stopped(o, address)) {
            if stopped(&outputs, address) {
                expires = Some(moment);
                break;
            }
        }
        assert_eq!(expires, Some(sent + 598_000));
    }
}

#[test]
fn test_parse_discover_is_not_taken_as_a_reply() {
    // A DHCPDISCOVER heard on the link, even one with our 'xid' and
    // 'chaddr', is a client message (RFC 2131 section 3, Table 1): it
    // changes nothing.
    let hw = [0x00, 0x0b, 0x82, 0x01, 0xfc, 0x42];
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(hw), draw);
        let discover = run.discover();
        let mut bytes = discover_bytes();
        bytes[4..8].copy_from_slice(&discover.xid.to_be_bytes());
        let wake = run.c.wake();
        run.receive(bytes);
        assert_eq!(run.c.phase(), Phase::Selecting);
        assert_eq!(run.c.wake(), wake);
        assert!(run.drain().is_empty());
    }
}
