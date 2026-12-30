//! Client scenarios from RFC 2131, RFC 2132, RFC 3396, RFC 4361 and
//! RFC 6842, with server behaviors seen from dnsmasq and ISC dhcpd
//! (a second server answering a rebinding client, long options split over
//! several instances, node-specific client identifiers). Scenarios only:
//! no dnsmasq or ISC code or policy is copied. Each test checks what the
//! cited section requires, through the public step API.

use std::net::Ipv4Addr;
use std::time::Duration;

use crate::support;

use fictionet_engine_dhcp::{
    ClientId, Command, Configuration, Lease, LeaseTime, Notice, Output, Phase, ProbeResult,
    SendType,
};
use support::*;

const HW: [u8; 6] = [2, 0, 0, 0, 0, 7];
const ADDRESS: Ipv4Addr = ip(10, 0, 0, 50);
const NEXT_ADDRESS: Ipv4Addr = ip(10, 0, 0, 51);
const SERVER: Ipv4Addr = ip(10, 0, 0, 1);
const OTHER_SERVER: Ipv4Addr = ip(10, 0, 0, 2);

fn offer(xid: u32, lease: u32) -> Reply {
    Reply::new(OFFER, xid, ADDRESS, HW)
        .server(SERVER)
        .seconds(51, lease)
}

fn ack(xid: u32, lease: u32) -> Reply {
    Reply::new(ACK, xid, ADDRESS, HW)
        .server(SERVER)
        .seconds(51, lease)
        .option(1, &[255, 255, 255, 0])
}

/// The moment the address is withdrawn, running timers with no input.
fn expiry(run: &mut Run, address: Ipv4Addr, horizon: u64) -> Option<u64> {
    run.until(horizon, |o| stopped(o, address))
        .into_iter()
        .find(|(_, o)| stopped(o, address))
        .map(|(moment, _)| moment)
}

/// Discovery where the server answers only the `answered`-th DHCPDISCOVER
/// (1 being the first): its identifier and the moment of the DHCPREQUEST.
fn slow_offer(run: &mut Run, answered: usize, lease: u32) -> (u32, u64) {
    let mut discover = run.discover();
    for _ in 1..answered {
        let events = run.until(run.now() + 70_000, discovered);
        discover = only(&events.last().unwrap().1, SendType::Discover);
    }
    run.receive(offer(discover.xid, lease).bytes());
    let mut outputs = run.drain();
    if outputs.is_empty() {
        // An offer collection window (RFC 2131 section 4.4.1).
        let events = run.until(run.now() + 70_000, |o| !sends(o).is_empty());
        outputs = events.into_iter().last().unwrap().1;
    }
    let request = only(&outputs, SendType::Request);
    select_shape(&request, SERVER, ADDRESS);
    (request.xid, run.now())
}

/// RFC 2131 section 4.4.1: "The client records the lease expiration time
/// as the sum of the time at which the original request was sent and the
/// duration of the lease"; sections 4.4.2 and 4.4.5 say the DHCPREQUEST.
/// A client that took a while to get an offer must not count that time
/// against its lease. Three ways to the same DHCPREQUEST: one 'xid' for
/// every DHCPDISCOVER (answered on the third), a new 'xid' for each, and a
/// two-second offer collection window.
#[test]
fn the_lease_runs_from_the_dhcprequest_not_the_dhcpdiscover() {
    let cases = [(false, 0, 3), (true, 0, 3), (true, 2000, 1)];
    let mut early = Vec::new();
    for draw in ALL_DRAWS {
        for (new, window, answered) in cases {
            let cfg = config(HW)
                .new_identifier_on_retry(new)
                .collect_offers(Duration::from_millis(window));
            let mut run = Run::new(cfg, draw);
            let (xid, sent) = slow_offer(&mut run, answered, 1000);
            run.receive(ack(xid, 1000).bytes());
            run.clear(ADDRESS);
            let ends = expiry(&mut run, ADDRESS, sent + 2_000_000).unwrap();
            if ends < sent + 1_000_000 {
                early.push((draw, new, window, sent + 1_000_000 - ends));
            }
        }
    }
    assert!(early.is_empty(), "leases ending early, in ms: {early:?}");
}

/// The same requirement where it decides whether the client binds at all:
/// a 20-second lease (RFC 2132 section 9.2 allows any) granted after
/// about 28 seconds of unanswered DHCPDISCOVERs.
#[test]
fn a_short_lease_after_a_slow_offer_still_binds() {
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        let (xid, sent) = slow_offer(&mut run, 3, 20);
        run.receive(ack(xid, 20).bytes());
        assert_eq!(
            run.c.phase(),
            Phase::Requesting,
            "{draw:?}: the ACK was dropped"
        );
        run.clear(ADDRESS);
        assert_eq!(
            expiry(&mut run, ADDRESS, sent + 40_000),
            Some(sent + 20_000)
        );
    }
}

/// RFC 2131 section 4.4.1: the client "collects DHCPOFFER messages over a
/// period of time" and selects one of them. Offers it does not accept, more
/// than it has rows for, do not keep an acceptable one out.
#[test]
fn an_acceptable_offer_is_taken_after_many_unacceptable_ones() {
    for draw in ALL_DRAWS {
        let cfg = config(HW)
            .lease_least(LeaseTime::Ends(Duration::from_secs(1000)))
            .collect_offers(Duration::from_secs(1));
        let mut run = Run::new(cfg, draw);
        let xid = run.discover().xid;
        for _ in 0..5 {
            run.receive(offer(xid, 600).bytes());
        }
        assert_eq!(run.c.phase(), Phase::Selecting);
        run.receive(offer(xid, 3600).bytes());
        let outputs = run.at(run.now() + 1000);
        select_shape(&only(&outputs, SendType::Request), SERVER, ADDRESS);
    }
}

/// To BOUND with a lease from SERVER: the DHCPREQUEST's moment.
fn bound(run: &mut Run, lease: u32) -> u64 {
    let (xid, sent) = slow_offer(run, 1, lease);
    run.receive(ack(xid, lease).bytes());
    run.clear(ADDRESS);
    sent
}

/// RFC 2131 section 4.1: "The client MUST adopt a retransmission strategy
/// that incorporates a randomized exponential backoff algorithm to
/// determine the delay between retransmissions": about 4, 8, 16, 32 and then
/// 64 seconds, each within a second. A lease that never ends has no T2 and
/// no expiry to time a renewal by (section 4.4.5).
#[test]
fn an_unanswered_renewal_of_an_infinite_lease_is_sent_again() {
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        bound(&mut run, u32::MAX);
        run.drain();
        run.command(Command::RenewEarly);
        renew_shape(&only(&run.drain(), SendType::Request), ADDRESS, SERVER);
        let mut xid = 0;
        for delay in [4000, 8000, 16_000, 32_000, 64_000, 64_000] {
            let sent = run.now();
            let events = run.until(sent + 70_000, |o| !sends(o).is_empty());
            let (moment, outputs) = events.last().expect("the renewal is sent again");
            let renew = only(outputs, SendType::Request);
            renew_shape(&renew, ADDRESS, SERVER);
            let waited = moment - sent;
            assert!((delay - 1000..=delay + 1000).contains(&waited), "{waited}");
            xid = renew.xid;
        }
        run.receive(ack(xid, u32::MAX).bytes());
        assert_eq!(run.c.phase(), Phase::Bound);
    }
}

#[test]
fn a_second_server_answering_a_rebinding_client_takes_over_the_lease() {
    // RFC 2131 section 4.4.5: in REBINDING the client broadcasts and takes
    // a DHCPACK from any server; the new lease's server is the one to
    // renew with (an ISC failover peer or a second dnsmasq). The next
    // renewal is unicast to it.
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        let sent = bound(&mut run, 1000);
        let events = run.until(sent + 1_000_000, |o| {
            sends(o).iter().any(|s| s.link_broadcast)
        });
        assert_eq!(run.c.phase(), Phase::Rebinding);
        let rebind = only(&events.last().unwrap().1, SendType::Request);
        rebind_shape(&rebind, ADDRESS);
        let moment = run.now();
        run.receive(
            Reply::new(ACK, rebind.xid, ADDRESS, HW)
                .server(OTHER_SERVER)
                .seconds(51, 1000)
                .bytes(),
        );
        assert_eq!(run.c.phase(), Phase::Bound);
        assert!(initialized(&run.drain()).is_some());
        let events = run.until(moment + 1_000_000, |o| !sends(o).is_empty());
        let renewal = only(&events.last().unwrap().1, SendType::Request);
        renew_shape(&renewal, ADDRESS, OTHER_SERVER);
    }
}

#[test]
fn a_renewing_ack_with_another_server_identifier_is_taken() {
    // RFC 2131 section 4.4.5: RENEWING unicasts to the server that granted
    // the lease. A DHCPACK for the leased address answers it whatever
    // server identifier it carries: "A server with multiple network address
    // (e.g., a multi-homed host) MAY use any of its network addresses in
    // outgoing DHCP messages" (section 4.1; `DhcpEngineSpec.ackFor`).
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        let sent = bound(&mut run, 1000);
        let events = run.until(sent + 1_000_000, |o| !sends(o).is_empty());
        let renewal = only(&events.last().unwrap().1, SendType::Request);
        renew_shape(&renewal, ADDRESS, SERVER);
        run.receive(
            Reply::new(ACK, renewal.xid, ADDRESS, HW)
                .server(OTHER_SERVER)
                .seconds(51, 1000)
                .bytes(),
        );
        assert_eq!(run.c.phase(), Phase::Bound);
        assert!(initialized(&run.drain()).is_some());
    }
}

/// RFC 4361 section 6.1: a client identifier of type 255, a four-octet
/// IAID and a DUID (here a DUID-LL, RFC 3315 section 9.4).
fn node_identifier(iaid: u32) -> Vec<u8> {
    let mut id = vec![255];
    id.extend_from_slice(&iaid.to_be_bytes());
    id.extend_from_slice(&[0, 3, 0, 1]);
    id.extend_from_slice(&HW);
    id
}

#[test]
fn node_specific_identifiers_are_compared_whole() {
    // RFC 6842 section 3: servers echo the client identifier in OFFER,
    // ACK and NAK; a client receiving one that differs from its own MUST
    // silently discard the message. The IAID is part of the identifier,
    // so a reply for another interface of the same node (same DUID, same
    // 'chaddr') is not this client's.
    let ours = node_identifier(1);
    let other = node_identifier(2);
    for draw in ALL_DRAWS {
        let id = ClientId::Octets(ours.clone().leak());
        let mut run = Run::new(config(HW).client_id(id), draw);
        let discover = run.discover();
        run.receive(offer(discover.xid, 1000).option(61, &other).bytes());
        assert_eq!(run.c.phase(), Phase::Selecting);
        assert!(run.drain().is_empty());
        run.receive(offer(discover.xid, 1000).option(61, &ours).bytes());
        let request = only(&run.drain(), SendType::Request);
        run.receive(ack(request.xid, 1000).option(61, &other).bytes());
        assert!(run.drain().is_empty());
        run.receive(
            Reply::new(NAK, request.xid, Ipv4Addr::UNSPECIFIED, HW)
                .server(SERVER)
                .option(61, &other)
                .bytes(),
        );
        assert_eq!(run.c.phase(), Phase::Requesting);
        assert!(run.drain().is_empty());
        run.receive(ack(request.xid, 1000).option(61, &ours).bytes());
        run.clear(ADDRESS);
    }
}

#[test]
fn a_nak_for_another_client_is_discarded() {
    // RFC 2131 section 4.4.1: replies are matched on 'xid' and 'chaddr';
    // a DHCPNAK for another hardware address does not restart this client.
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        let (xid, _) = slow_offer(&mut run, 1, 1000);
        let mut other = HW;
        other[5] ^= 0xff;
        run.receive(
            Reply::new(NAK, xid, Ipv4Addr::UNSPECIFIED, other)
                .server(SERVER)
                .bytes(),
        );
        assert_eq!(run.c.phase(), Phase::Requesting);
        assert!(run.drain().is_empty());
    }
}

#[test]
fn options_split_over_several_instances_are_joined() {
    // RFC 3396 sections 5 and 7: a long option split into instances, as
    // servers with many DNS servers or long domain lists send it, is their
    // concatenation; this holds for any option, even a four-octet one.
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        let (xid, sent) = slow_offer(&mut run, 1, 1000);
        let lease = 1000u32.to_be_bytes();
        let servers = [ip(10, 0, 0, 53), ip(10, 0, 1, 53)];
        run.receive(
            Reply::new(ACK, xid, ADDRESS, HW)
                .server(SERVER)
                .option(51, &lease[..2])
                .option(6, &servers[0].octets())
                .option(51, &lease[2..])
                .option(6, &servers[1].octets())
                .bytes(),
        );
        let cfg: Configuration<Buf> = run.clear(ADDRESS);
        assert_eq!(
            option_value(&cfg, 6).map(|v| addresses(&v)),
            Some(servers.to_vec())
        );
        assert_eq!(
            expiry(&mut run, ADDRESS, sent + 2_000_000),
            Some(sent + 1_000_000)
        );
    }
}

#[test]
fn incoherent_t1_and_t2_are_never_used() {
    // RFC 2131 section 4.4.5 orders T1 < T2 < the lease and does not say
    // what to do with a server that breaks the order. smoltcp falls back
    // to the default fractions; dropping the DHCPACK is also allowed.
    // Either way the client may not act on the broken order.
    let broken = [(900, 800), (500, 1000), (1000, 1200), (0, 0)];
    for draw in ALL_DRAWS {
        for (t1, t2) in broken {
            let mut run = Run::new(config(HW), draw);
            let (xid, sent) = slow_offer(&mut run, 1, 1000);
            run.receive(ack(xid, 1000).seconds(58, t1).seconds(59, t2).bytes());
            if run.c.phase() != Phase::Requesting {
                run.clear(ADDRESS);
                let mut renew = None;
                let mut rebind = None;
                let mut ends = None;
                for (moment, outputs) in run.until(sent + 2_000_000, |o| stopped(o, ADDRESS)) {
                    for s in sends(&outputs) {
                        let slot = if s.link_broadcast {
                            &mut rebind
                        } else {
                            &mut renew
                        };
                        slot.get_or_insert(moment);
                    }
                    if stopped(&outputs, ADDRESS) {
                        ends = Some(moment);
                    }
                }
                let (renew, rebind, ends) = (renew.unwrap(), rebind.unwrap(), ends.unwrap());
                assert!(sent < renew && renew < rebind && rebind < ends, "{t1} {t2}");
            }
        }
    }
}

#[test]
fn an_address_no_host_may_use_is_never_configured() {
    // RFC 1122 section 3.2.1.3: {0, <Host-number>}, the limited broadcast
    // address, a directed broadcast address, a host part of zero, and
    // loopback addresses MUST NOT be used as a source, and class D and E
    // are not host addresses; a renewal is sent from the bound address
    // (RFC 2131 section 4.4.5). smoltcp drops such an offer. The subnet
    // mask, when given, comes with the OFFER and the ACK.
    let slash24 = Some([255, 255, 255, 0]);
    let slash20 = Some([255, 255, 240, 0]);
    let bad = [
        (ip(255, 255, 255, 255), None),
        (ip(224, 0, 0, 1), None),
        (ip(240, 0, 0, 1), None),
        (ip(127, 0, 0, 1), None),
        (ip(0, 0, 0, 50), None),
        (ip(0, 10, 0, 50), slash24),
        (ip(10, 0, 0, 255), slash24),
        (ip(10, 0, 15, 255), slash20),
        (ip(10, 0, 0, 0), slash24),
        (ip(10, 0, 16, 0), slash20),
    ];
    let mut configured = Vec::new();
    for draw in ALL_DRAWS {
        for (address, mask) in bad {
            let with_mask = |reply: Reply| match mask {
                Some(m) => reply.option(1, &m),
                None => reply,
            };
            let mut run = Run::new(config(HW), draw);
            let discover = run.discover();
            run.receive(
                with_mask(
                    Reply::new(OFFER, discover.xid, address, HW)
                        .server(SERVER)
                        .seconds(51, 1000),
                )
                .bytes(),
            );
            let request = match sends(&run.drain()).first() {
                Some(s) => *s,
                None => continue,
            };
            run.receive(
                with_mask(
                    Reply::new(ACK, request.xid, address, HW)
                        .server(SERVER)
                        .seconds(51, 1000),
                )
                .bytes(),
            );
            let outputs = run.drain();
            for o in &outputs {
                if let Output::CheckAddress(a) = o {
                    run.probe(*a, fictionet_engine_dhcp::ProbeResult::Clear);
                }
            }
            let outputs = run.drain();
            if initialized(&outputs).is_some() || run.c.address().is_some() {
                configured.push((draw, address));
            }
        }
    }
    assert!(configured.is_empty(), "configured: {configured:x?}");
}

#[test]
fn a_subnet_of_one_or_two_addresses_has_the_limited_broadcast_address() {
    // RFC 3021 section 2.2: "The limited broadcast MUST be used for all
    // broadcast traffic on a point-to-point link with a 31-bit subnet mask
    // assigned to it." A subnet of one address has no other broadcast
    // address either.
    for (last, broadcast) in [
        (252, ip(10, 0, 0, 51)),
        (254, ip(255, 255, 255, 255)),
        (255, ip(255, 255, 255, 255)),
    ] {
        let mask = [255, 255, 255, last];
        let mut run = Run::new(config(HW), Draw::Middle);
        let discover = run.discover();
        run.receive(
            Reply::new(OFFER, discover.xid, ADDRESS, HW)
                .server(SERVER)
                .seconds(51, 1000)
                .option(1, &mask)
                .bytes(),
        );
        let request = only(&run.drain(), SendType::Request);
        run.receive(
            Reply::new(ACK, request.xid, ADDRESS, HW)
                .server(SERVER)
                .seconds(51, 1000)
                .option(1, &mask)
                .bytes(),
        );
        assert_eq!(run.clear(ADDRESS).broadcast, Some(broadcast), "{last}");
    }
}

/// A remembered lease on a fresh client's clock (RFC 2131 section 3.2).
fn remembered(expires: u64) -> Lease<Buf> {
    // The configuration of a lease from the server, kept by the host.
    let mut earlier = Run::new(config(HW), Draw::Middle);
    let (xid, _) = slow_offer(&mut earlier, 1, 1000);
    earlier.receive(ack(xid, 1000).bytes());
    Lease {
        configuration: earlier.clear(ADDRESS),
        server: SERVER,
        origin: 0,
        t1: Some(expires / 2),
        t2: Some(expires * 7 / 8),
        expires: Some(expires),
    }
}

#[test]
fn an_unanswered_reboot_keeps_the_unexpired_lease() {
    // RFC 2131 section 3.2 step 5 and section 4.4.2: with no DHCPACK or
    // DHCPNAK after the retransmissions, the client MAY use the remembered
    // address for the rest of its unexpired lease (ISC dhclient does).
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        run.command(Command::Boot(Some(remembered(1_000_000))));
        assert_eq!(run.c.phase(), Phase::Rebooting);
        let first = only(&run.drain(), SendType::Request);
        // INIT-REBOOT: broadcast, no server identifier, the old address
        // requested, 'ciaddr' 0 (Table 5).
        selecting_shape(&first);
        assert_eq!(first.server_id, None);
        assert_eq!(first.requested_ip, Some(ADDRESS));
        let events = run.until(200_000, |o| initialized(o).is_some());
        let (moment, outputs) = events.last().unwrap();
        let requests = events.iter().map(|(_, o)| sends(o).len()).sum::<usize>();
        assert_eq!(requests, 3);
        assert_eq!(initialized(outputs).map(|c| c.address), Some(ADDRESS));
        assert!(*moment < 1_000_000);
        assert_eq!(run.c.phase(), Phase::Bound);
        assert_eq!(run.c.address(), Some(ADDRESS));
        // And it gives the address up when that lease ends.
        assert_eq!(expiry(&mut run, ADDRESS, 2_000_000), Some(1_000_000));
    }
}

#[test]
fn an_unanswered_reboot_does_not_revive_an_expired_lease() {
    // RFC 2131 section 3.2: only for the remainder of an unexpired lease.
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        run.command(Command::Boot(Some(remembered(5_000))));
        run.drain();
        let events = run.until(200_000, discovered);
        for (_, outputs) in &events {
            assert!(initialized(outputs).is_none());
        }
        assert!(events.iter().any(|(_, o)| {
            o.iter()
                .any(|o| matches!(o, Output::Notice(Notice::FailedAndRestarting)))
        }));
        assert_eq!(run.c.address(), None);
        assert_eq!(run.c.phase(), Phase::Selecting);
    }
}

/// A DHCPACK whose options continue in 'file' and 'sname' (RFC 2131
/// section 4.1, RFC 2132 section 9.3, overload 3), as servers send when the
/// options field is full: options first, then 'file', then 'sname'
/// (RFC 3396 section 6 for an option split across them).
fn overloaded_ack(xid: u32, lease: u32, dns: [Ipv4Addr; 2]) -> Vec<u8> {
    let mut b = vec![0; 236];
    b[0..3].copy_from_slice(&[2, 1, 6]);
    b[4..8].copy_from_slice(&xid.to_be_bytes());
    b[16..20].copy_from_slice(&ADDRESS.octets());
    b[28..34].copy_from_slice(&HW);
    // 'file' (octets 108..236): the lease time and the first DNS server.
    let mut file = vec![51, 4];
    file.extend_from_slice(&lease.to_be_bytes());
    file.extend_from_slice(&[6, 4]);
    file.extend_from_slice(&dns[0].octets());
    file.push(255);
    b[108..108 + file.len()].copy_from_slice(&file);
    // 'sname' (octets 44..108): the second DNS server.
    let mut sname = vec![6, 4];
    sname.extend_from_slice(&dns[1].octets());
    sname.push(255);
    b[44..44 + sname.len()].copy_from_slice(&sname);
    b.extend_from_slice(&[99, 130, 83, 99, 53, 1, ACK, 52, 1, 3, 54, 4]);
    b.extend_from_slice(&SERVER.octets());
    b.push(255);
    b.resize(300, 0);
    b
}

#[test]
fn options_overloaded_into_file_and_sname_are_read() {
    // RFC 2132 section 9.3: with overload 3 the client reads 'file' and
    // 'sname' as options; the lease time in 'file' gives the lease, and
    // the DNS servers split between 'file' and 'sname' are one list in
    // that order (RFC 3396 section 6).
    let dns = [ip(10, 0, 0, 53), ip(10, 0, 1, 53)];
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        let (xid, sent) = slow_offer(&mut run, 1, 1000);
        run.receive(overloaded_ack(xid, 1000, dns));
        let cfg = run.clear(ADDRESS);
        assert_eq!(
            option_value(&cfg, 6).map(|v| addresses(&v)),
            Some(dns.to_vec())
        );
        assert_eq!(
            expiry(&mut run, ADDRESS, sent + 2_000_000),
            Some(sent + 1_000_000)
        );
    }
}

/// The address changes the client told its host of.
fn changes(outputs: &[Output<Buf>]) -> Vec<(Ipv4Addr, Ipv4Addr)> {
    outputs
        .iter()
        .filter_map(|o| match o {
            Output::Notice(Notice::AddressChanged(old, new)) => Some((*old, *new)),
            _ => None,
        })
        .collect()
}

/// From the next DHCPDISCOVER to a DHCPREQUEST for `address`: its identifier.
fn requested(run: &mut Run, address: Ipv4Addr) -> u32 {
    let events = run.until(run.now() + 20_000, discovered);
    let xid = only(&events.last().unwrap().1, SendType::Discover).xid;
    let offer = Reply::new(OFFER, xid, address, HW)
        .server(SERVER)
        .seconds(51, 600);
    run.receive(offer.bytes());
    only(&run.drain(), SendType::Request).xid
}

/// To BOUND with `address`: what the client put out on the way.
fn bound_to(run: &mut Run, address: Ipv4Addr) -> Vec<Output<Buf>> {
    let xid = requested(run, address);
    let ack = Reply::new(ACK, xid, address, HW)
        .server(SERVER)
        .seconds(51, 600);
    run.receive(ack.bytes());
    run.drain();
    run.probe(address, ProbeResult::Clear);
    assert_eq!(run.c.address(), Some(address));
    run.drain()
}

/// The lease of ADDRESS runs out.
fn expired(run: &mut Run) {
    let horizon = run.now() + 700_000;
    expiry(run, ADDRESS, horizon).unwrap();
}

/// RFC 2131 section 4.4.5, of a lease that expired: "If the client is given
/// a new network address, it MUST NOT continue using the previous network
/// address and SHOULD notify the local users of the problem." A DHCPNAK on
/// the way to the new address does not make the client forget the old one.
#[test]
fn a_new_address_is_told_after_an_expiry_and_a_nak() {
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        run.command(Command::Boot(None));
        bound_to(&mut run, ADDRESS);
        expired(&mut run);
        let xid = requested(&mut run, ADDRESS);
        run.receive(
            Reply::new(NAK, xid, Ipv4Addr::UNSPECIFIED, HW)
                .server(SERVER)
                .bytes(),
        );
        run.drain();
        let outputs = bound_to(&mut run, NEXT_ADDRESS);
        assert_eq!(changes(&outputs), [(ADDRESS, NEXT_ADDRESS)]);
    }
}

/// The same address again after a release is no change, though the client
/// had another one before (RFC 2131 section 4.4.5).
#[test]
fn an_address_change_is_told_once() {
    for draw in ALL_DRAWS {
        let mut run = Run::new(config(HW), draw);
        run.command(Command::Boot(None));
        bound_to(&mut run, ADDRESS);
        expired(&mut run);
        let outputs = bound_to(&mut run, NEXT_ADDRESS);
        assert_eq!(changes(&outputs), [(ADDRESS, NEXT_ADDRESS)]);
        run.command(Command::Release);
        run.drain();
        run.command(Command::Boot(None));
        assert_eq!(changes(&bound_to(&mut run, NEXT_ADDRESS)), []);
    }
}
