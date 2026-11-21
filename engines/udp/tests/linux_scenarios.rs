//! Scenarios from the Linux v6.12 network selftests, written as our own
//! tests of the engine: `udpgso.c` (its cases without segmentation offload:
//! the size limits), `ip_local_port_range.c` (ephemeral ranges),
//! `bind_wildcard.c` and `reuseport_dualstack.c` (which endpoints may share
//! a port, and where datagrams go), `cmsg_sender.c` (per-datagram IP
//! settings) and the `IP_RECVERR` path (ICMP errors to the sender).
//! Socket options with no UDP RFC behind them (segmentation offload,
//! `SO_REUSEADDR`, `SO_REUSEPORT`, `IPV6_V6ONLY`) have no counterpart.

mod support;

use fictionet_engine_udp::{
    Address, BindRefusal, Command, Config, DropReason, FromUdp, HostUp, Query, Reply, SendRefusal,
};
use support::*;

const HERE4: Address = v4(10, 0, 0, 1);
const THERE4: Address = v4(10, 0, 0, 2);
const HERE6: Address = v6([0xfd00, 0, 0, 0, 0, 0, 0, 1]);
const THERE6: Address = v6([0xfd00, 0, 0, 0, 0, 0, 0, 2]);

fn sends(udp: &mut Engine, b: Binding, to: Address, len: usize, options: usize) -> bool {
    let mut s = request(b, to, 9000, &vec![7; len]);
    s.options = Buf::of(&vec![1; options]);
    match send(udp, s) {
        Ok(_) => {
            let o = outgoing(udp);
            let datagram = o.payload.as_ref();
            assert_eq!(datagram.len(), len + 8);
            let length = u16::from_be_bytes([datagram[4], datagram[5]]);
            assert_eq!(usize::from(length), len + 8);
            true
        }
        Err(SendRefusal::DoesNotFit) => {
            assert!(next_out(udp).is_none());
            false
        }
        Err(e) => panic!("unexpected {e:?}"),
    }
}

/// `udpgso.c` without offload, on a 1500-octet MTU with the path's MTU
/// enforced: one byte and one MSS go, one MSS plus a byte does not. `MMS_S`
/// is the MTU less the IP header (RFC 1122 3.3.3), the UDP header in it.
#[test]
fn udpgso_one_mss_fits_and_one_more_octet_does_not() {
    for (here, there, ip_header) in [(HERE4, THERE4, 20), (HERE6, THERE6, 40)] {
        let mut host = Host::new(&[here]);
        host.mms_s = 1500 - ip_header;
        let mss = 1500 - ip_header - 8;
        let mut udp = engine(host);
        let b = bind(&mut udp, None, 9001).expect("a free port");
        assert!(sends(&mut udp, b, there, 1, 0));
        assert!(sends(&mut udp, b, there, mss, 0));
        assert!(!sends(&mut udp, b, there, mss + 1, 0));
        // An 8-octet IPv6 extension header or IPv4 option comes out of the
        // same room (`v6_ext_hdr`).
        assert!(sends(&mut udp, b, there, mss - 8, 8));
        assert!(!sends(&mut udp, b, there, mss - 7, 8));
    }
}

/// `udpgso.c` "send MAX bytes" and "MAX + 1: fail": the largest UDP data is
/// what the IP length field leaves, 65535 - 20 - 8 over IPv4 (RFC 791 3.1)
/// and 65535 - 8 over IPv6, whose Payload Length leaves out its 40-octet
/// header (RFC 8200 3), even when IP would fragment.
#[test]
fn udpgso_the_length_fields_cap_a_datagram() {
    for (here, there, max) in [(HERE4, THERE4, 65507), (HERE6, THERE6, 65527)] {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, None, 9001).expect("a free port");
        assert!(sends(&mut udp, b, there, max, 0));
        assert!(!sends(&mut udp, b, there, max + 1, 0));
        assert!(sends(&mut udp, b, there, max - 4, 4));
        assert!(!sends(&mut udp, b, there, max - 3, 4));
    }
}

/// `GET_MAXSIZES` gives IP's answer, as `rfc/udp` has it: "UDP's answer:
/// `GET_SRCADDR`'s result, `GET_MAXSIZES`'s `MMS_R` and `MMS_S`" (`Udp.Reply`,
/// `Udp.QueryAllowed`), RFC 1122 4.1.4 giving the application "the full
/// services of the IP/transport interface". `MMS_S` is a transport-layer
/// message size, the UDP header in it (RFC 1122 3.3.3), so the largest
/// data a send can carry is `MMS_S` less the header, under the length
/// fields' cap, and one more octet is refused.
#[test]
fn max_sizes_give_ips_answer_and_a_send_fits_it() {
    for (here, there, cap) in [(HERE4, THERE4, 65507usize), (HERE6, THERE6, 65527)] {
        for (mms_r, mms_s) in [(576usize, 1480usize), (65535, 65535), (100_000, 4), (8, 9)] {
            let mut host = Host::new(&[here]);
            host.mms_r = mms_r;
            host.mms_s = mms_s;
            let mut udp = engine(host);
            let answer = command(
                &mut udp,
                Command::<Mem>::Query(Query::MaxSizes {
                    local_address: here,
                    remote: there,
                    tos: 0,
                }),
            );
            let FromUdp::Reply(Reply::MaxSizes { receive, send }) = answer else {
                panic!("answered");
            };
            assert_eq!((receive, send), (mms_r, mms_s));
            let largest = mms_s.saturating_sub(8).min(cap);
            let b = bind(&mut udp, None, 9001).expect("a free port");
            if mms_s >= 8 {
                assert!(sends(&mut udp, b, there, largest, 0));
            }
            assert!(!sends(&mut udp, b, there, largest + 1, 0));
        }
    }
}

const fn ranged(low: u16, high: u16) -> Config {
    Config {
        ephemeral_low: low,
        ephemeral_high: high,
        ..config()
    }
}

/// `ip_local_port_range.c` `exhaust_8_port_range`: eight binds take the
/// eight ports, the ninth finds none, and a freed port is given again.
#[test]
fn an_eight_port_range_is_used_up_and_freed() {
    let mut udp = engine_with(Host::new(&[HERE4]), ranged(40000, 40007));
    let mut taken: Vec<Binding> = Vec::new();
    for _ in 0..8 {
        let b = bind(&mut udp, None, 0).expect("a free port in range");
        assert!((40000..=40007).contains(&b.port));
        assert!(taken.iter().all(|t| t.port != b.port));
        taken.push(b);
    }
    assert_eq!(
        bind(&mut udp, None, 0).err(),
        Some(BindRefusal::NoEphemeralPort)
    );
    assert_eq!(
        bind(&mut udp, Some(HERE4), 0).err(),
        Some(BindRefusal::NoEphemeralPort)
    );
    let freed = taken[5];
    unbind(&mut udp, freed);
    assert_eq!(bind(&mut udp, None, 0).map(|b| b.port), Ok(freed.port));
}

/// `single_port_range` and `port_range_out_of_netns_range`: the port is in
/// the range given, whatever else is bound.
#[test]
fn a_single_port_range_gives_that_port() {
    for port in [1024u16, 40000, 65535] {
        let mut udp = engine_with(Host::new(&[HERE4]), ranged(port, port));
        assert_eq!(bind(&mut udp, None, 0).map(|b| b.port), Ok(port));
        assert_eq!(
            bind(&mut udp, None, 0).err(),
            Some(BindRefusal::NoEphemeralPort)
        );
    }
}

/// A port bound by name inside the range is never handed out again.
#[test]
fn an_ephemeral_port_never_takes_a_named_one() {
    let mut udp = engine_with(Host::new(&[HERE4, HERE6]), ranged(40000, 40003));
    let named = bind(&mut udp, None, 40001).expect("a free port");
    let mut ports = Vec::new();
    while let Ok(b) = bind(&mut udp, None, 0) {
        ports.push(b.port);
    }
    ports.sort_unstable();
    assert_eq!(ports, [40000, 40002, 40003]);
    assert!(!ports.contains(&named.port));
}

/// `invalid_option_value`: a range whose low end is above its high end is
/// refused. The engine also refuses a low end below 1024 (RFC 6056 3.2:
/// the range is 1024-65535), where Linux takes any.
#[test]
fn an_inverted_or_privileged_range_is_refused() {
    for (low, high) in [(40001, 40000), (1023, 2000), (0, 65535), (65535, 1024)] {
        let made: Option<Engine> = try_engine(Host::new(&[HERE4]), ranged(low, high));
        assert!(made.is_none(), "{low}..={high}");
    }
}

/// `bind_wildcard.c` `v4_any_v4_local` and `v4_local_v4_any`, without
/// `SO_REUSEADDR`: a wildcard and a named address on one port conflict,
/// whichever comes first. Two different named addresses do not.
#[test]
fn a_wildcard_and_a_named_address_share_no_port() {
    let mut udp = engine(Host::new(&[HERE4, v4(127, 0, 0, 1), HERE6]));
    assert!(bind(&mut udp, None, 7000).is_ok());
    assert_eq!(
        bind(&mut udp, Some(HERE4), 7000).err(),
        Some(BindRefusal::InUse)
    );
    assert!(bind(&mut udp, Some(v4(127, 0, 0, 1)), 7001).is_ok());
    assert_eq!(bind(&mut udp, None, 7001).err(), Some(BindRefusal::InUse));
    assert!(bind(&mut udp, Some(HERE4), 7001).is_ok());
    assert!(bind(&mut udp, Some(HERE6), 7001).is_ok());
}

/// `reuseport_dualstack.c`'s core: an IPv4 and an IPv6 endpoint on one
/// port each get their own family's datagrams.
#[test]
fn ipv4_and_ipv6_endpoints_on_one_port_each_get_their_own() {
    let mut udp = engine(Host::new(&[HERE4, HERE6]));
    let four = bind(&mut udp, Some(HERE4), 8000).expect("a free port");
    let six = bind(&mut udp, Some(HERE6), 8000).expect("a free port");
    for i in 0..4u8 {
        let (from, to) = if i % 2 == 0 {
            (THERE4, HERE4)
        } else {
            (THERE6, HERE6)
        };
        arrive(
            &mut udp,
            &datagram(from, to, build(&from, &to, (5000, 8000), &[i])),
        );
    }
    let mut each = [0, 0];
    for b in [&four, &six] {
        while let Some(r) = received(&mut udp, b) {
            let to = r.port.address.expect("named");
            assert_eq!(r.source.is_v4(), to.is_v4(), "each family to its own port");
            assert!(to.same(&b.address.expect("named")));
            each[usize::from(!to.is_v4())] += 1;
        }
    }
    assert_eq!(each, [2, 2]);
}

/// `cmsg_sender.c`: TTL / hop limit, TOS / traffic class and IP options per
/// datagram, which RFC 1122 4.1.4 has UDP pass "transparently to the IP
/// layer". `rfc/udp`'s send request carries no Don't Fragment, so none is
/// asked of IP. The engine passes no Identification: RFC 1122 3.4 makes
/// passing one optional, and IP chooses it.
#[test]
fn per_datagram_ip_settings_go_to_ip_unchanged() {
    for (here, there) in [(HERE4, THERE4), (HERE6, THERE6)] {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, None, 9001).expect("a free port");
        for (ttl, tos, options) in [
            (Some(1u8), Some(0xb8u8), vec![0x94, 4, 0, 0]),
            (Some(255), Some(0), vec![]),
            (None, None, vec![1, 1, 1, 0]),
        ] {
            let mut s = request(b, there, 9000, b"cmsg");
            s.ttl = ttl;
            s.tos = tos;
            s.options = Buf::of(&options);
            assert!(send(&mut udp, s).is_ok());
            let o = outgoing(&mut udp);
            assert_eq!(
                (o.hop_limit, o.tos, o.dont_fragment, o.options.bytes()),
                (ttl, tos.unwrap_or(0), false, &options[..])
            );
        }
    }
}

/// The receive side of the same: RFC 1122 4.1.4 "UDP MUST pass any IP
/// option that it receives from the IP layer transparently to the
/// application layer", and 4.1.4 / 3.2.1.6 pass the received TOS up (Linux
/// `IP_RECVTOS`, `IP_RECVOPTS`).
#[test]
fn received_options_and_tos_reach_the_application() {
    let mut udp = engine(Host::new(&[HERE4]));
    let b = bind(&mut udp, None, 9001).expect("a free port");
    let mut d = datagram(THERE4, HERE4, build(&THERE4, &HERE4, (9000, 9001), b"x"));
    d.options = vec![0x94, 4, 0, 0];
    d.tos = 0x2e;
    arrive(&mut udp, &d);
    let r = received(&mut udp, &b).expect("delivered");
    assert_eq!((&r.options[..], r.tos), (&[0x94, 4, 0, 0][..], Some(0x2e)));
}

fn icmp(
    kind: u8,
    code: u8,
    here: Address,
    there: Address,
    quoted: &[u8],
) -> fictionet_engine_udp::IcmpError<Mem> {
    icmp_error(kind, code, here, there, quoted)
}

/// The ICMP error that goes up next, for `b`: the quoted ports and the
/// message's type and code.
fn icmp_up(udp: &mut Engine, b: &Binding) -> Option<((u16, u16), (u8, u8))> {
    match up(udp) {
        Some(HostUp::<Mem>::Icmp { handle, e, .. }) => {
            assert_eq!(handle, b.handle);
            let q = e.quoted.as_ref();
            Some((
                (
                    u16::from_be_bytes([q[0], q[1]]),
                    u16::from_be_bytes([q[2], q[3]]),
                ),
                (e.message.kind, e.message.code),
            ))
        }
        None => None,
        _ => panic!("only an ICMP error could go up"),
    }
}

/// Linux's `IP_RECVERR` path (`__udp4_lib_err`): an ICMP error quoting a
/// datagram this host sent goes to the endpoint that sent it, with the
/// ports read from the quote (RFC 1122 4.1.3.3: "UDP MUST pass to the
/// application layer all ICMP error messages that it receives from the IP
/// layer").
#[test]
fn an_icmp_error_reaches_the_sender() {
    for (here, there, unreachable) in [(HERE4, THERE4, 3u8), (HERE6, THERE6, 1u8)] {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, None, 0).expect("an ephemeral port");
        assert!(send(&mut udp, request(b, there, 9, b"probe")).is_ok());
        let sent = wire(&outgoing(&mut udp));
        // Port Unreachable: ICMPv4 type 3 code 3, ICMPv6 type 1 code 4. IP
        // quotes at least the first 8 octets.
        let code = if here.is_v4() { 3 } else { 4 };
        arrive_icmp(&mut udp, icmp(unreachable, code, here, there, &sent[..8]));
        assert_eq!(
            icmp_up(&mut udp, &b),
            Some(((b.port, 9), (unreachable, code))),
            "the error reaches the sender"
        );
        // ICMPv6 type 4 is Parameter Problem (RFC 4443 3.4), an error to
        // pass up, not Source Quench.
        if !here.is_v4() {
            arrive_icmp(&mut udp, icmp(4, 1, here, there, &sent[..8]));
            assert!(icmp_up(&mut udp, &b).is_some());
        }
    }
}

#[test]
fn an_icmp_error_no_endpoint_can_take_is_dropped() {
    let mut udp = engine(Host::new(&[HERE4]));
    let b = bind(&mut udp, None, 5353).expect("a free port");
    let quote = build(&HERE4, &THERE4, (5354, 9), b"q");
    arrive_icmp(&mut udp, icmp(3, 3, HERE4, THERE4, &quote[..8]));
    assert_eq!(udp.drops(DropReason::IcmpNoPort), 1);
    arrive_icmp(&mut udp, icmp(3, 3, HERE4, THERE4, &[0x14, 0xe9, 0]));
    assert_eq!(udp.drops(DropReason::IcmpShort), 1);
    // RFC 6633 5: "UDP endpoints MUST silently discard received ICMP Source
    // Quench messages".
    let quote = build(&HERE4, &THERE4, (5353, 9), b"q");
    arrive_icmp(&mut udp, icmp(4, 0, HERE4, THERE4, &quote[..8]));
    assert_eq!(udp.drops(DropReason::SourceQuench), 1);
    assert!(icmp_up(&mut udp, &b).is_none());
    // A quote of only the ports is enough (RFC 792: 64 bits are quoted).
    arrive_icmp(&mut udp, icmp(3, 3, HERE4, THERE4, &quote[..4]));
    assert!(icmp_up(&mut udp, &b).is_some());
}
