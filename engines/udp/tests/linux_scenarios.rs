//! Scenarios from the Linux v6.12 network selftests, written as our own
//! tests of the engine: `udpgso.c` (its cases without segmentation offload:
//! the size limits), `ip_local_port_range.c` (ephemeral ranges),
//! `bind_wildcard.c` and `reuseport_dualstack.c` (which endpoints may share
//! a port, and where datagrams go), `cmsg_sender.c` (per-datagram IP
//! settings) and the `IP_RECVERR` path (ICMP errors to the sender).
//! Socket options with no UDP RFC behind them (segmentation offload,
//! `SO_REUSEADDR`, `SO_REUSEPORT`, `IPV6_V6ONLY`) have no counterpart.

mod support;

use fictionet_core::Source;
use fictionet_engine_udp::{
    Address, Answer, BindError, Binding, Command, Config, Delivery, DropReason, IcmpError,
    IpOutput, SendError, Udp,
};
use support::*;

const HERE4: Address = v4(10, 0, 0, 1);
const THERE4: Address = v4(10, 0, 0, 2);
const HERE6: Address = v6([0xfd00, 0, 0, 0, 0, 0, 0, 1]);
const THERE6: Address = v6([0xfd00, 0, 0, 0, 0, 0, 0, 2]);

fn sends(udp: &mut Engine, b: Binding, to: Address, len: usize, options: usize) -> bool {
    let mut s = request(b, to, 9000, &vec![7; len]);
    s.options = vec![1; options];
    match send(udp, s) {
        Ok(_) => {
            let o = outgoing(udp);
            assert_eq!(o.payload.len(), len);
            let length = u16::from_be_bytes([o.header[4], o.header[5]]);
            assert_eq!(usize::from(length), len + 8);
            true
        }
        Err(SendError::TooLong) => {
            assert!(Source::<IpOutput<Vec<u8>>>::next(udp).is_none());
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

/// `GET_MAXSIZES` answers in UDP data octets: MMS less the UDP header, under
/// the length fields' cap (RFC 1122 3.4, 4.1.4).
#[test]
fn max_sizes_answer_in_data_octets() {
    for (here, there, cap) in [(HERE4, THERE4, 65507usize), (HERE6, THERE6, 65527)] {
        for (mms_r, mms_s) in [(576usize, 1480usize), (65535, 65535), (100_000, 4), (8, 9)] {
            let mut host = Host::new(&[here]);
            host.mms_r = mms_r;
            host.mms_s = mms_s;
            let mut udp = engine(host);
            let answer = command(
                &mut udp,
                Command::MaxSizes {
                    local_address: here,
                    remote: there,
                    tos: 0,
                },
            );
            let Some(Answer::MaxSizes { receive, send, .. }) = answer else {
                panic!("answered");
            };
            assert_eq!(receive, mms_r.saturating_sub(8).min(cap));
            assert_eq!(send, mms_s.saturating_sub(8).min(cap));
            // The send size it reports is one a send can use, and one more
            // octet is refused.
            let b = bind(&mut udp, None, 9001).expect("a free port");
            if send > 0 {
                assert!(sends(&mut udp, b, there, send, 0));
            }
            assert!(!sends(&mut udp, b, there, send + 1, 0));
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
    assert_eq!(bind(&mut udp, None, 0), Err(BindError::NoEphemeral));
    assert_eq!(bind(&mut udp, Some(HERE4), 0), Err(BindError::NoEphemeral));
    let freed = taken[5];
    assert!(command(&mut udp, Command::Unbind(freed)).is_none());
    assert_eq!(bind(&mut udp, None, 0).map(|b| b.port), Ok(freed.port));
}

/// `single_port_range` and `port_range_out_of_netns_range`: the port is in
/// the range given, whatever else is bound.
#[test]
fn a_single_port_range_gives_that_port() {
    for port in [1024u16, 40000, 65535] {
        let mut udp = engine_with(Host::new(&[HERE4]), ranged(port, port));
        assert_eq!(bind(&mut udp, None, 0).map(|b| b.port), Ok(port));
        assert_eq!(bind(&mut udp, None, 0), Err(BindError::NoEphemeral));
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
        let made: Option<Engine> = Udp::new(ranged(low, high), Host::new(&[HERE4]));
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
    assert_eq!(bind(&mut udp, Some(HERE4), 7000), Err(BindError::InUse));
    assert!(bind(&mut udp, Some(v4(127, 0, 0, 1)), 7001).is_ok());
    assert_eq!(bind(&mut udp, None, 7001), Err(BindError::InUse));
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
            datagram(from, to, build(&from, &to, (5000, 8000), &[i])),
        );
    }
    for b in [four, six] {
        for _ in 0..2 {
            let r = received(&mut udp, &b).expect("delivered");
            assert_eq!(r.source.is_v4(), b.address.expect("named").is_v4());
        }
        assert!(udp.read(&b).is_none());
    }
}

/// `cmsg_sender.c`: TTL / hop limit, TOS / traffic class and IP options per
/// datagram, which RFC 1122 4.1.4 has UDP pass "transparently to the IP
/// layer"; and the identification and DF settings that ride with them.
#[test]
fn per_datagram_ip_settings_go_to_ip_unchanged() {
    for (here, there) in [(HERE4, THERE4), (HERE6, THERE6)] {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, None, 9001).expect("a free port");
        for (ttl, tos, id, df, options) in [
            (
                Some(1u8),
                Some(0xb8u8),
                Some(1u16),
                true,
                vec![0x94, 4, 0, 0],
            ),
            (Some(255), Some(0), None, false, vec![]),
            (None, None, Some(0xffff), false, vec![1, 1, 1, 0]),
        ] {
            let mut s = request(b, there, 9000, b"cmsg");
            s.ttl = ttl;
            s.tos = tos;
            s.id = id;
            s.dont_fragment = df;
            s.options = options.clone();
            assert!(send(&mut udp, s).is_ok());
            let o = outgoing(&mut udp);
            assert_eq!(
                (o.ttl, o.tos, o.id, o.dont_fragment, &o.options[..]),
                (ttl, tos, id, df, &options[..])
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
    arrive(&mut udp, d);
    let r = received(&mut udp, &b).expect("delivered");
    assert_eq!((&r.options[..], r.tos), (&[0x94, 4, 0, 0][..], 0x2e));
}

fn icmp(kind: u8, code: u8, here: Address, there: Address, quoted: Vec<u8>) -> IcmpError<Vec<u8>> {
    IcmpError {
        sender: there,
        destination: here,
        options: Vec::new(),
        kind,
        code,
        rest: [0; 4],
        original_header: vec![0x45; 20],
        local_address: here,
        remote: there,
        quoted,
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
        arrive_icmp(
            &mut udp,
            icmp(unreachable, code, here, there, sent[..8].to_vec()),
        );
        match udp.read(&b) {
            Some(Delivery::IcmpError(r)) => {
                assert_eq!((r.local_port, r.remote_port), (b.port, 9));
                assert_eq!((r.error.kind, r.error.code), (unreachable, code));
                assert!(r.error.remote.same(&there));
            }
            _ => panic!("the error reaches the sender"),
        }
        // ICMPv6 type 4 is Parameter Problem (RFC 4443 3.4), an error to
        // pass up, not Source Quench.
        if !here.is_v4() {
            arrive_icmp(&mut udp, icmp(4, 1, here, there, sent[..8].to_vec()));
            assert!(matches!(udp.read(&b), Some(Delivery::IcmpError(_))));
        }
    }
}

#[test]
fn an_icmp_error_no_endpoint_can_take_is_dropped() {
    let mut udp = engine(Host::new(&[HERE4]));
    let b = bind(&mut udp, None, 5353).expect("a free port");
    let quote = build(&HERE4, &THERE4, (5354, 9), b"q");
    arrive_icmp(&mut udp, icmp(3, 3, HERE4, THERE4, quote[..8].to_vec()));
    assert_eq!(udp.drops(DropReason::IcmpNoPort), 1);
    arrive_icmp(&mut udp, icmp(3, 3, HERE4, THERE4, vec![0x14, 0xe9, 0]));
    assert_eq!(udp.drops(DropReason::IcmpShort), 1);
    // RFC 6633 5: "UDP endpoints MUST silently discard received ICMP Source
    // Quench messages".
    let quote = build(&HERE4, &THERE4, (5353, 9), b"q");
    arrive_icmp(&mut udp, icmp(4, 0, HERE4, THERE4, quote[..8].to_vec()));
    assert_eq!(udp.drops(DropReason::SourceQuench), 1);
    assert!(udp.read(&b).is_none());
    // A quote of only the ports is enough (RFC 792: 64 bits are quoted).
    arrive_icmp(&mut udp, icmp(3, 3, HERE4, THERE4, quote[..4].to_vec()));
    assert!(matches!(udp.read(&b), Some(Delivery::IcmpError(_))));
}
