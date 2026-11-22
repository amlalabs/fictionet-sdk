//! The IP layer alone: IPv4 and IPv6 packets up to a transport or dropped,
//! ICMP echo answered, a transport's refusal answered with Destination
//! Unreachable, and headers written for the transports' units.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::layer::{Arrival, Layer, PairRefusal};
use fictionet_layer_boundary::{Addresses, Cast, Datagram, Frame, Hop, Kind, PortRefusal, Version};
use fictionet_layer_ip::{Cidr4, Cidr6, Config, Ip, header_ok4, reassembly_bytes};

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const YOU6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;

type Layer4 = Ip<Vec<u8>>;

fn ip() -> Layer4 {
    let mut c = Config::new(1500);
    c.v4[0] = Cidr4 {
        address: ME,
        prefix: 24,
    };
    c.v4_len = 1;
    c.v6[0] = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    c.v6_len = 1;
    Ip::new(c, vec![0; reassembly_bytes(1504)])
}

const V4: Frame = Frame {
    version: Version::V4,
    cast: Cast::Unicast,
};
const V6: Frame = Frame {
    version: Version::V6,
    cast: Cast::Unicast,
};

fn v4(protocol: u8, source: u32, destination: u32, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + payload.len()];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&source.to_be_bytes());
    p[16..20].copy_from_slice(&destination.to_be_bytes());
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[20..].copy_from_slice(payload);
    p
}

fn v6(next: u8, source: u128, destination: u128, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 40 + payload.len()];
    p[0] = 0x60;
    p[4..6].copy_from_slice(&(payload.len() as u16).to_be_bytes());
    p[6] = next;
    p[7] = 64;
    p[8..24].copy_from_slice(&source.to_be_bytes());
    p[24..40].copy_from_slice(&destination.to_be_bytes());
    p[40..].copy_from_slice(payload);
    p
}

#[test]
fn a_datagram_to_us_goes_up_with_its_addresses() {
    let mut l = ip();
    let p = v4(17, YOU, ME, &[1; 12]);
    match l.arrive(0, &V4, &p) {
        Arrival::Up(r) => {
            assert_eq!((r.start, r.end), (20, 32));
            assert_eq!(
                r.said,
                Datagram {
                    addresses: Addresses::V4 {
                        source: YOU,
                        destination: ME
                    },
                    protocol: 17,
                    kind: Kind::Payload,
                }
            );
        }
        _ => panic!("up"),
    }
}

#[test]
fn malformed_or_misaddressed_datagrams_are_dropped() {
    let mut l = ip();
    let good = v4(17, YOU, ME, &[1; 12]);
    let mut bad_sum = good.clone();
    bad_sum[10] ^= 1;
    let mut bad_version = good.clone();
    bad_version[0] = 0x55;
    let mut long_total = good.clone();
    long_total[3] = 200;
    let other = v4(17, YOU, 0x0a00_0009, &[1; 12]);
    let group_source = v4(17, 0xe000_0001, ME, &[1; 12]);
    let mut fragment = v4(17, YOU, ME, &[1; 12]);
    fragment[6] = 0x20;
    let sum = {
        fragment[10] = 0;
        fragment[11] = 0;
        internet(&fragment[..20])
    };
    fragment[10..12].copy_from_slice(&sum.to_be_bytes());
    for p in [
        bad_sum,
        bad_version,
        long_total,
        other,
        group_source,
        fragment,
    ] {
        assert_eq!(l.arrive(0, &V4, &p), Arrival::Done);
    }
    assert!(header_ok4(&good).is_some());
}

#[test]
fn broadcasts_go_up() {
    let mut l = ip();
    for to in [u32::MAX, 0x0a00_00ff] {
        assert!(matches!(
            l.arrive(0, &V4, &v4(17, YOU, to, &[0; 8])),
            Arrival::Up(_)
        ));
    }
}

#[test]
fn an_echo_is_answered_with_its_data() {
    let mut l = ip();
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1, b'h', b'i'];
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    assert_eq!(l.arrive(0, &V4, &v4(1, YOU, ME, &echo)), Arrival::Done);
    let h = l.prepare(0).expect("a reply is owed");
    assert_eq!(h.requested, Hop::V4(YOU));
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    let reply = header_ok4(&out).expect("a well-formed reply");
    assert_eq!(
        (reply.source, reply.destination, reply.protocol),
        (ME, YOU, 1)
    );
    assert_eq!(
        &out[20..],
        &{
            let mut r = echo.clone();
            r[0] = 0;
            r[2] = 0;
            r[3] = 0;
            let s = internet(&r);
            r[2..4].copy_from_slice(&s.to_be_bytes());
            r
        }[..]
    );
}

#[test]
fn a_refusal_is_answered_with_destination_unreachable() {
    let mut l = ip();
    let p = v4(17, YOU, ME, &[0, 1, 0, 2, 0, 12, 0, 0, 9, 9, 9, 9]);
    l.refused(0, &V4, &p, PairRefusal::Refused(PortRefusal::Unreachable));
    let h = l.prepare(0).expect("an error is owed");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[20], out[21]), (3, 3));
    assert_eq!(&out[28..], &p[..28], "the header and eight octets");
    assert_eq!(internet(&out[20..]), 0);
    l.refused(0, &V4, &v4(99, YOU, ME, &[0; 8]), PairRefusal::Neither);
    let h = l.prepare(0).unwrap();
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[20], out[21]), (3, 2));
    let b = Frame {
        version: Version::V4,
        cast: Cast::Broadcast,
    };
    l.refused(0, &b, &v4(17, YOU, u32::MAX, &[0; 8]), PairRefusal::Neither);
    assert!(
        l.prepare(0).is_none(),
        "RFC 1122 3.2.2: no error for a broadcast"
    );
}

#[test]
fn headers_are_written_for_the_transports() {
    let mut l = ip();
    let d = Datagram {
        addresses: Addresses::V4 {
            source: ME,
            destination: YOU,
        },
        protocol: 6,
        kind: Kind::Payload,
    };
    let h = l.header(&d).unwrap();
    assert_eq!((h.len, h.requested), (20, Hop::V4(YOU)));
    let mut out = vec![0u8; 40];
    l.wrap(0, &d, &mut out);
    let w = header_ok4(&out).unwrap();
    assert_eq!(
        (w.total, w.protocol, w.source, w.destination),
        (40, 6, ME, YOU)
    );
    let far = Datagram {
        addresses: Addresses::V4 {
            source: ME,
            destination: 0x0808_0808,
        },
        protocol: 6,
        kind: Kind::Payload,
    };
    assert!(l.header(&far).is_none(), "no route without a gateway");
    l.host.config.gateway4 = 0x0a00_00fe;
    l.configured();
    assert_eq!(l.header(&far).unwrap().requested, Hop::V4(0x0a00_00fe));
}

#[test]
fn ipv6_walks_its_extension_headers() {
    let mut l = ip();
    let mut hbh = vec![17, 0, 1, 4, 0, 0, 0, 0];
    hbh.extend_from_slice(&[0; 8]);
    let p = v6(0, YOU6, ME6, &hbh);
    match l.arrive(0, &V6, &p) {
        Arrival::Up(r) => assert_eq!((r.start, r.said.protocol), (48, 17)),
        _ => panic!("up past the hop-by-hop header"),
    }
    let mut skip_no = vec![17, 0, 0x80, 4, 0, 0, 0, 0];
    skip_no.extend_from_slice(&[0; 8]);
    assert_eq!(
        l.arrive(0, &V6, &v6(0, YOU6, ME6, &skip_no)),
        Arrival::Done,
        "an option not to skip"
    );
    let h = l.prepare(0).expect("action 10: a Parameter Problem");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[40], out[41]), (4, 2));
    assert_eq!(&out[44..48], &42u32.to_be_bytes(), "the option's type");
    let mut routing = vec![17, 0, 0, 1, 0, 0, 0, 0];
    routing.extend_from_slice(&[0; 8]);
    assert_eq!(
        l.arrive(0, &V6, &v6(43, YOU6, ME6, &routing)),
        Arrival::Done,
        "segments left"
    );
    let h = l.prepare(0).expect("an unrecognized Routing Type");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[40], out[41]), (4, 0));
    assert_eq!(&out[44..48], &42u32.to_be_bytes(), "the Routing Type");
    assert_eq!(
        l.arrive(
            0,
            &V6,
            &v6(17, YOU6, 0xfe80_0000_0000_0000_0000_0000_0000_0009, &[0; 8])
        ),
        Arrival::Done
    );
}
