//! smoltcp 0.14's UDP wire tests (`wire/udp.rs`), as scenarios through the
//! engine, and a differential run of the engine, smoltcp's parser and an
//! RFC 768 / RFC 8200 8.1 oracle over the same datagrams.
//!
//! Every header field the engine writes is fixed by RFC 768 once the ports,
//! the data and the addresses are given (the checksum too, with its zero
//! sent as all ones), so whole headers are compared on the send side.

mod support;

use fictionet_engine_udp::{Address, Command, DropReason, IpOutput};
use fictionet_core::Source;
use smoltcp::phy::ChecksumCapabilities;
use smoltcp::wire::{IpAddress, UdpPacket, UdpRepr};
use support::*;

const SRC: Address = v4(192, 168, 1, 1);
const DST: Address = v4(192, 168, 1, 2);

/// smoltcp's `PACKET_BYTES`: 48896 to 53, Length 12, checksum 0x124d.
const PACKET: [u8; 12] = [
    0xbf, 0x00, 0x00, 0x35, 0x00, 0x0c, 0x12, 0x4d, 0xaa, 0x00, 0x00, 0xff,
];
const NO_CHECKSUM: [u8; 12] = [
    0xbf, 0x00, 0x00, 0x35, 0x00, 0x0c, 0x00, 0x00, 0xaa, 0x00, 0x00, 0xff,
];
const PAYLOAD: [u8; 4] = [0xaa, 0x00, 0x00, 0xff];

fn theirs(a: &Address) -> IpAddress {
    match a {
        Address::V4(x) => IpAddress::Ipv4((*x).into()),
        Address::V6(x) => IpAddress::Ipv6((*x).into()),
    }
}

/// smoltcp's verdict on a datagram, as its interface reaches it:
/// `new_checked` then `Repr::parse` with every checksum checked.
fn smoltcp_accepts(source: &Address, destination: &Address, bytes: &[u8]) -> bool {
    let Ok(packet) = UdpPacket::new_checked(bytes) else {
        return false;
    };
    UdpRepr::parse(
        &packet,
        &theirs(source),
        &theirs(destination),
        &ChecksumCapabilities::default(),
    )
    .is_ok()
}

/// The verdict RFC 768, RFC 1122 4.1.3.4 and RFC 8200 8.1 give: at least a
/// header, 8 <= Length <= the octets IP passed, and a checksum that is
/// either absent (zero, IPv4 only) or verifies.
fn rfc_accepts(source: &Address, destination: &Address, bytes: &[u8]) -> bool {
    if bytes.len() < 8 {
        return false;
    }
    let length = usize::from(u16::from_be_bytes([bytes[4], bytes[5]]));
    if length < 8 || length > bytes.len() {
        return false;
    }
    let field = u16::from_be_bytes([bytes[6], bytes[7]]);
    if field == 0 {
        return source.is_v4();
    }
    // The receiver's test: the sum over everything, the field included, is
    // all ones; equivalently the field matches the computed value, where a
    // computed zero may arrive as either representation of zero.
    let computed = rfc_checksum(source, destination, bytes);
    computed == field || (computed == 0 && field == 0xffff)
}

const SRC6: Address = v6([0xfe80, 0, 0, 0, 0, 0, 0, 1]);
const DST6: Address = v6([0xfe80, 0, 0, 0, 0, 0, 0, 2]);

/// The engine's verdict: the datagram passed validation when it was
/// delivered, reached the no-port path (reported or counted as NoPort), or
/// found its binding's buffer full, which comes after validation.
fn ours_accepts(source: Address, destination: Address, bytes: &[u8]) -> bool {
    let host = Host::new(&[destination]);
    let mut udp = engine(host);
    let port = if bytes.len() >= 4 {
        u16::from_be_bytes([bytes[2], bytes[3]])
    } else {
        0
    };
    let bound = if port != 0 {
        Some(bind(&mut udp, None, port).expect("a free port"))
    } else {
        None
    };
    arrive(&mut udp, datagram(source, destination, bytes.to_vec()));
    let delivered = match bound {
        Some(b) => received(&mut udp, &b).is_some(),
        None => false,
    };
    let reported = matches!(
        Source::<IpOutput<Vec<u8>>>::next(&mut udp),
        Some(IpOutput::PortUnreachable(_))
    );
    let rejected = [
        DropReason::Short,
        DropReason::BadLength,
        DropReason::BadChecksum,
        DropReason::Ipv6ZeroChecksum,
    ]
    .iter()
    .map(|r| udp.drops(*r))
    .sum::<u64>();
    let accepted = delivered
        || reported
        || udp.drops(DropReason::NoPort) == 1
        || udp.drops(DropReason::Full) == 1;
    assert_ne!(
        accepted,
        rejected == 1,
        "a datagram is either taken in or dropped by validation, once"
    );
    accepted
}

#[test]
fn deconstruct_and_parse() {
    assert!(smoltcp_accepts(&SRC, &DST, &PACKET));
    let mut udp = engine(Host::new(&[DST]));
    let b = bind(&mut udp, None, 53).expect("a free port");
    arrive(&mut udp, datagram(SRC, DST, PACKET.to_vec()));
    let r = received(&mut udp, &b).expect("delivered");
    assert_eq!(r.source_port, 48896);
    assert_eq!(r.destination_port, 53);
    assert_eq!(data(&r), &PAYLOAD);
    assert!(r.checksummed);
    assert!(r.source.same(&SRC) && r.destination.same(&DST));
}

#[test]
fn construct_and_emit() {
    let mut udp = engine(Host::new(&[SRC]));
    let b = bind(&mut udp, Some(SRC), 48896).expect("a free port");
    assert_eq!(send(&mut udp, request(b, DST, 53, &PAYLOAD)), Ok(SRC));
    let o = outgoing(&mut udp);
    assert!(o.source.same(&SRC) && o.destination.same(&DST));
    assert_eq!(wire(&o), PACKET);
}

#[test]
fn impossible_length_is_refused() {
    let mut bytes = PACKET;
    bytes[4..6].copy_from_slice(&4u16.to_be_bytes());
    assert!(!smoltcp_accepts(&SRC, &DST, &bytes));
    let mut udp = engine(Host::new(&[DST]));
    let b = bind(&mut udp, None, 53).expect("a free port");
    arrive(&mut udp, datagram(SRC, DST, bytes.to_vec()));
    assert!(received(&mut udp, &b).is_none());
    assert_eq!(udp.drops(DropReason::BadLength), 1);
}

#[test]
fn a_computed_zero_goes_out_as_all_ones() {
    // smoltcp's case: 1 to 31881, no data, between its two addresses.
    assert_eq!(rfc_checksum(&SRC, &DST, &[0, 1, 0x7c, 0x89, 0, 8, 0, 0]), 0);
    let mut udp = engine(Host::new(&[SRC]));
    let b = bind(&mut udp, None, 1).expect("a free port");
    assert_eq!(send(&mut udp, request(b, DST, 31881, &[])), Ok(SRC));
    let bytes = wire(&outgoing(&mut udp));
    assert_eq!(u16::from_be_bytes([bytes[6], bytes[7]]), 0xffff);
    assert!(smoltcp_accepts(&SRC, &DST, &bytes));
    let mut theirs = [0u8; 8];
    let mut packet = UdpPacket::new_unchecked(&mut theirs[..]);
    packet.set_src_port(1);
    packet.set_dst_port(31881);
    packet.set_len(8);
    packet.fill_checksum(&self::theirs(&SRC), &self::theirs(&DST));
    assert_eq!(&bytes[..], &theirs[..]);

    // The receiver takes all ones as a checksum that verifies.
    let mut far = engine(Host::new(&[DST]));
    let to = bind(&mut far, None, 31881).expect("a free port");
    arrive(&mut far, datagram(SRC, DST, bytes));
    assert!(received(&mut far, &to).expect("delivered").checksummed);
}

#[test]
fn no_checksum_on_ipv4_is_accepted_and_marked() {
    assert!(smoltcp_accepts(&SRC, &DST, &NO_CHECKSUM));
    let mut udp = engine(Host::new(&[DST]));
    let b = bind(&mut udp, None, 53).expect("a free port");
    arrive(&mut udp, datagram(SRC, DST, NO_CHECKSUM.to_vec()));
    let r = received(&mut udp, &b).expect("delivered");
    assert!(!r.checksummed);
    assert_eq!(data(&r), &PAYLOAD);
}

/// RFC 8200 8.1: "IPv6 receivers must discard UDP packets containing a zero
/// checksum". smoltcp's `verify_checksum` returns true for a zero field
/// before it looks at the family, so its `Repr::parse` takes the datagram
/// over IPv6; the engine discards it.
#[test]
fn a_zero_checksum_over_ipv6_is_discarded_where_smoltcp_takes_it() {
    let mut bytes = build(&SRC6, &DST6, (48896, 53), &PAYLOAD);
    bytes[6] = 0;
    bytes[7] = 0;
    assert!(smoltcp_accepts(&SRC6, &DST6, &bytes));
    assert!(!rfc_accepts(&SRC6, &DST6, &bytes));
    let mut udp = engine(Host::new(&[DST6]));
    let b = bind(&mut udp, None, 53).expect("a free port");
    arrive(&mut udp, datagram(SRC6, DST6, bytes));
    assert!(received(&mut udp, &b).is_none());
    assert_eq!(udp.drops(DropReason::Ipv6ZeroChecksum), 1);
    assert!(Source::<IpOutput<Vec<u8>>>::next(&mut udp).is_none());
}

/// A mutation of a well-formed datagram.
#[derive(Clone, Copy, Debug)]
enum Flaw {
    None,
    Length(u16),
    Truncate(usize),
    Extend(usize),
    Checksum(u16),
    FlipData(usize),
    ZeroChecksum,
    OtherZero,
}

fn flawed(bytes: &[u8], flaw: Flaw) -> Vec<u8> {
    let mut out = bytes.to_vec();
    match flaw {
        Flaw::None => {}
        Flaw::Length(l) => out[4..6].copy_from_slice(&l.to_be_bytes()),
        Flaw::Truncate(n) => out.truncate(out.len().saturating_sub(n)),
        Flaw::Extend(n) => out.extend(std::iter::repeat_n(0x5a, n)),
        Flaw::Checksum(x) => {
            let field = u16::from_be_bytes([out[6], out[7]]) ^ x;
            out[6..8].copy_from_slice(&field.to_be_bytes());
        }
        Flaw::FlipData(at) => {
            if out.len() > 8 {
                let at = 8 + at % (out.len() - 8);
                out[at] ^= 0x10;
            }
        }
        Flaw::ZeroChecksum => {
            out[6] = 0;
            out[7] = 0;
        }
        // The other representation of a computed zero: 0xffff and 0x0000
        // differ only in their one's complement sign.
        Flaw::OtherZero => {
            if out[6..8] == [0xff, 0xff] {
                out[6] = 0;
                out[7] = 0;
            }
        }
    }
    out
}

/// Every datagram from a corpus of sizes, ports, families and flaws gets
/// the RFC's verdict from the engine. smoltcp differs only where its
/// differences are classified: a zero checksum over IPv6 (its bug, RFC 8200
/// 8.1) and a destination port of zero (its choice: RFC 768 leaves port 0
/// to IANA, which reserves it, and no UDP RFC tells a receiver to drop it).
#[test]
fn the_engine_gives_the_rfc_verdict_and_smoltcp_differs_only_where_classified() {
    let sizes = [0usize, 1, 2, 3, 7, 8, 9, 63, 64, 65, 255, 1472, 1473, 9000];
    let flaws = [
        Flaw::None,
        Flaw::Length(0),
        Flaw::Length(7),
        Flaw::Length(8),
        Flaw::Length(u16::MAX),
        Flaw::Truncate(1),
        Flaw::Truncate(3),
        Flaw::Extend(1),
        Flaw::Extend(5),
        Flaw::Checksum(1),
        Flaw::Checksum(0x8000),
        Flaw::FlipData(0),
        Flaw::FlipData(41),
        Flaw::ZeroChecksum,
        Flaw::OtherZero,
    ];
    let mut zero_v6 = 0;
    let mut port_zero = 0;
    let mut seed = 1;
    for (source, destination) in [(SRC, DST), (SRC6, DST6)] {
        for size in sizes {
            for ports in [(48896, 53), (0, 9), (7, 0), (65535, 65535)] {
                seed += 1;
                let good = build(&source, &destination, ports, &pattern(size, seed));
                for flaw in flaws {
                    let bytes = flawed(&good, flaw);
                    let rfc = rfc_accepts(&source, &destination, &bytes);
                    let ours = ours_accepts(source, destination, &bytes);
                    assert_eq!(ours, rfc, "{source:?} {size} {ports:?} {flaw:?}");
                    let smol = smoltcp_accepts(&source, &destination, &bytes);
                    if smol == rfc {
                        continue;
                    }
                    let field = u16::from_be_bytes([bytes[6], bytes[7]]);
                    let dst_port = u16::from_be_bytes([bytes[2], bytes[3]]);
                    if smol && !source.is_v4() && field == 0 {
                        zero_v6 += 1;
                    } else if !smol && dst_port == 0 {
                        port_zero += 1;
                    } else {
                        panic!(
                            "unclassified difference: smoltcp {smol}, RFC {rfc}: \
                             {source:?} {size} {ports:?} {flaw:?}"
                        );
                    }
                }
            }
        }
    }
    assert!(zero_v6 > 0 && port_zero > 0, "the classified cases were run");
}

/// Every datagram the engine sends is the one RFC 768 defines, and the one
/// smoltcp's `Repr::emit` writes for the same ports, data and addresses.
#[test]
fn sent_datagrams_match_the_rfc_and_smoltcp_byte_for_byte() {
    let mut seed = 100;
    for (source, destination) in [(SRC, DST), (SRC6, DST6)] {
        let mut udp = engine(Host::new(&[source]));
        for size in [0usize, 1, 2, 3, 17, 64, 511, 1472, 8192, 65507] {
            for (from, to) in [(1u16, 31881u16), (53, 53), (49152, 65535)] {
                seed += 1;
                let payload = pattern(size, seed);
                let b = bind(&mut udp, None, from).expect("a free port");
                assert_eq!(
                    send(&mut udp, request(b, destination, to, &payload)),
                    Ok(source)
                );
                let o = outgoing(&mut udp);
                let bytes = wire(&o);
                assert_eq!(bytes, build(&source, &destination, (from, to), &payload));
                assert_eq!(&o.payload[..], &payload[..], "the data is passed as given");

                let mut theirs = vec![0u8; size + 8];
                let mut packet = UdpPacket::new_unchecked(&mut theirs[..]);
                UdpRepr {
                    src_port: from,
                    dst_port: to,
                }
                .emit(
                    &mut packet,
                    &self::theirs(&source),
                    &self::theirs(&destination),
                    size,
                    |p| p.copy_from_slice(&payload),
                    &ChecksumCapabilities::default(),
                );
                assert_eq!(bytes, theirs, "{source:?} {size} {from} {to}");
                assert!(smoltcp_accepts(&source, &destination, &bytes));
                // The RFC helper agrees with the workspace checksum, so the
                // oracle is not checking itself.
                assert_eq!(
                    codec_checksum(&source, &destination, &bytes),
                    rfc_checksum(&source, &destination, &bytes),
                );
                assert!(command(&mut udp, Command::Unbind(b)).is_none());
            }
        }
    }
}
