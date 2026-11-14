//! The Internet checksum (RFC 1071), its pseudo-headers (RFC 9293 section
//! 3.1, RFC 768, RFC 8200 section 8.1) and its incremental update (RFC 1624).
//!
//! The specification is the RFC's own arithmetic, written here one word at
//! a time with the end-around carry after each addition. The production
//! code adds four bytes at a time into a 64-bit sum and folds once. The
//! fuzz target says they agree on every input, which is what the Lean
//! proofs in `verification/packet-udp/lean/Ip/Checksum.lean` say.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use fictionet::stdlib::network::ip;

use crate::input::Input;

/// RFC 1071 section 1: the one's complement of the one's complement sum
/// of the data as 16-bit big-endian words, an odd last byte padded with a
/// zero byte.
pub fn rfc1071(data: &[u8]) -> u16 {
    !ones_sum(data)
}

fn ones_sum(data: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    for pair in data.chunks(2) {
        let word = u16::from_be_bytes([pair[0], pair.get(1).copied().unwrap_or(0)]);
        sum += u32::from(word);
        sum = (sum & 0xffff) + (sum >> 16);
    }
    sum as u16
}

/// The pseudo-header that a TCP, UDP or ICMPv6 checksum covers before the
/// data. IPv4: source, destination, a zero byte, the protocol and the
/// 16-bit length (RFC 9293 section 3.1, RFC 768). IPv6: source,
/// destination, the 32-bit length, three zero bytes and the next header
/// (RFC 8200 section 8.1).
pub fn pseudo_header(src: IpAddr, dst: IpAddr, protocol: u8, len: usize) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    match (src, dst) {
        (IpAddr::V4(s), IpAddr::V4(d)) => {
            out.extend_from_slice(&s.octets());
            out.extend_from_slice(&d.octets());
            out.push(0);
            out.push(protocol);
            out.extend_from_slice(&u16::try_from(len).ok()?.to_be_bytes());
        }
        (IpAddr::V6(s), IpAddr::V6(d)) => {
            out.extend_from_slice(&s.octets());
            out.extend_from_slice(&d.octets());
            out.extend_from_slice(&u32::try_from(len).ok()?.to_be_bytes());
            out.extend_from_slice(&[0, 0, 0, protocol]);
        }
        _ => return None,
    }
    Some(out)
}

/// Inputs that reach every check: IPv4 and IPv6, odd and even data, good
/// and bad headers, and TTLs that are forwarded and that expire.
pub fn seeds() -> Vec<Vec<u8>> {
    let header = |v6: bool, field: u16, ttl: u8, len: usize| {
        let mut s = vec![u8::from(v6), 6];
        s.extend(std::iter::repeat_n(0x11, if v6 { 32 } else { 8 }));
        s.extend_from_slice(&field.to_be_bytes());
        let mut payload: Vec<u8> = (0..len).map(|i| (i * 37 + 5) as u8).collect();
        if len >= 20 {
            payload[8] = ttl;
        }
        s.extend(payload);
        s
    };
    vec![
        Vec::new(),
        header(false, 1, 64, 3),
        header(true, 0, 64, 41),
        header(false, 1, 64, 20),
        header(false, 0, 64, 60),
        header(false, 1, 1, 20),
        header(false, 3, 0, 28),
        header(true, 5, 255, 1500),
        // A good IPv4 header whose checksum after the hop is 0x0000: with
        // the field zeroed, its words sum to 0xffff (0x4500 + 0x3f00 +
        // 0x7bff), where 0xffff would check just as well. Field 5 is odd
        // (a good header) and puts the filled-in checksum at bytes 10 and
        // 11, which the header checksum then overwrites.
        {
            let mut s = vec![0, 6];
            s.extend([0x11; 8]);
            s.extend_from_slice(&5u16.to_be_bytes());
            let mut packet = [0u8; 20];
            packet[0] = 0x45;
            packet[8] = 64;
            packet[12] = 0x7b;
            packet[13] = 0xff;
            s.extend(packet);
            s
        },
    ]
}

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let v6 = input.bool();
    let protocol = input.u8();
    let (src, dst) = if v6 {
        let s: [u8; 16] = std::array::from_fn(|_| input.u8());
        let d: [u8; 16] = std::array::from_fn(|_| input.u8());
        (IpAddr::V6(Ipv6Addr::from(s)), IpAddr::V6(Ipv6Addr::from(d)))
    } else {
        (
            IpAddr::V4(Ipv4Addr::from(input.u32())),
            IpAddr::V4(Ipv4Addr::from(input.u32())),
        )
    };
    let field = input.u16();
    let mut payload = input.rest().to_vec();
    payload.truncate(usize::from(u16::MAX));

    // The production checksum is RFC 1071's, for any data.
    // mutant: src/stdlib/network/ip/checksum.rs:sum `acc += (rest[rest.len() - 1] as u64) << 8;` -> `acc += rest[rest.len() - 1] as u64;`
    // input: seed-1
    assert_eq!(
        ip::checksum(&payload),
        rfc1071(&payload),
        "RFC 1071 checksum"
    );

    // The transport checksum is RFC 1071's over the pseudo-header and data.
    let mut covered = pseudo_header(src, dst, protocol, payload.len()).expect("one family");
    covered.extend_from_slice(&payload);
    // mutant: src/stdlib/network/ip.rs:pseudo_header_sum `acc + protocol as u64 + len as u64` -> `acc + protocol as u64`
    // input: seed-1
    assert_eq!(
        ip::transport_checksum(src, dst, protocol, &payload),
        rfc1071(&covered),
        "transport checksum over the pseudo-header",
    );

    // A checksum written into its zeroed field makes the data check to 0.
    if payload.len() >= 2 {
        let at = usize::from(field) % (payload.len() / 2) * 2;
        payload[at..at + 2].copy_from_slice(&[0, 0]);
        let c = ip::checksum(&payload);
        payload[at..at + 2].copy_from_slice(&c.to_be_bytes());
        // mutant: src/stdlib/network/ip/checksum.rs:fold `!(acc as u16)` -> `if acc == 0xffff { 0xffff } else { !(acc as u16) }`
        // input: seed-3
        assert_eq!(ip::checksum(&payload), 0, "a filled-in checksum checks");
    }

    // RFC 1624: lowering the TTL updates the header checksum so that the
    // header checks exactly as it did before. A good header stays good, and
    // its field is what a full recompute gives. A bad one stays bad.
    if payload.len() >= 20 {
        let mut packet = payload;
        packet[0] = 0x45;
        let good = field & 1 == 1;
        if good {
            ip::set_header_checksum(&mut packet[..20]);
        }
        let before = rfc1071(&packet[..20]);
        let ttl = packet[8];
        match ip::hop(&mut packet) {
            ip::Hop::Forward => {
                // mutant: src/stdlib/network/ip.rs:hop `if ttl <= 1 {` -> `if ttl < 1 {`
                // input: seed-5
                assert!(ttl > 1, "only a TTL above 1 is forwarded");
                // mutant: src/stdlib/network/ip.rs:hop `packet[8] = ttl - 1;` -> `packet[8] = ttl - 2;`
                // input: seed-3
                assert_eq!(packet[8], ttl - 1, "the TTL drops by one");
                // mutant: src/stdlib/network/ip/checksum.rs:update `fold(u64::from(!hc) + u64::from(!old) + u64::from(new))` -> `fold(u64::from(!hc) + u64::from(!old) + u64::from(new) + 1)`
                // input: seed-3
                assert_eq!(rfc1071(&packet[..20]), before, "RFC 1624 update");
                if good {
                    let mut full = packet[..20].to_vec();
                    ip::set_header_checksum(&mut full);
                    // mutant: src/stdlib/network/ip/checksum.rs:update `fold(u64::from(!hc) + u64::from(!old) + u64::from(new))` -> `match fold(u64::from(!hc) + u64::from(!old) + u64::from(new)) { 0 => 0xffff, c => c }`
                    // input: seed-8
                    assert_eq!(full, packet[..20], "the update equals a recompute");
                }
            }
            // mutant: src/stdlib/network/ip.rs:hop `if ttl <= 1 {` -> `if ttl <= 64 {`
            // input: seed-3
            ip::Hop::Expired => assert!(ttl <= 1, "a TTL above 1 is forwarded"),
            ip::Hop::NotIp => panic!("a 20-byte IPv4 header is IP"),
        }
    }
}
