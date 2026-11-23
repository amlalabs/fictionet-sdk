//! Whole segments decoded and encoded, against etherparse's checksum and a
//! plain reading of RFC 9293 section 3.1.

use etherparse::{TcpHeader, TcpOptionElement};
use fictionet_proto_tcp::segment::{
    AREA_MAX, DecodeError, Network, Outgoing, Permitted, SackBlock, Summary, Timestamps, begin,
    begin_established, decode, encode, encode_with, header_len, max_segment_len, options,
    pseudo_const, seal, write,
};

/// Two values that print alike: the summary has no `PartialEq`, whose
/// derived form Aeneas cannot translate.
fn same<T: core::fmt::Debug>(a: &T, b: &T) -> bool {
    format!("{a:?}") == format!("{b:?}")
}

const SOURCE: [u8; 4] = [10, 0, 0, 1];
const DESTINATION: [u8; 4] = [10, 0, 0, 2];

const fn network() -> Network {
    Network::V4 {
        source: u32::from_be_bytes(SOURCE),
        destination: u32::from_be_bytes(DESTINATION),
    }
}

/// A segment etherparse writes, checksum included.
fn written(options: &[TcpOptionElement], payload: &[u8]) -> Vec<u8> {
    let mut header = TcpHeader::new(4000, 80, 0x0102_0304, 4096);
    header.acknowledgment_number = 0x0a0b_0c0d;
    header.ack = true;
    header.psh = true;
    header.urgent_pointer = 7;
    header.set_options(options).unwrap();
    header.checksum = header
        .calc_checksum_ipv4_raw(SOURCE, DESTINATION, payload)
        .unwrap();
    let mut bytes = header.to_bytes().to_vec();
    bytes.extend_from_slice(payload);
    bytes
}

/// The checksum field as RFC 9293 section 3.1 defines it, summed plainly.
fn reference_checksum(bytes: &[u8]) -> u16 {
    let mut all = Vec::new();
    all.extend_from_slice(&SOURCE);
    all.extend_from_slice(&DESTINATION);
    all.extend_from_slice(&[0, 6]);
    all.extend_from_slice(&u16::try_from(bytes.len()).unwrap().to_be_bytes());
    all.extend_from_slice(bytes);
    all[12 + 16] = 0;
    all[12 + 17] = 0;
    if all.len() % 2 == 1 {
        all.push(0);
    }
    let mut sum: u32 = 0;
    for word in all.chunks(2) {
        sum += u32::from(u16::from_be_bytes([word[0], word[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(u16::try_from(sum).unwrap())
}

#[test]
fn decodes_what_etherparse_writes() {
    let bytes = written(
        &[
            TcpOptionElement::MaximumSegmentSize(1460),
            TcpOptionElement::WindowScale(7),
            TcpOptionElement::SelectiveAcknowledgementPermitted,
            TcpOptionElement::Timestamp(11, 22),
        ],
        b"hello, world",
    );
    let decoded = decode(&network(), &bytes).unwrap();
    assert_eq!(decoded.fields.source_port, 4000);
    assert_eq!(decoded.fields.destination_port, 80);
    assert_eq!(decoded.fields.sequence, 0x0102_0304);
    assert_eq!(decoded.fields.acknowledgment, 0x0a0b_0c0d);
    assert_eq!(decoded.fields.flags, 0x18);
    assert_eq!(decoded.fields.window, 4096);
    assert_eq!(decoded.fields.urgent, 7);
    assert_eq!(decoded.options.mss, Some(1460));
    assert_eq!(decoded.options.window_scale, Some(7));
    assert_eq!(decoded.options.sack_permitted, Permitted::Yes);
    assert_eq!(
        decoded.options.timestamps,
        Some(Timestamps {
            value: 11,
            echo: 22
        })
    );
    assert_eq!(
        &bytes[4 * usize::from(decoded.fields.data_offset)..],
        b"hello, world"
    );
    assert_eq!(decoded.fields.checksum, reference_checksum(&bytes));
}

#[test]
fn every_flipped_bit_breaks_the_checksum() {
    let bytes = written(&[TcpOptionElement::MaximumSegmentSize(536)], b"abc");
    for at in 0..bytes.len() {
        // Octet 12 holds the Data Offset, which fails earlier checks.
        if at == 12 {
            continue;
        }
        for bit in 0..8 {
            let mut broken = bytes.clone();
            broken[at] ^= 1 << bit;
            let result = decode(&network(), &broken);
            // Flipping a checksum bit can land on the other zero.
            if let Ok(decoded) = result {
                assert!(at == 16 || at == 17);
                let field = decoded.fields.checksum;
                let wanted = reference_checksum(&broken);
                assert!(field == 0 && wanted == 0xffff || field == 0xffff && wanted == 0);
            } else {
                assert!(matches!(result, Err(DecodeError::BadChecksum)));
            }
        }
    }
}

#[test]
fn the_order_of_checks() {
    let net = network();
    assert!(matches!(decode(&net, &[0; 19]), Err(DecodeError::TooShort)));
    assert!(matches!(
        decode(&net, &vec![0; 65516]),
        Err(DecodeError::TooLong)
    ));
    let mut bytes = written(&[], b"");
    bytes[12] = 4 << 4;
    assert!(matches!(
        decode(&net, &bytes),
        Err(DecodeError::DataOffsetTooSmall)
    ));
    bytes[12] = 6 << 4;
    assert!(matches!(
        decode(&net, &bytes),
        Err(DecodeError::DataOffsetBeyondSegment)
    ));
    bytes[12] = 5 << 4;
    bytes[16] ^= 1;
    assert!(matches!(
        decode(&net, &bytes),
        Err(DecodeError::BadChecksum)
    ));
}

#[test]
fn option_areas() {
    assert!(same(&options(&[]), &Ok(Summary::absent())));
    assert!(same(&options(&[1, 1, 0, 0]), &Ok(Summary::absent())));
    assert!(same(&options(&[1]), &Ok(Summary::absent())));
    assert!(matches!(
        options(&[0, 0, 1, 0]),
        Err(DecodeError::NonZeroPadding)
    ));
    assert!(matches!(
        options(&[9]),
        Err(DecodeError::IllegalOptionLength(9))
    ));
    assert!(matches!(
        options(&[9, 1, 0, 0]),
        Err(DecodeError::IllegalOptionLength(9))
    ));
    assert!(matches!(
        options(&[9, 5, 0, 0]),
        Err(DecodeError::IllegalOptionLength(9))
    ));
    assert!(matches!(
        options(&[2, 3, 0, 0]),
        Err(DecodeError::IllegalOptionLength(2))
    ));
    // An unknown kind is skipped; the first of each kind counts.
    let summary = options(&[9, 3, 7, 2, 4, 1, 0, 2, 4, 2, 0, 3, 3, 5, 3, 3, 6, 0]).unwrap();
    assert_eq!(summary.mss, Some(256));
    assert_eq!(summary.window_scale, Some(5));
    // SACK blocks of two options, in order.
    let mut area = vec![5, 18];
    area.extend_from_slice(&[0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4]);
    area.extend_from_slice(&[5, 10, 0, 0, 0, 5, 0, 0, 0, 6]);
    let summary = options(&area).unwrap();
    assert_eq!(summary.sack_len, 3);
    assert_eq!(summary.sack[0], SackBlock { left: 1, right: 2 });
    assert_eq!(summary.sack[2], SackBlock { left: 5, right: 6 });
}

const fn outgoing(options: Summary) -> Outgoing {
    Outgoing {
        source_port: 80,
        destination_port: 4000,
        sequence: 99,
        acknowledgment: 1234,
        flags: 0x12,
        window: 65535,
        urgent: 0,
        options,
    }
}

#[test]
fn encodes_what_decodes() {
    let mut sack = [SackBlock { left: 0, right: 0 }; 4];
    sack[0] = SackBlock { left: 7, right: 9 };
    let cases = [
        Summary::absent(),
        Summary {
            mss: Some(1460),
            window_scale: Some(7),
            timestamps: Some(Timestamps { value: 1, echo: 2 }),
            sack_permitted: Permitted::Yes,
            ..Summary::absent()
        },
        Summary {
            sack,
            sack_len: 1,
            timestamps: Some(Timestamps { value: 3, echo: 4 }),
            ..Summary::absent()
        },
    ];
    for options in cases {
        for payload in [&b""[..], b"x", b"some text"] {
            let segment = outgoing(options);
            let header = encode(&network(), &segment, payload).unwrap();
            let mut bytes = header.bytes[..usize::from(header.len)].to_vec();
            bytes.extend_from_slice(payload);
            let decoded = decode(&network(), &bytes).unwrap();
            assert!(same(&decoded.options, &options));
            assert_eq!(decoded.fields.sequence, 99);
            assert_eq!(decoded.fields.reserved, 0);
            assert_eq!(decoded.fields.checksum, reference_checksum(&bytes));
        }
    }
}

/// Further options go after the summary's, as they are: the segment
/// decodes to the same summary, the octets stand in the option area after
/// the summary's options, and the checksum covers them.
#[test]
fn encodes_further_options_after_the_summary() {
    let summary = Summary {
        mss: Some(1460),
        timestamps: Some(Timestamps { value: 1, echo: 2 }),
        ..Summary::absent()
    };
    // Two options of kind 30 (RFC 8684 section 3), seven octets in all.
    let extra = [30, 4, 0x20, 0x01, 30, 3, 0x70];
    let header = encode_with(&network(), &outgoing(summary), &extra, b"data").unwrap();
    let mut bytes = header.bytes[..usize::from(header.len)].to_vec();
    bytes.extend_from_slice(b"data");
    let decoded = decode(&network(), &bytes).unwrap();
    assert!(same(&decoded.options, &summary));
    // MSS 4 and Timestamps 10 octets, then the further options, then padding.
    assert_eq!(&bytes[34..41], &extra);
    assert_eq!(usize::from(header.len), 20 + 24);
    assert!(bytes[41..44].iter().all(|b| *b == 0));
    assert_eq!(decoded.fields.checksum, reference_checksum(&bytes));
    // With no further options it is `encode`.
    assert_eq!(
        encode_with(&network(), &outgoing(summary), &[], b"data"),
        encode(&network(), &outgoing(summary), b"data")
    );
    // Options and further options over forty octets have no encoding.
    let long = [1u8; AREA_MAX - 13];
    assert!(encode_with(&network(), &outgoing(summary), &long, b"").is_none());
    assert!(encode_with(&network(), &outgoing(summary), &long[1..], b"").is_some());
}

/// Written in place in front of its payload, a header is the octets
/// `encode_with` gives, with the same checksum, whatever the octets held
/// before; a length that is not the header's writes nothing.
#[test]
fn writes_in_place_what_encode_with_gives() {
    let summary = Summary {
        mss: Some(1460),
        timestamps: Some(Timestamps { value: 1, echo: 2 }),
        ..Summary::absent()
    };
    let extra = [30, 4, 0x20, 0x01, 30, 3, 0x70];
    let header = encode_with(&network(), &outgoing(summary), &extra, b"data").unwrap();
    let length = usize::from(header.len);
    assert_eq!(
        header_len(&network(), &outgoing(summary), extra.len(), 4),
        Some(length)
    );
    let mut segment = vec![0xa5u8; length];
    segment.extend_from_slice(b"data");
    assert!(write(
        &network(),
        &outgoing(summary),
        &extra,
        length,
        &mut segment
    ));
    assert_eq!(&segment[..length], &header.bytes[..length]);
    assert_eq!(&segment[length..], b"data");
    let before = segment.clone();
    assert!(!write(
        &network(),
        &outgoing(summary),
        &extra,
        length - 4,
        &mut segment
    ));
    assert!(!write(
        &network(),
        &outgoing(summary),
        &extra,
        length,
        &mut segment[..length - 1]
    ));
    assert_eq!(segment, before);
}

#[test]
fn refuses_what_has_no_encoding() {
    let full = Summary {
        mss: Some(1),
        window_scale: Some(1),
        timestamps: Some(Timestamps { value: 1, echo: 1 }),
        sack_permitted: Permitted::Yes,
        sack: [SackBlock { left: 0, right: 0 }; 4],
        sack_len: 3,
    };
    assert!(encode(&network(), &outgoing(full), b"").is_none());
    assert_eq!(
        encode(&network(), &outgoing(Summary::absent()), &vec![0; 65496]),
        None
    );
    assert!(encode(&network(), &outgoing(Summary::absent()), &vec![0; 65495]).is_some());
}

/// Over IPv6 the checksum covers RFC 8200 section 8.1's pseudo-header: what
/// etherparse writes decodes, and what `encode` writes carries
/// etherparse's checksum.
#[test]
fn ipv6_checksums_match_etherparse() {
    let source: [u8; 16] = [0x20, 1, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    let destination: [u8; 16] = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0xff, 0xfe, 0, 0, 2];
    let net = Network::V6 {
        source: u128::from_be_bytes(source),
        destination: u128::from_be_bytes(destination),
    };
    for payload in [&b""[..], b"x", b"hello, world"] {
        let mut header = TcpHeader::new(4000, 80, 0x0102_0304, 4096);
        header.ack = true;
        header
            .set_options(&[TcpOptionElement::Timestamp(11, 22)])
            .unwrap();
        header.checksum = header
            .calc_checksum_ipv6_raw(source, destination, payload)
            .unwrap();
        let mut bytes = header.to_bytes().to_vec();
        bytes.extend_from_slice(payload);
        let decoded = decode(&net, &bytes).unwrap();
        assert_eq!(decoded.fields.checksum, header.checksum);
        let mut wrong = bytes.clone();
        wrong[0] ^= 1;
        assert!(matches!(
            decode(&net, &wrong),
            Err(DecodeError::BadChecksum)
        ));

        let ours = encode(
            &net,
            &outgoing(Summary {
                timestamps: Some(Timestamps { value: 1, echo: 2 }),
                ..Summary::absent()
            }),
            payload,
        )
        .unwrap();
        let theirs = TcpHeader::from_slice(&ours.bytes[..usize::from(ours.len)])
            .unwrap()
            .0;
        let field = u16::from_be_bytes([ours.bytes[16], ours.bytes[17]]);
        assert_eq!(
            field,
            theirs
                .calc_checksum_ipv6_raw(source, destination, payload)
                .unwrap()
        );
    }
}

/// `begin_established` produces the exact same header octets and checksum
/// state as `begin` for both IPv4 and IPv6, with and without Timestamps.
#[test]
fn begin_established_matches_begin() {
    let v4 = network();
    let v6 = Network::V6 {
        source: 0xfd00_0000_0000_0000_0000_0000_0000_0001,
        destination: 0xfd00_0000_0000_0000_0000_0000_0000_0002,
    };
    for net in [v4, v6] {
        for stamps in [None, Some((0x1122_3344, 0x5566_7788))] {
            for payload in [0usize, 1, 64, 1448] {
                let mut opts = Summary::absent();
                if let Some((value, echo)) = stamps {
                    opts.timestamps = Some(Timestamps { value, echo });
                }
                let out = Outgoing {
                    source_port: 4000,
                    destination_port: 80,
                    sequence: 0x0102_0304,
                    acknowledgment: 0x0a0b_0c0d,
                    flags: 0x18,
                    window: 32768,
                    urgent: 0,
                    options: opts,
                };
                let hlen = if stamps.is_some() { 32 } else { 20 };
                let mut a = vec![0xa5u8; hlen];
                let mut b = vec![0x5au8; hlen];
                let s_a = begin(&net, &out, &[], &mut a, payload).unwrap();
                let base_sum = pseudo_const(&net) + u64::from(4000u16) + u64::from(80u16);
                let s_b = begin_established(
                    base_sum,
                    max_segment_len(&net),
                    4000,
                    80,
                    0x0102_0304,
                    0x0a0b_0c0d,
                    0x18,
                    32768,
                    stamps,
                    &mut b,
                    payload,
                )
                .unwrap();
                assert_eq!(a, b);
                assert_eq!(s_a.value(), s_b.value());
                seal(&mut a, &s_a);
                seal(&mut b, &s_b);
                assert_eq!(a, b);
            }
        }
    }
}
