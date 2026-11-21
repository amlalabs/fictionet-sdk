//! Whole segments decoded and encoded, against etherparse's checksum and a
//! plain reading of RFC 9293 section 3.1.

use etherparse::{TcpHeader, TcpOptionElement};
use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up};
use fictionet_proto_tcp::codec::{Arrived, Codec, FromIp, Pair, Segment, Sent, ToIp};
use fictionet_proto_tcp::segment::{
    DecodeError, Network, Outgoing, Permitted, SackBlock, Summary, Timestamps, decode, encode,
    options,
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

struct List<T>(Vec<T>);

impl<T> Source<T> for List<T> {
    fn next(&mut self) -> Option<T> {
        if self.0.is_empty() {
            None
        } else {
            Some(self.0.remove(0))
        }
    }
}

type Test = Codec<Vec<u8>, u8, u16, Vec<u8>, u8, u16>;

const fn codec() -> Test {
    Codec::new(Pair {
        network: network(),
        local_port: 80,
        remote_port: 4000,
    })
}

#[test]
fn the_machine_passes_each_item_up_once() {
    let mut codec = codec();
    let good = written(&[], b"data");
    let mut bad = good.clone();
    bad[16] ^= 0x10;
    let mut inputs = List(vec![
        Up(FromIp::Segment {
            bytes: good,
            facts: 1,
        }),
        Up(FromIp::Segment {
            bytes: bad,
            facts: 2,
        }),
        Up(FromIp::Other(3)),
    ]);
    let mut seen = Vec::new();
    while inputs.0.len() + usize::from(Holds::<Up<Arrived<_, _, _>>>::holds(&codec)) > 0 {
        assert!(Room::<Up<FromIp<Vec<u8>, u8, u16>>>::room(&codec));
        assert_eq!(
            SM::<Up<FromIp<_, _, _>>>::step(&mut codec, Time(5), &mut inputs),
            Some(Time(5))
        );
        assert!(!Room::<Up<FromIp<Vec<u8>, u8, u16>>>::room(&codec));
        let Some(Up(item)) = Source::<Up<Arrived<_, _, _>>>::next(&mut codec) else {
            panic!("nothing up");
        };
        seen.push(item);
    }
    assert!(matches!(seen[0], Arrived::Segment { facts: 1, .. }));
    assert!(matches!(
        seen[1],
        Arrived::Malformed {
            facts: 2,
            error: DecodeError::BadChecksum,
            ..
        }
    ));
    assert!(matches!(seen[2], Arrived::Other(3)));
}

#[test]
fn the_machine_encodes_each_item_down_once() {
    let mut codec = codec();
    let mut sends = List(vec![
        Down(ToIp::Segment {
            segment: Segment {
                sequence: 5,
                acknowledgment: 6,
                flags: 0x10,
                window: 100,
                urgent: 0,
                options: Summary::absent(),
            },
            payload: b"reply".to_vec(),
            more: 9,
        }),
        Down(ToIp::Other(8)),
    ]);
    let _ = SM::<Down<ToIp<_, _, _>>>::step(&mut codec, Time(6), &mut sends);
    let Some(Down(Sent::Segment {
        header,
        payload,
        more: 9,
    })) = Source::<Down<Sent<_, _, _>>>::next(&mut codec)
    else {
        panic!("no segment down");
    };
    let mut bytes = header.bytes[..usize::from(header.len)].to_vec();
    bytes.extend_from_slice(&payload);
    let back = Network::V4 {
        source: u32::from_be_bytes(DESTINATION),
        destination: u32::from_be_bytes(SOURCE),
    };
    let decoded = decode(&back, &bytes).unwrap();
    assert_eq!(decoded.fields.source_port, 80);
    assert_eq!(decoded.fields.destination_port, 4000);
    let _ = SM::<Down<ToIp<_, _, _>>>::step(&mut codec, Time(6), &mut sends);
    assert!(matches!(
        Source::<Down<Sent<Vec<u8>, u8, u16>>>::next(&mut codec),
        Some(Down(Sent::Other(8)))
    ));
}
