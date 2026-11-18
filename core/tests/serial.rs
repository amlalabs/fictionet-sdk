//! Serial number arithmetic: the DNS, transport and QUIC boundaries, round
//! trips in small spaces, and refused widths and values.

use fictionet_core::serial::{self, Comparison};

#[test]
fn dns_and_transport_boundaries() {
    assert_eq!(serial::add::<32>(u64::from(u32::MAX), 1), Some(0));
    assert_eq!(serial::add::<32>(0, (1 << 31) - 1), Some((1 << 31) - 1));
    assert_eq!(serial::add::<32>(0, 1 << 31), None);
    assert_eq!(
        serial::wrap_add::<64>(u64::MAX, u64::MAX),
        Some(u64::MAX - 1)
    );
    assert_eq!(
        serial::wrap_add::<32>(u64::from(u32::MAX), u64::MAX),
        Some(u64::from(u32::MAX) - 1)
    );
    assert_eq!(serial::distance::<64>(u64::MAX, 1), Some(2));
    assert_eq!(serial::signed_distance::<64>(0, u64::MAX), Some(-1));
    assert_eq!(serial::signed_distance::<64>(u64::MAX, 0), Some(1));
    assert_eq!(serial::signed_distance::<64>(0, 1 << 63), None);
    assert!(matches!(
        serial::compare::<32>(u64::from(u32::MAX), 0),
        Some(Comparison::Less)
    ));
    assert!(matches!(
        serial::compare::<64>(0, 1 << 63),
        Some(Comparison::Undefined)
    ));
    assert!(serial::in_window::<32>(u64::from(u32::MAX), 3, 1));
    assert!(!serial::in_window::<32>(u64::from(u32::MAX), 2, 1));
    assert!(!serial::in_window::<32>(1, 0, 1));
    assert!(serial::in_window::<32>(1, 1 << 32, 0));
    assert!(!serial::in_window::<32>(1, (1 << 32) + 1, 0));
}

#[test]
fn small_space_round_trips() {
    for a in 0..256 {
        for b in 0..256 {
            let offset = serial::distance::<8>(a, b).unwrap();
            assert_eq!(serial::wrap_add::<8>(a, offset), Some(b));
            let opposite = serial::signed_distance::<8>(b, a);
            match serial::compare::<8>(a, b).unwrap() {
                Comparison::Less => assert!(opposite.unwrap() < 0),
                Comparison::Equal => assert_eq!(opposite, Some(0)),
                Comparison::Greater => assert!(opposite.unwrap() > 0),
                Comparison::Undefined => {
                    assert_eq!(opposite, None);
                    assert_eq!(offset, 128);
                }
            }
        }
    }
}

fn invalid_width<const BITS: u32>() {
    assert_eq!(serial::wrap_add::<BITS>(u64::MAX, u64::MAX), None);
    assert_eq!(serial::add::<BITS>(0, 0), None);
    assert_eq!(serial::distance::<BITS>(0, 0), None);
    assert!(serial::compare::<BITS>(0, 0).is_none());
    assert_eq!(serial::signed_distance::<BITS>(0, 0), None);
    assert!(!serial::in_window::<BITS>(0, 1, 0));
}

#[test]
fn malformed_serial_representations() {
    invalid_width::<0>();
    invalid_width::<65>();
    invalid_width::<{ u32::MAX }>();
    assert_eq!(serial::wrap_add::<8>(256, 1), None);
    assert_eq!(serial::add::<8>(256, 1), None);
    assert_eq!(serial::distance::<8>(256, 0), None);
    assert_eq!(serial::distance::<8>(0, 256), None);
    assert!(serial::compare::<8>(0, 256).is_none());
    assert_eq!(serial::signed_distance::<8>(0, 256), None);
    assert!(!serial::in_window::<8>(0, 1, 256));
}

#[test]
fn quic_examples_ties_and_edges() {
    assert_eq!(
        serial::quic_decode(Some(0xa82f_30ea), 2, 0x9b32),
        Some(0xa82f_9b32)
    );
    assert_eq!(serial::quic_truncate(0x00ac_5c02, 2), Some(0x5c02));
    assert_eq!(serial::quic_decode(None, 1, 0), Some(0));
    assert_eq!(serial::quic_decode(None, 1, 255), Some(255));
    assert_eq!(serial::quic_decode(Some(127), 1, 0), Some(256));
    assert_eq!(serial::quic_decode(Some(511), 1, 255), Some(511));
    assert_eq!(serial::quic_decode(Some(255), 1, 255), Some(255));
    let limit = 1 << 62;
    assert_eq!(serial::quic_decode(Some(limit - 1), 1, 0), None);
    assert_eq!(
        serial::quic_decode(Some(limit - 1), 1, 255),
        Some(limit - 1)
    );
    assert_eq!(
        serial::quic_decode(Some(limit - 2), 1, 0),
        Some(limit - 256)
    );
    assert_eq!(serial::quic_decode(Some(limit), 1, 0), None);
    assert_eq!(serial::quic_decode(Some(u64::MAX), 1, 0), None);
    assert_eq!(serial::quic_truncate(limit, 1), None);
    for octets in [0, 5, u64::MAX] {
        assert_eq!(serial::quic_truncate(0, octets), None);
        assert_eq!(serial::quic_decode(None, octets, 0), None);
    }
    for octets in 1..=4 {
        assert_eq!(serial::quic_decode(None, octets, 1 << (8 * octets)), None);
        assert_eq!(
            serial::quic_truncate(limit - 1, octets),
            Some((1 << (8 * octets)) - 1)
        );
    }
}
