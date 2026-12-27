//! Data sequence mappings (RFC 8684 §3.3.1 to §3.3.3) against oracles from
//! the RFC text, and the DSS scenarios of the Linux packetdrill suite and of
//! the checksum and fail tests in mptcp_join.sh.

use crate::support;

use fictionet_engine_mptcp::dss::{
    CheckedMapping, ChecksumMode, Declaration, SegmentRange, check_mapping, checksum,
    checksum_valid, resolve_checked, standalone_fin,
};
use fictionet_proto_mptcp::mptcp::{Dss, Mapping, MptcpOption, Sequence};
use support::{Rng, emit, ones_sum, parse, pseudo_header, rfc_checksum, rfc_checksum_accepts};

/// §3.3.1 "the standard TCP checksum ... over the data covered by this
/// mapping, along with a pseudo-header": what the engine writes is a value
/// the standard sender writes (zero, not all ones, for an all-ones sum),
/// and the engine accepts exactly the values a
/// standard receiver accepts. Linux writes the same folded complement.
#[test]
fn checksum_agrees_with_the_standard_tcp_checksum() {
    let mut rng = Rng::new(10);
    for round in 0..400 {
        let len = rng.below(3000) as usize;
        let mut payload = rng.bytes(len);
        let dsn = rng.next();
        let ssn = rng.next() as u32;
        let fin = rng.flip();
        let dll = (len + usize::from(fin)).max(1) as u16;
        if round % 4 == 0 && !payload.is_empty() {
            // Make the covered sum all ones, where zero and all ones are
            // both valid checksum fields.
            let last = payload.len() - 1;
            payload[last] = 0;
            let without = ones_sum(&[&pseudo_header(dsn, ssn, dll), &payload]);
            if payload.len().is_multiple_of(2) && without != 0xffff {
                let word = !without;
                if word >> 8 == 0 {
                    payload[last] = word as u8;
                }
            }
        }
        let written = checksum(dsn, ssn, dll, &payload);
        assert_eq!(written, rfc_checksum(dsn, ssn, dll, &payload));
        assert!(rfc_checksum_accepts(dsn, ssn, dll, &payload, written));
        let mut values: Vec<u16> = (0..64).map(|_| rng.next() as u16).collect();
        values.extend([0, u16::MAX, written, written ^ 1, !written]);
        if round < 4 {
            values = (0..=u16::MAX).collect();
        }
        for value in values {
            assert_eq!(
                checksum_valid(dsn, ssn, dll, &payload, value),
                rfc_checksum_accepts(dsn, ssn, dll, &payload, value),
                "dsn {dsn:#x} ssn {ssn} dll {dll} value {value:#06x}"
            );
        }
    }
}

/// The sum is over the 64-bit DSN "irrespective of what length is used in
/// the DSS option itself" (§3.3.1). A 32-bit mapping checks against the
/// promoted DSN, so the same bytes with another upper half fail.
#[test]
fn short_mapping_checksum_covers_the_promoted_dsn() {
    let mut rng = Rng::new(11);
    for _ in 0..500 {
        let idsn = rng.next();
        let offset = rng.range(1, 1 << 40);
        let dsn = idsn.wrapping_add(offset);
        let payload = rng.bytes_in(1, 1460);
        let ssn = rng.range(1, u64::from(u32::MAX)) as u32;
        let dll = payload.len() as u16;
        let field = checksum(dsn, ssn, dll, &payload);
        let mapping = Mapping {
            data_sequence_number: Sequence::Short(dsn as u32),
            subflow_sequence_number: ssn,
            data_level_length: dll,
            checksum: Some(field),
        };
        let reference = offset.saturating_sub(rng.below(1 << 20));
        assert!(matches!(
            check_mapping(idsn, reference, &mapping, &payload, true),
            CheckedMapping::Valid(at) if at == u128::from(offset)
        ));
        // The same field over the DSN one 32-bit epoch away is another sum.
        let other = dsn ^ (1 << 32);
        if !rfc_checksum_accepts(other, ssn, dll, &payload, field) {
            let wrong = Mapping {
                checksum: Some(field),
                ..mapping
            };
            assert!(matches!(
                check_mapping(
                    idsn,
                    reference.wrapping_add(1 << 32),
                    &wrong,
                    &payload,
                    true
                ),
                CheckedMapping::ChecksumInvalid
            ));
        }
    }
}

/// mptcp_join.sh fail_tests: a middlebox inverts one payload octet and fixes
/// the TCP checksum. With checksums negotiated, the receiver's DSS checksum
/// catches it and the mapping fails (§3.3.1, §3.7).
#[test]
fn middlebox_inverting_one_octet_fails_the_mapping() {
    let mut rng = Rng::new(12);
    for _ in 0..40 {
        let idsn = rng.next();
        let offset = rng.range(1, 1 << 30);
        let payload = rng.bytes_in(150, 1460);
        let ssn = rng.range(1, 1 << 30) as u32;
        let mapping = Mapping {
            data_sequence_number: Sequence::Long(idsn.wrapping_add(offset)),
            subflow_sequence_number: ssn,
            data_level_length: payload.len() as u16,
            checksum: Some(checksum(
                idsn.wrapping_add(offset),
                ssn,
                payload.len() as u16,
                &payload,
            )),
        };
        assert!(matches!(
            check_mapping(idsn, offset, &mapping, &payload, true),
            CheckedMapping::Valid(_)
        ));
        for at in 0..payload.len() {
            let mut mangled = payload.clone();
            mangled[at] = !mangled[at];
            assert!(
                matches!(
                    check_mapping(idsn, offset, &mapping, &mangled, true),
                    CheckedMapping::ChecksumInvalid
                ),
                "inverted octet {at} passed"
            );
        }
    }
}

/// §3.3: "If a checksum is present but its use had not been negotiated ...
/// the receiver MUST close the subflow with a RST", and the same when it is
/// absent but negotiated. mptcp_join.sh checksum_tests run all four
/// combinations of the two hosts' settings.
#[test]
fn checksum_presence_must_match_the_negotiation() {
    let payload = [1, 2, 3];
    let with = Mapping {
        data_sequence_number: Sequence::Long(10),
        subflow_sequence_number: 1,
        data_level_length: 3,
        checksum: Some(checksum(10, 1, 3, &payload)),
    };
    let without = Mapping {
        checksum: None,
        ..with
    };
    assert!(matches!(
        check_mapping(9, 1, &with, &payload, true),
        CheckedMapping::Valid(1)
    ));
    assert!(matches!(
        check_mapping(9, 1, &without, &payload, false),
        CheckedMapping::Valid(1)
    ));
    assert!(matches!(
        check_mapping(9, 1, &with, &payload, false),
        CheckedMapping::ChecksumPresence
    ));
    assert!(matches!(
        check_mapping(9, 1, &without, &payload, true),
        CheckedMapping::ChecksumPresence
    ));
}

/// §3.3.1: an infinite mapping has Data-Level Length 0 and "the checksum,
/// in such a case, will also be set to 0".
#[test]
fn infinite_mapping_with_a_zero_checksum_is_valid() {
    let mut rng = Rng::new(13);
    for _ in 0..200 {
        let idsn = rng.next();
        let offset = rng.range(1, 1 << 40);
        let mapping = Mapping {
            data_sequence_number: Sequence::Long(idsn.wrapping_add(offset)),
            subflow_sequence_number: rng.next() as u32,
            data_level_length: 0,
            checksum: Some(0),
        };
        let payload = rng.bytes(100);
        assert!(matches!(
            check_mapping(idsn, offset, &mapping, &payload, true),
            CheckedMapping::Valid(at) if at == u128::from(offset)
        ));
    }
}

/// §3.3.1: 32-bit DSNs are promoted "by incrementing the upper 32 bits ...
/// each time the lower 32 bits wrap", with a sanity check so that
/// out-of-order packets do not trigger a wrap. The oracle takes the nearest
/// value with the given low bits. At exactly half a cycle the RFC does not
/// say which way (RFC 1982 §3.2 leaves it undefined), so either neighbour is
/// accepted there.
#[test]
fn dsn_promotion_takes_the_nearest_value() {
    let mut rng = Rng::new(14);
    for round in 0..200_000u32 {
        let idsn = if round % 3 == 0 {
            u64::MAX - rng.below(1 << 34)
        } else {
            rng.next()
        };
        let reference = match round % 4 {
            0 => rng.below(1 << 34),
            1 => u64::MAX - rng.below(1 << 34),
            _ => rng.next(),
        };
        let long = round % 5 == 0;
        let (raw, field, modulus) = if long {
            let raw = rng.next();
            (i128::from(raw), Sequence::Long(raw), 1i128 << 64)
        } else {
            let raw = if round % 7 == 0 {
                // Right at the antipode of the reference.
                (idsn.wrapping_add(reference) as u32).wrapping_add(1 << 31)
            } else {
                rng.next() as u32
            };
            (i128::from(raw), Sequence::Short(raw), 1i128 << 32)
        };
        // The candidates are every value with these low bits, in signed
        // arithmetic: the nearest one may lie before the IDSN, and then the
        // field names no octet of this connection (None).
        let absolute = i128::from(idsn) + i128::from(reference);
        let base = absolute - absolute.rem_euclid(modulus) + raw;
        let candidates = [base - modulus, base, base + modulus];
        let distance = |c: i128| c.abs_diff(absolute);
        let best = candidates.iter().map(|&c| distance(c)).min().unwrap();
        let allowed: Vec<Option<u128>> = candidates
            .iter()
            .filter(|&&c| distance(c) == best)
            .map(|&c| u128::try_from(c - i128::from(idsn)).ok())
            .collect();
        let got = resolve_checked(idsn, reference, field);
        assert!(
            allowed.contains(&got),
            "idsn {idsn:#x} reference {reference:#x} field {field:?}: got {got:?}, nearest {allowed:?}"
        );
    }
}

/// The same rule from the sender's side: a DSN within half a cycle of the
/// receiver's reference, early or late, lifts back to itself.
#[test]
fn reordered_and_retransmitted_dsns_lift_to_themselves() {
    let mut rng = Rng::new(15);
    for _ in 0..200_000 {
        let idsn = rng.next();
        let reference = rng.range(1 << 32, u64::MAX >> 1);
        let short_reach = (1u64 << 31) - 1;
        let actual = reference - short_reach + rng.below(2 * short_reach + 1);
        let wire = idsn.wrapping_add(actual);
        assert_eq!(
            resolve_checked(idsn, reference, Sequence::Short(wire as u32)),
            Some(u128::from(actual))
        );
        assert_eq!(
            resolve_checked(idsn, reference, Sequence::Long(wire)),
            Some(u128::from(actual))
        );
    }
}

fn declaration(dsn: u128, ssn: u128, dll: u16, data_fin: bool) -> Declaration {
    Declaration {
        dsn,
        ssn,
        path: 0,
        data_level_length: dll,
        checksum: None,
        data_fin,
        wide: true,
    }
}

fn segment(first_ssn: u128, len_bytes: usize) -> SegmentRange {
    SegmentRange {
        first_ssn,
        len_bytes,
    }
}

/// dss_ssn_specified_server.pkt, dss_fin_rcv_data.pkt and mp_prio_server.pkt:
/// mappings on the segments that carry them, with relative values as the
/// scripts write them.
#[test]
fn packetdrill_mappings_fit_their_segments() {
    // > P. 1:1001(1000) <dss dack4=1 dsn8=1 ssn=1 dll=1000>
    assert!(declaration(1, 1, 1000, false).fits_segment(segment(1, 1000), 1));
    // > P. 1001:2001(1000) <dss dack4=1 dsn8=1001 ssn=1001 dll=1000>
    assert!(declaration(1001, 1001, 1000, false).fits_segment(segment(1001, 1000), 1001));
    // < . 2:1002(1000) <dss dack8=2 dsn8=2 ssn=2 dll=1001 nocs fin>
    assert!(declaration(2, 2, 1001, true).fits_segment(segment(2, 1000), 2));
    // > . 3001:3001(0) <dss dack8=11 dsn8=3001 ssn=0 dll=1 nocs fin>
    assert!(declaration(3001, 0, 1, true).fits_segment(segment(3001, 0), 0));
    // < P. 3:5(2) <dss dack8=1 dsn4=3 ssn=3 dll=2>
    assert!(declaration(3, 3, 2, false).fits_segment(segment(3, 2), 3));
}

/// §3.3.3: a DATA_FIN on a segment with no data has "a subflow sequence
/// number of 0, a Data-Level Length of 1", and its checksum "will only cover
/// the pseudo-header". The engine's standalone DATA_FIN is that option, it
/// decodes back, and it fits an empty segment at any TCP sequence number.
#[test]
fn standalone_data_fin_is_the_rfc_form() {
    let mut rng = Rng::new(16);
    for _ in 0..1000 {
        let idsn = rng.next();
        let offset = rng.range(1, 1 << 40);
        let dsn = idsn.wrapping_add(offset);
        let ack = Some(Sequence::Long(rng.next()));
        for mode in [ChecksumMode::Negotiated, ChecksumMode::Disabled] {
            let negotiated = matches!(mode, ChecksumMode::Negotiated);
            let fin = standalone_fin(dsn, ack, mode);
            let wire = emit(&MptcpOption::Dss(fin), &[]).unwrap();
            let Ok(MptcpOption::Dss(Dss {
                data_ack,
                mapping: Some(mapping),
                data_fin: true,
            })) = parse(&wire)
            else {
                panic!("{wire:02x?}");
            };
            assert_eq!(data_ack, ack);
            assert_eq!(mapping.subflow_sequence_number, 0);
            assert_eq!(mapping.data_level_length, 1);
            assert_eq!(mapping.checksum.is_some(), negotiated);
            if let Some(field) = mapping.checksum {
                assert!(rfc_checksum_accepts(dsn, 0, 1, &[], field));
            }
            assert!(matches!(
                check_mapping(idsn, offset, &mapping, &[], negotiated),
                CheckedMapping::Valid(at) if at == u128::from(offset)
            ));
            let tcp_ssn = rng.range(1, 1 << 40) as u128;
            let lifted = declaration(u128::from(offset), 0, 1, true);
            assert!(lifted.fits_segment(segment(tcp_ssn, 0), 0));
            // An empty segment with any other SSN, or a DATA_FIN with data
            // octets, is not the standalone form.
            assert!(!lifted.fits_segment(segment(tcp_ssn, 0), tcp_ssn as u32 | 1));
            assert!(
                !declaration(u128::from(offset), 0, 2, true).fits_segment(segment(tcp_ssn, 0), 0)
            );
        }
    }
}

/// §3.3.3: "a segment with a DSN value of 80 and a Data-Level Length of 11,
/// with DATA_FIN set, would map 10 octets from the subflow into data
/// sequence space 80-89". The DATA_FIN octet has no subflow octet.
#[test]
fn data_fin_octet_has_no_subflow_octet() {
    let ssn = 500u128;
    let fin = declaration(80, ssn, 11, true);
    assert!(fin.fits_segment(segment(ssn, 10), ssn as u32));
    assert!(fin.fits_segment(segment(ssn + 9, 1), ssn as u32 + 9));
    assert!(!fin.fits_segment(segment(ssn + 10, 1), ssn as u32 + 10));
    let data = declaration(80, ssn, 11, false);
    assert!(data.fits_segment(segment(ssn + 10, 1), ssn as u32 + 10));
}

/// §3.3.1: "The mapping provided by a Data Sequence Mapping MUST apply to
/// some or all of the subflow sequence space in the TCP segment that
/// carries the option." Some is enough: a mapping may start or end inside
/// the segment. (Linux refuses a mapping that starts after the segment's
/// first unread octet, validate_mapping in net/mptcp/subflow.c, "currently
/// unsupported", and resets the subflow; the RFC allows it.)
#[test]
fn mapping_applies_to_some_or_all_of_its_segment() {
    let mut rng = Rng::new(17);
    for _ in 0..100_000 {
        let start = u128::from(rng.next()) + (1 << 32);
        let len = rng.range(1, 1460) as usize;
        let dll = rng.range(1, 3000) as u16;
        let fin = rng.flip();
        let data = usize::from(dll) - usize::from(fin);
        let ssn = start - 2000 + u128::from(rng.below(4000));
        let mapped = declaration(1, ssn, dll, fin);
        let overlap = ssn < start + len as u128 && start < ssn + data as u128;
        assert_eq!(
            mapped.fits_segment(segment(start, len), start as u32),
            overlap,
            "mapping {ssn}+{data}, segment {start}+{len}"
        );
    }
}

/// §3.3.1: "A sender MUST NOT change this mapping after it has been
/// declared", while "the same data sequence number can be mapped to by
/// different subflows for retransmission". Declarations on one subflow are
/// compatible exactly when they bind every shared subflow octet to the same
/// data octet. A retransmission that coalesces two earlier mappings into one
/// segment keeps their bindings and is compatible (Linux accepts only an
/// identical replacement mapping and counts others as DSS mismatches).
#[test]
fn mappings_are_immutable_on_a_subflow() {
    let mut rng = Rng::new(18);
    for _ in 0..100_000 {
        let base_ssn = u128::from(rng.next());
        let base_dsn = u128::from(rng.next());
        let a_len = rng.range(1, 2000) as u16;
        let b_len = rng.range(1, 2000) as u16;
        let a_fin = rng.flip();
        let b_fin = rng.flip();
        let a_ssn = base_ssn;
        let b_ssn = base_ssn + u128::from(rng.below(3000));
        let shift = match rng.below(3) {
            0 => 0,
            1 => 1,
            _ => rng.below(5000) as u128,
        };
        let a_dsn = base_dsn;
        let b_dsn = base_dsn + (b_ssn - a_ssn) + shift;
        let mut a = declaration(a_dsn, a_ssn, a_len, a_fin);
        let b = declaration(b_dsn, b_ssn, b_len, b_fin);
        let a_data = u128::from(a_len) - u128::from(a_fin);
        let b_data = u128::from(b_len) - u128::from(b_fin);
        // A mapping of only a DATA_FIN covers no subflow octet.
        let shared = a_data > 0 && b_data > 0 && b_ssn < a_ssn + a_data && a_ssn < b_ssn + b_data;
        let same_binding = shift == 0;
        assert_eq!(a.compatible(&b), !shared || same_binding);
        assert_eq!(b.compatible(&a), !shared || same_binding);
        // Another subflow may map the same data anywhere.
        a.path = 1;
        assert!(a.compatible(&b));
    }
    // The coalesced retransmission: two 100-octet mappings, then one of 200.
    let first = declaration(1000, 1, 100, false);
    let second = declaration(1100, 101, 100, false);
    let both = declaration(1000, 1, 200, false);
    assert!(both.compatible(&first) && both.compatible(&second));
}

/// mpc_with_data_client.pkt: the first data rides an MP_CAPABLE whose data
/// parameters "are semantically equivalent to those in a DSS option"
/// (§3.1), at DSN IDSN + 1 and SSN 1. Its checksum is the DSS checksum over
/// that DSN.
#[test]
fn mp_capable_data_parameters_check_as_a_dss_mapping() {
    let mut rng = Rng::new(19);
    for _ in 0..200 {
        let idsn = rng.next();
        let payload = rng.bytes_in(1, 1460);
        let dll = payload.len() as u16;
        let first = idsn.wrapping_add(1);
        let mut field = 0;
        while !rfc_checksum_accepts(first, 1, dll, &payload, field) {
            field = field.wrapping_add(1);
        }
        for dsn in [Sequence::Long(first), Sequence::Short(first as u32)] {
            let mapping = Mapping {
                data_sequence_number: dsn,
                subflow_sequence_number: 1,
                data_level_length: dll,
                checksum: Some(field),
            };
            assert!(matches!(
                check_mapping(idsn, 1, &mapping, &payload, true),
                CheckedMapping::Valid(1)
            ));
        }
    }
}

/// A DSN that lifts to before the IDSN names no octet of this connection
/// (§3.3.1: the receiver knows the IDSN "and thus determine if any initial
/// connection-level packets are missing").
#[test]
fn dsn_before_the_idsn_is_refused() {
    let mut rng = Rng::new(20);
    for _ in 0..10_000 {
        let idsn = rng.range(1 << 33, u64::MAX - (1 << 33));
        let before = rng.range(1, 1 << 20);
        let reference = rng.below(1 << 20);
        let wire = idsn - before;
        let mapping = Mapping {
            data_sequence_number: Sequence::Long(wire),
            subflow_sequence_number: 1,
            data_level_length: 1,
            checksum: None,
        };
        assert!(matches!(
            check_mapping(idsn, reference, &mapping, &[0], false),
            CheckedMapping::BeforeOrigin
        ));
        assert_eq!(
            resolve_checked(idsn, reference, Sequence::Short(wire as u32)),
            None
        );
    }
}
