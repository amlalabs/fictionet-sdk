//! Data sequence numbers and checksums from RFC 8684 section 3.3.1.

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
use fictionet_proto_mptcp::mptcp::{Mapping, Sequence};

#[inline]
fn relative(origin: u128, candidate: u128) -> Option<u128> {
    if candidate < origin {
        return None;
    }
    Some(candidate - origin)
}

#[inline]
fn resolve_width(idsn: u64, reference: u64, raw: u64, modulus: u128) -> Option<u128> {
    let initial = idsn as u128;
    let reference = initial + reference as u128;
    let half = modulus / 2;
    let base = reference - reference % modulus + raw as u128;
    if base + half < reference {
        return relative(initial, base + modulus);
    }
    if reference + half < base {
        return relative(initial + modulus, base);
    }
    relative(initial, base)
}

/// Lifts a wire DSN to the nearest epoch at a connection-relative offset.
///
/// The reference is measured from the endpoint's key-derived IDSN. At
/// exactly half a cycle, the candidate in the reference's epoch wins.
/// The result can lie beyond the largest 64-bit offset after promotion.
/// A candidate before the IDSN returns `None`.
#[inline]
pub fn resolve_checked(idsn: u64, reference: u64, field: Sequence) -> Option<u128> {
    match field {
        Sequence::Short(raw) => resolve_width(idsn, reference, raw as u64, 4294967296),
        Sequence::Long(raw) => resolve_width(idsn, reference, raw, 18446744073709551616),
    }
}

/// Lifts a DSN with the engine model's zero floor.
///
/// Use [`resolve_checked`] to distinguish a pre-origin field from the IDSN.
#[inline]
pub fn resolve(idsn: u64, reference: u64, field: Sequence) -> u128 {
    resolve_checked(idsn, reference, field).unwrap_or(0)
}

#[inline]
fn add_word(sum: &mut Internet, word: u16) {
    let [high, low] = word.to_be_bytes();
    sum.byte(high);
    sum.byte(low);
}

/// Computes a DSS mapping checksum over the fixed pseudo-header and payload.
///
/// The full 64-bit wire DSN is required even for a short mapping field.
/// The length is the wire Data-Level Length, including any DATA_FIN octet.
/// The payload contains only the covered TCP data.
#[inline]
pub fn checksum(dsn: u64, ssn: u32, length: u16, payload: &[u8]) -> u16 {
    let mut sum = Internet::new();
    add_word(&mut sum, (dsn >> 48) as u16);
    add_word(&mut sum, (dsn >> 32) as u16);
    add_word(&mut sum, (dsn >> 16) as u16);
    add_word(&mut sum, dsn as u16);
    add_word(&mut sum, (ssn >> 16) as u16);
    add_word(&mut sum, ssn as u16);
    add_word(&mut sum, length);
    add_word(&mut sum, 0);
    sum.run(payload);
    let value = sum.value();
    if value == 0 {
        return u16::MAX;
    }
    value
}

/// Checks a mapping checksum, accepting both one's-complement zero values.
#[inline]
pub fn checksum_valid(dsn: u64, ssn: u32, length: u16, payload: &[u8], value: u16) -> bool {
    let expected = checksum(dsn, ssn, length, payload);
    if expected == value {
        return true;
    }
    expected == u16::MAX && value == 0
}

/// Result of lifting a decoded mapping and checking its DSS checksum.
pub enum CheckedMapping {
    /// The lifted sequence precedes the connection's IDSN.
    BeforeOrigin,
    /// Checksum presence disagrees with MP_CAPABLE negotiation.
    ChecksumPresence,
    /// The checksum field is invalid for this mapping.
    ChecksumInvalid,
    /// The mapping has the indicated connection-relative DSN.
    Valid(u128),
}

/// Lifts a decoded mapping and validates the negotiated checksum field.
///
/// For a finite mapping, `payload` is all covered TCP data in mapping
/// order, excluding DATA_FIN. An infinite mapping uses a literal zero
/// checksum when negotiated and does not read `payload`.
#[inline]
pub fn check_mapping(
    idsn: u64,
    reference: u64,
    mapping: &Mapping,
    payload: &[u8],
    checksum_negotiated: bool,
) -> CheckedMapping {
    if mapping.checksum.is_some() != checksum_negotiated {
        return CheckedMapping::ChecksumPresence;
    }
    let offset = match resolve_checked(idsn, reference, mapping.data_sequence_number) {
        Some(offset) => offset,
        None => return CheckedMapping::BeforeOrigin,
    };
    let Some(field) = mapping.checksum else {
        return CheckedMapping::Valid(offset);
    };
    if mapping.data_level_length == 0 {
        if field == 0 {
            return CheckedMapping::Valid(offset);
        }
        return CheckedMapping::ChecksumInvalid;
    }
    if checksum_valid(
        idsn.wrapping_add(offset as u64),
        mapping.subflow_sequence_number,
        mapping.data_level_length,
        payload,
        field,
    ) {
        return CheckedMapping::Valid(offset);
    }
    CheckedMapping::ChecksumInvalid
}

/// A finite DSS declaration with lifted, connection-relative coordinates.
#[derive(Clone, Copy)]
pub struct Declaration {
    pub dsn: u128,
    pub ssn: u128,
    pub path: u64,
    pub data_level_length: u16,
    pub checksum: Option<u16>,
    pub data_fin: bool,
    pub wide: bool,
}

impl Declaration {
    #[inline]
    fn data_length(&self) -> u128 {
        if self.data_fin {
            return self.data_level_length.saturating_sub(1) as u128;
        }
        self.data_level_length as u128
    }

    /// Checks immutable subflow bindings as specified by RFC 8684 §3.3.1.
    ///
    /// For intersecting ranges on the same subflow, the DSNs need only
    /// agree at the first shared byte. The DATA_FIN octet occupies no
    /// subflow sequence space.
    #[inline]
    pub fn compatible(&self, other: &Self) -> bool {
        if self.path != other.path {
            return true;
        }
        if self.data_length() == 0 {
            return true;
        }
        if other.data_length() == 0 {
            return true;
        }
        if self.ssn <= other.ssn {
            return self.compatible_later(other);
        }
        other.compatible_later(self)
    }

    #[inline]
    fn compatible_later(&self, later: &Self) -> bool {
        let distance = later.ssn - self.ssn;
        if distance >= self.data_length() {
            return true;
        }
        if later.dsn < self.dsn {
            return false;
        }
        later.dsn - self.dsn == distance
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_dsn_lifts_across_wrap_with_reordering() {
        let idsn = 0x0123_4567_ffff_fff0;
        assert_eq!(resolve(idsn, 15, Sequence::Short(0x0000_0003)), 19);
        assert_eq!(resolve(idsn, 19, Sequence::Short(0xffff_ffff)), 15);
    }

    #[test]
    fn antipodal_fields_keep_the_reference_epoch() {
        assert_eq!(resolve(0, 0, Sequence::Short(1 << 31)), 1 << 31);
        assert_eq!(resolve(0, 1 << 31, Sequence::Short(0)), 0);
        assert_eq!(resolve(0, 0, Sequence::Long(1 << 63)), 1 << 63);
        assert_eq!(resolve(0, 1 << 63, Sequence::Long(0)), 0);
    }

    #[test]
    fn long_dsn_promotes_past_the_machine_word() {
        assert_eq!(resolve(u64::MAX, 1, Sequence::Long(0)), 1);
        assert_eq!(resolve(0, u64::MAX, Sequence::Long(0)), 1 << 64);
        assert_eq!(resolve(1, 0, Sequence::Long(0)), 0);
    }

    #[test]
    fn checksum_covers_the_full_dsn_and_odd_data_with_data_fin() {
        let dsn = 0x0123_4568_0000_0003;
        let ssn = 1;
        let data = [0xcd, 0xef, 0x12];
        let expected = 0xd97c;
        assert_eq!(checksum(dsn, ssn, 4, &data), expected);
        assert!(checksum_valid(dsn, ssn, 4, &data, expected));
        assert!(!checksum_valid(dsn, ssn, 3, &data, expected));
        assert!(!checksum_valid(dsn, ssn, 4, &[0xcd, 0xef, 0x13], expected));
    }

    #[test]
    fn checksum_writes_all_ones_and_accepts_both_zero_encodings() {
        assert_eq!(checksum(0, 0, 2, &[0xff, 0xfd]), u16::MAX);
        assert!(checksum_valid(0, 0, 2, &[0xff, 0xfd], 0));
        assert!(checksum_valid(0, 0, 2, &[0xff, 0xfd], u16::MAX));
        assert!(!checksum_valid(0, 0, 2, &[0xff, 0xfd], 1));
    }

    #[test]
    fn mapping_uses_the_64_bit_wire_residue_after_wrap() {
        let payload = [0xab, 0xcd, 0xef];
        let mut mapping = Mapping {
            data_sequence_number: Sequence::Short(3),
            subflow_sequence_number: 1,
            data_level_length: 4,
            checksum: Some(checksum(3, 1, 4, &payload)),
        };
        assert!(matches!(
            check_mapping(u64::MAX, 3, &mapping, &payload, true),
            CheckedMapping::Valid(4)
        ));
        assert!(matches!(
            check_mapping(u64::MAX, 3, &mapping, &[0xab, 0xcd, 0xf0], true),
            CheckedMapping::ChecksumInvalid
        ));
        mapping.checksum = None;
        assert!(matches!(
            check_mapping(u64::MAX, 3, &mapping, &payload, false),
            CheckedMapping::Valid(4)
        ));
    }

    #[test]
    fn mapping_before_origin_is_distinct_from_the_origin() {
        for field in [
            Sequence::Long(0),
            Sequence::Short(0),
            Sequence::Short(u32::MAX),
        ] {
            let mapping = Mapping {
                data_sequence_number: field,
                subflow_sequence_number: 0,
                data_level_length: 1,
                checksum: Some(checksum(1, 0, 1, &[])),
            };
            assert!(matches!(
                check_mapping(1, 0, &mapping, &[], true),
                CheckedMapping::BeforeOrigin
            ));
        }
        assert_eq!(resolve_checked(1, 0, Sequence::Long(1)), Some(0));
    }

    #[test]
    fn infinite_mapping_requires_a_literal_zero_when_negotiated() {
        let mut mapping = Mapping {
            data_sequence_number: Sequence::Long(1),
            subflow_sequence_number: 1,
            data_level_length: 0,
            checksum: Some(0),
        };
        assert!(matches!(
            check_mapping(1, 0, &mapping, &[9, 8, 7], true),
            CheckedMapping::Valid(0)
        ));
        assert!(matches!(
            check_mapping(1, 0, &mapping, &[], false),
            CheckedMapping::ChecksumPresence
        ));
        mapping.checksum = Some(checksum(1, 1, 0, &[]));
        assert!(matches!(
            check_mapping(1, 0, &mapping, &[], true),
            CheckedMapping::ChecksumInvalid
        ));
        mapping.checksum = None;
        assert!(matches!(
            check_mapping(1, 0, &mapping, &[], true),
            CheckedMapping::ChecksumPresence
        ));
        assert!(matches!(
            check_mapping(1, 0, &mapping, &[], false),
            CheckedMapping::Valid(0)
        ));
    }

    #[test]
    fn mapping_overlap_checks_immutable_bytes_without_forming_endpoints() {
        let first = Declaration {
            dsn: u128::MAX - 1,
            ssn: u128::MAX - 1,
            path: 5,
            data_level_length: 1460,
            checksum: None,
            data_fin: false,
            wide: true,
        };
        let mut later = Declaration {
            ssn: u128::MAX,
            dsn: u128::MAX,
            data_level_length: 2,
            data_fin: true,
            ..first
        };
        assert!(first.compatible(&later));
        assert!(later.compatible(&first));
        later.dsn -= 1;
        assert!(!first.compatible(&later));
        assert!(!later.compatible(&first));

        later.path += 1;
        assert!(first.compatible(&later));
        later.path = first.path;
        later.data_level_length = 1;
        assert!(first.compatible(&later));

        later.data_level_length = 2;
        let one_byte = Declaration {
            data_level_length: 2,
            data_fin: true,
            ..first
        };
        assert!(one_byte.compatible(&later));
    }
}
