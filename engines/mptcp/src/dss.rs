//! Data sequence numbers and checksums from RFC 8684 section 3.3.1.

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
use fictionet_proto_mptcp::mptcp::{Mapping, Sequence};

#[inline]
fn promote(reference: u128, raw: u128, modulus: u128) -> u128 {
    let half = modulus / 2;
    let base = reference - (reference % modulus) + raw;
    if base + half < reference {
        return base + modulus;
    }
    if reference + half < base {
        return base.saturating_sub(modulus);
    }
    base
}

#[inline]
fn resolve_width(idsn: u64, reference: u64, raw: u64, modulus: u128) -> u128 {
    let initial = idsn as u128;
    let reference = initial + reference as u128;
    promote(reference, raw as u128, modulus).saturating_sub(initial)
}

/// Lifts a wire DSN to the nearest epoch at a connection-relative offset.
///
/// The reference is measured from the endpoint's key-derived IDSN. At
/// exactly half a cycle, the candidate in the reference's epoch wins.
/// The result can lie beyond the largest 64-bit offset after promotion.
#[inline]
pub fn resolve(idsn: u64, reference: u64, field: Sequence) -> u128 {
    match field {
        Sequence::Short(raw) => resolve_width(idsn, reference, raw as u64, 4294967296),
        Sequence::Long(raw) => resolve_width(idsn, reference, raw, 18446744073709551616),
    }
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

/// Lifts a decoded mapping and checks its optional checksum.
///
/// `payload` is the complete TCP data covered by the declaration, assembled
/// in mapping order. The wire length includes DATA_FIN when present, while
/// the data slice excludes it. The caller applies the negotiated policy to
/// a missing checksum, represented by `None`.
#[inline]
pub fn check_mapping(
    idsn: u64,
    reference: u64,
    mapping: &Mapping,
    payload: &[u8],
) -> (u128, Option<bool>) {
    let offset = resolve(idsn, reference, mapping.data_sequence_number);
    let field = match mapping.checksum {
        Some(field) => field,
        None => return (offset, None),
    };
    let valid = checksum_valid(
        idsn.wrapping_add(offset as u64),
        mapping.subflow_sequence_number,
        mapping.data_level_length,
        payload,
        field,
    );
    (offset, Some(valid))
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
        assert_eq!(
            check_mapping(u64::MAX, 3, &mapping, &payload),
            (4, Some(true))
        );
        assert_eq!(
            check_mapping(u64::MAX, 3, &mapping, &[0xab, 0xcd, 0xf0]),
            (4, Some(false))
        );
        mapping.checksum = None;
        assert_eq!(check_mapping(u64::MAX, 3, &mapping, &payload), (4, None));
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
