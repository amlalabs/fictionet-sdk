//! DNS octet comparison, independent of hostname syntax and wire decoding.

/// Fold ASCII uppercase letters for comparison, preserving all other octets.
pub fn fold_case(byte: u8) -> u8 {
    if byte < b'A' {
        return byte;
    }
    if byte > b'Z' {
        return byte;
    }
    byte + 32
}

/// Compare octet strings without ASCII case, without changing stored spelling.
pub fn case_equal(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut position = 0;
    while position < left.len() {
        if fold_case(left[position]) != fold_case(right[position]) {
            return false;
        }
        position += 1;
    }
    true
}

/// Check an ordinary non-root DNS label's octet length; content is unrestricted.
pub fn label_valid(label: &[u8]) -> bool {
    if label.is_empty() {
        return false;
    }
    label.len() <= 63
}

/// An ordinary DNS label borrowed from its owner's bytes, before validation.
pub struct Label<'a> {
    pub octets: &'a [u8],
}

/// Access a label without coupling traversal to its owner's storage.
pub trait LabelBytes {
    /// The complete label, including malformed or oversized labels.
    fn bytes(&self) -> &[u8];
}

impl LabelBytes for Label<'_> {
    fn bytes(&self) -> &[u8] {
        self.octets
    }
}

/// Check DNS label lengths and the expanded wire length, with an implicit root.
pub fn name_valid<L: LabelBytes>(labels: &[L]) -> bool {
    let mut position = 0;
    let mut size = 1;
    while position < labels.len() {
        let label = labels[position].bytes();
        if !label_valid(label) {
            return false;
        }
        let length = label.len();
        if length >= 255 - size {
            return false;
        }
        size += length + 1;
        position += 1;
    }
    true
}

/// Compare corresponding DNS labels without losing their boundaries.
pub fn same_name<L: LabelBytes>(left: &[L], right: &[L]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut position = 0;
    while position < left.len() {
        if !case_equal(left[position].bytes(), right[position].bytes()) {
            return false;
        }
        position += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::{Label, case_equal, fold_case, label_valid, name_valid, same_name};

    #[test]
    fn folding_covers_every_octet() {
        for byte in 0..=255u8 {
            assert_eq!(fold_case(byte), byte.to_ascii_lowercase());
        }
    }

    #[test]
    fn comparison_preserves_nonletters_and_length() {
        assert!(case_equal(b"WWW.Example.Com", b"www.example.com"));
        assert!(case_equal(b"", b""));
        assert!(case_equal(&[0, 128, 255, b'A'], &[0, 128, 255, b'a']));
        assert!(!case_equal(&[221], &[253]));
        assert!(!case_equal(b"example", b"example."));
        assert!(!case_equal(b"a", b"b"));
    }

    #[test]
    fn dns_labels_have_no_character_restriction() {
        assert!(!label_valid(b""));
        assert!(label_valid(&[0, b'.', 255]));
        assert!(label_valid(&[255; 63]));
        assert!(!label_valid(&[b'a'; 64]));
    }

    #[test]
    fn names_keep_label_boundaries_and_wire_limits() {
        assert!(name_valid::<Label<'_>>(&[]));
        assert!(!name_valid(&[Label { octets: b"" }]));
        assert!(name_valid(&[
            Label { octets: &[0; 63] },
            Label { octets: &[255; 63] },
            Label {
                octets: &[b'.'; 63]
            },
            Label {
                octets: &[b'a'; 61]
            },
        ]));
        assert!(!name_valid(&[
            Label { octets: &[0; 63] },
            Label { octets: &[255; 63] },
            Label {
                octets: &[b'.'; 63]
            },
            Label {
                octets: &[b'a'; 62]
            },
        ]));
        assert!(same_name(
            &[Label { octets: b"WWW" }, Label { octets: b"Example" }],
            &[Label { octets: b"www" }, Label { octets: b"EXAMPLE" }],
        ));
        assert!(!same_name(
            &[Label { octets: b"a.b" }],
            &[Label { octets: b"a" }, Label { octets: b"b" }],
        ));
    }

    #[test]
    fn raw_names_retain_invalid_labels_and_stop_at_the_wire_limit() {
        let labels: [Label<'_>; 128] = core::array::from_fn(|_| Label { octets: b"a" });
        assert!(name_valid(&labels[..127]));
        assert!(!name_valid(&labels));
        assert!(!name_valid(&[Label { octets: &[0; 64] }]));
        assert!(!same_name::<Label<'_>>(&[], &[Label { octets: b"" }]));
        assert!(same_name(
            &[Label { octets: b"" }, Label { octets: &[0, 255] }],
            &[Label { octets: b"" }, Label { octets: &[0, 255] }],
        ));
    }
}
