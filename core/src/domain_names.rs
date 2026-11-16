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

#[cfg(test)]
mod tests {
    use super::{case_equal, fold_case, label_valid};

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
}
