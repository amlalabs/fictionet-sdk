//! Bounded codec conformance and canonical spelling cases.

use fictionet_proto_json::{Error, Kind, Limits, decode, decode_canonical};

const LIMITS: Limits = Limits {
    input_bytes_max: 1024,
    depth_max: 4,
    object_members_max: 8,
    string_bytes_max: 64,
};

#[test]
fn ranges_and_canonical_round_trip() {
    let input =
        br#" { "\u007a": [12.30E+02, null, false, true], "a": { "k":"\uD834\uDD1E\/\u000B" } } "#;
    let canonical = r#"{"a":{"k":"𝄞/\u000b"},"z":[1.23e3,null,false,true]}"#.as_bytes();
    let document = decode::<9>(input, LIMITS).unwrap();
    let root = document.node(0).unwrap();
    let first = document.node(root.first_child().unwrap()).unwrap();
    let array = document.node(first.next_sibling().unwrap()).unwrap();
    let span = array.name().unwrap();
    assert_eq!(&document.source()[span.start..span.end], br#""\u007a""#);
    assert_eq!(array.kind(), Kind::Array);
    assert_eq!(document.value_count(), 8);
    let mut output = [0; 128];
    let length = document.encode(&mut output).unwrap();
    assert_eq!(&output[..length], canonical);
    assert_eq!(
        decode_canonical::<9>(input, LIMITS).err(),
        Some(Error::NonCanonical)
    );
    let decoded = decode_canonical::<9>(&output[..length], LIMITS).unwrap();
    let mut second = [0; 128];
    let second_length = decoded.encode(&mut second).unwrap();
    assert_eq!(&second[..second_length], canonical);
}

#[test]
fn rejects_invalid_structure_and_decoded_duplicate_names() {
    for input in [
        b"".as_slice(),
        b" \r\t",
        b"null false",
        b"[1,]",
        b"[1 2]",
        b"[}",
        b"{\"a\":}",
        b"{\"a\":1,}",
        b"[01]",
        b"1e",
        b"1.",
        b"+1",
        b"\xef\xbb\xbf{}",
    ] {
        assert_eq!(
            decode::<16>(input, LIMITS).err(),
            Some(Error::Syntax),
            "{input:?}"
        );
    }
    for input in [
        br#"{"a":0,"b":0,"\u0061":1}"#.as_slice(),
        r#"{"𝄞":null,"\ud834\udd1e":null}"#.as_bytes(),
        br#"{"\\":0,"\u005c":1}"#,
    ] {
        assert_eq!(
            decode::<16>(input, LIMITS).err(),
            Some(Error::DuplicateName),
            "{input:?}"
        );
    }
    assert!(decode::<16>(br#"{"a":{"a":0},"b":{"a":1}}"#, LIMITS).is_ok());
}

#[test]
fn rejects_bad_utf8_and_i_json_noncharacters() {
    for input in [
        br#""\udc00""#.as_slice(),
        br#""\ud800\u0041""#,
        br#""\ufdd0""#,
        br#""\udbff\udfff""#,
        b"\"\xf4\x90\x80\x80\"",
        b"\"\xc0\x80\"",
        b"\"\xed\xa0\x80\"",
        b"\"\xef\xbf\xbe\"",
    ] {
        assert_eq!(
            decode::<2>(input, LIMITS).err(),
            Some(Error::InvalidUnicode),
            "{input:?}"
        );
    }
}

#[test]
fn enforces_each_limit_at_its_boundary() {
    let limits = Limits {
        input_bytes_max: 10,
        depth_max: 1,
        object_members_max: 1,
        string_bytes_max: 2,
    };
    assert!(
        decode::<1>(
            b"null",
            Limits {
                depth_max: 0,
                ..limits
            }
        )
        .is_ok()
    );
    assert!(decode::<2>(br#"{"aa":0}"#, limits).is_ok());
    assert!(decode::<1>(br#""\u00e9""#, limits).is_ok());
    assert_eq!(decode::<2>(b"[[]]", limits).err(), Some(Error::DepthLimit));
    assert_eq!(decode::<0>(b"0", limits).err(), Some(Error::ValueLimit));
    assert_eq!(decode::<1>(b"[0]", limits).err(), Some(Error::ValueLimit));
    assert_eq!(
        decode::<1>(br#""\u0800""#, limits).err(),
        Some(Error::StringLimit)
    );
    assert_eq!(
        decode::<3>(
            br#"{"a":0,"b":1}"#,
            Limits {
                input_bytes_max: 20,
                ..limits
            }
        )
        .err(),
        Some(Error::MemberLimit)
    );
    assert_eq!(
        decode::<2>(b"       null", limits).err(),
        Some(Error::InputLimit)
    );
    let document = decode::<1>(
        b"1234",
        Limits {
            input_bytes_max: 4,
            ..limits
        },
    )
    .unwrap();
    assert_eq!(document.encode(&mut [0; 8]), Err(Error::InputLimit));
    assert_eq!(document.encode(&mut [0; 2]), Err(Error::OutputTooSmall));
}

#[test]
fn exact_decimal_range_and_spelling() {
    for number in [
        b"4.9406564584124655e-324".as_slice(),
        b"1.7976931348623157e308",
        b"-1.7976931348623157e308",
        b"9.007199254740993e15",
        b"-3e-20",
        b"0",
    ] {
        assert!(decode_canonical::<1>(number, LIMITS).is_ok(), "{number:?}");
    }
    for number in [
        b"4.9406564584124654e-324".as_slice(),
        b"1.7976931348623158e308",
        b"-1e309",
        b"1e-1000",
    ] {
        assert_eq!(
            decode::<1>(number, LIMITS).err(),
            Some(Error::NumberRange),
            "{number:?}"
        );
    }
    for number in [
        b"-0".as_slice(),
        b"0e12345678901234567890123456",
        b"10",
        b"1.00",
        b"1E+00",
    ] {
        assert!(decode::<1>(number, LIMITS).is_ok(), "{number:?}");
        assert_eq!(
            decode_canonical::<1>(number, LIMITS).err(),
            Some(Error::NonCanonical)
        );
    }
}

#[test]
fn canonical_order_uses_unicode_scalars_and_ignores_normalization() {
    let good = "{\"e\u{301}\":0,\"é\":0,\"\u{e000}\":0,\"\u{10000}\":0}";
    let wrong = "{\"\u{10000}\":0,\"\u{e000}\":0,\"é\":0,\"e\u{301}\":0}";
    assert!(decode_canonical::<5>(good.as_bytes(), LIMITS).is_ok());
    assert_eq!(
        decode_canonical::<5>(wrong.as_bytes(), LIMITS).err(),
        Some(Error::NonCanonical)
    );
    let document = decode::<5>(wrong.as_bytes(), LIMITS).unwrap();
    let mut output = [0; 128];
    let length = document.encode(&mut output).unwrap();
    assert_eq!(&output[..length], good.as_bytes());
}
