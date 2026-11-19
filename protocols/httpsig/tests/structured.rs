//! Structured Field grammar, canonicalization, and caller-buffer behavior.

use fictionet_proto_httpsig::sf::{
    Bare, Error, FieldKind, Node, Value, decode_payload, parse, parse_unique_dictionary,
    round_decimal, write_bare, write_bytes, write_display, write_node, write_string,
};

fn canonical(input: &[u8], kind: FieldKind, expected: &[u8]) {
    let mut nodes = [Node::EMPTY; 64];
    let count = parse(input, kind, &mut nodes).unwrap();
    let mut out = [0; 256];
    let len = write_node(input, &nodes[..count], 0, &mut out).unwrap();
    assert_eq!(&out[..len], expected);
    let count = parse(&out[..len], kind, &mut nodes).unwrap();
    let mut second = [0; 256];
    let len = write_node(&out[..len], &nodes[..count], 0, &mut second).unwrap();
    assert_eq!(&second[..len], expected);
}

#[test]
fn normalizes_all_bare_types_in_nested_fields() {
    canonical(
        br#" a=?1;p=3;q;p=-01, b=( "a\"b"  Token:/x :iZ: ?0 @-001 %"%61%c3%bc" );d=-00.010 "#,
        FieldKind::Dictionary,
        br#"a;p=-1;q, b=("a\"b" Token:/x :iQ==: ?0 @-1 %"a%c3%bc");d=-0.01"#,
    );
    canonical(
        b"x=1, y=2, x=(3;v ?1);l",
        FieldKind::Dictionary,
        b"x=(3;v ?1);l, y=2",
    );
    canonical(b"  ", FieldKind::List, b"");
    canonical(b"  ", FieldKind::Dictionary, b"");
    canonical(b"  () ,\t ( );a=?0  ", FieldKind::List, b"(), ();a=?0");
}

#[test]
fn rejects_invalid_payloads_and_separators() {
    let mut nodes = [Node::EMPTY; 32];
    for value in [
        b"@1.0".as_slice(),
        b"1.",
        b"1.0000",
        b"0000000000000.0",
        b"--1",
        b"+1",
        b"?7",
        b"\"bad\\t\"",
        b":_-:",
        b":AA===:",
        b":A:",
        b"%\"%C3%bc\"",
        b"%\"%ed%a0%80\"",
        b"%\"%f4%90%80%80\"",
        b"%\"%c0%80\"",
        b"%\"%e2%82\"",
        b"1;\tp",
        b"1\t",
        b"\xff",
    ] {
        assert_eq!(
            parse(value, FieldKind::Item, &mut nodes),
            Err(Error::Syntax),
            "{value:?}"
        );
    }
    for value in [b"(1\t2)".as_slice(), b"1,", b"\t1", b", 1", b"((1))"] {
        assert_eq!(
            parse(value, FieldKind::List, &mut nodes),
            Err(Error::Syntax),
            "{value:?}"
        );
    }
    assert_eq!(
        parse_unique_dictionary(b"a, b, a=2", &mut nodes),
        Err(Error::Syntax)
    );
}

#[test]
fn byte_sequences_decode_and_serialize_all_tail_lengths() {
    let data = [0xfb, 0xff, 0x01, 0x00, 0xff];
    let wires: &[&[u8]] = &[
        b"::",
        b":+w==:",
        b":+/8=:",
        b":+/8B:",
        b":+/8BAA==:",
        b":+/8BAP8=:",
    ];
    let mut wire = [0; 32];
    let mut decoded = [0; 16];
    let mut nodes = [Node::EMPTY; 1];
    for (len, expected) in wires.iter().enumerate() {
        let n = write_bytes(&data[..len], &mut wire).unwrap();
        assert_eq!(&wire[..n], *expected);
        parse(&wire[..n], FieldKind::Item, &mut nodes).unwrap();
        let Value::Item(value) = nodes[0].value else {
            panic!("parsed byte sequence must be an item");
        };
        let n = decode_payload(&wire[..n], value, &mut decoded).unwrap();
        assert_eq!(&decoded[..n], &data[..len]);
    }
    let raw = br#"%"a%c3%bc%25%22%00""#;
    parse(raw, FieldKind::Item, &mut nodes).unwrap();
    let Value::Item(value) = nodes[0].value else {
        panic!("parsed display string must be an item");
    };
    let n = decode_payload(raw, value, &mut decoded).unwrap();
    assert_eq!(&decoded[..n], b"a\xc3\xbc%\"\0");
}

#[test]
fn arena_and_output_capacity_errors_allow_retry() {
    let input = b"n=1, x=(0;p)";
    let mut nodes = [Node::EMPTY; 5];
    assert_eq!(
        parse(input, FieldKind::Dictionary, &mut nodes[..4]),
        Err(Error::Capacity)
    );
    assert_eq!(parse(input, FieldKind::Dictionary, &mut nodes), Ok(5));
    let mut encoded = [0; 12];
    assert_eq!(
        write_node(input, &nodes, 0, &mut encoded[..11]),
        Err(Error::Capacity)
    );
    let n = write_node(input, &nodes, 0, &mut encoded).unwrap();
    assert_eq!(&encoded[..n], input);
    assert_eq!(
        write_bare(b"", Bare::Integer(i64::MIN), &mut encoded),
        Err(Error::Syntax)
    );
}

#[test]
fn rounds_decimals_before_checking_the_rfc_range() {
    assert_eq!(round_decimal(12_345, 4), Ok(Bare::Decimal(1234)));
    assert_eq!(round_decimal(-12_355, 4), Ok(Bare::Decimal(-1236)));
    assert_eq!(round_decimal(5, 4), Ok(Bare::Decimal(0)));
    assert_eq!(round_decimal(-5, 4), Ok(Bare::Decimal(0)));
    assert_eq!(round_decimal(i64::MIN, 22), Ok(Bare::Decimal(-1)));
    assert_eq!(round_decimal(i64::MIN, u32::MAX), Ok(Bare::Decimal(0)));
    assert_eq!(round_decimal(9_999_999_999_999_995, 4), Err(Error::Syntax));
}

#[test]
fn writes_semantic_string_values() {
    let mut wire = [0; 32];
    let n = write_string(b"a\"b\\c", &mut wire).unwrap();
    assert_eq!(&wire[..n], br#""a\"b\\c""#);
    assert_eq!(write_string(b"\x7f", &mut wire), Err(Error::Syntax));
    let n = write_display("ü%\"\\\r".as_bytes(), &mut wire).unwrap();
    assert_eq!(&wire[..n], b"%\"%c3%bc%25%22\\%0d\"");
    assert_eq!(
        write_display(b"\xf4\x90\x80\x80", &mut wire),
        Err(Error::Syntax)
    );
}
