//! The field block decoder against RFC 7541 Appendix C, and blocks it must
//! reject.

use fictionet_proto_hpack::decoder::{Bound, DecodeError, Decoder, Fields, Limits};
use fictionet_proto_hpack::table::{self, Row};

/// A protocol decoder on rings of the length `table::layout` gives for
/// `room` octets.
fn proto_decoder(room: usize, limit: usize, limits: Limits) -> Option<Decoder<Vec<u8>, Vec<Row>>> {
    let layout = table::layout(room);
    let empty = Row {
        start: 0,
        name: 0,
        value: 0,
    };
    Decoder::new(
        vec![0; layout.octets],
        vec![empty; layout.rows],
        limit,
        limits,
    )
}

fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text
        .bytes()
        .filter(u8::is_ascii_hexdigit)
        .map(|digit| match digit {
            b'0'..=b'9' => digit - b'0',
            b'a'..=b'f' => digit - b'a' + 10,
            _ => digit - b'A' + 10,
        })
        .collect();
    digits
        .chunks(2)
        .map(|pair| pair[0] * 16 + pair[1])
        .collect()
}

fn fields(out: &Fields) -> Vec<(String, String, bool)> {
    (0..out.len())
        .map(|index| {
            let row = out.row(index).expect("row");
            let octets = out.octets(index);
            (
                String::from_utf8(octets[..row.name].to_vec()).expect("name"),
                String::from_utf8(octets[row.name..].to_vec()).expect("value"),
                row.never,
            )
        })
        .collect()
}

fn table(decoder: &Decoder<Vec<u8>, Vec<Row>>) -> Vec<(String, String)> {
    let table = decoder.table();
    (0..table.len())
        .map(|index| {
            let row = table.row(index).expect("entry");
            let mut name = vec![0; row.name];
            table.read(row.start, &mut name);
            let mut value = vec![0; row.value];
            table.read(table.value_start(row), &mut value);
            (
                String::from_utf8(name).expect("name"),
                String::from_utf8(value).expect("value"),
            )
        })
        .collect()
}

fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
    list.iter()
        .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
        .collect()
}

fn plain(list: &[(&str, &str)]) -> Vec<(String, String, bool)> {
    list.iter()
        .map(|(name, value)| ((*name).to_owned(), (*value).to_owned(), false))
        .collect()
}

/// One block: its wire octets in hex, the fields it decodes to, the table
/// after it, and the table size.
type Block<'a> = (
    &'a str,
    &'a [(&'a str, &'a str)],
    &'a [(&'a str, &'a str)],
    usize,
);

/// Decodes `blocks` in order with a fresh decoder of maximum `limit`,
/// checking each block's fields, the table after it and its size.
fn run(limit: usize, blocks: &[Block<'_>]) {
    let mut decoder = proto_decoder(limit, limit, Limits::wide()).expect("decoder");
    let mut out = Fields::with_budget(1 << 16);
    for (wire, expected, entries, size) in blocks {
        assert_eq!(decoder.decode(&hex(wire), &mut out), Ok(()));
        assert_eq!(fields(&out), plain(expected));
        assert_eq!(table(&decoder), pairs(entries));
        assert_eq!(decoder.table().size(), *size);
    }
}

#[test]
fn appendix_c2_literals_and_indexed() {
    run(
        4096,
        &[(
            "400a 6375 7374 6f6d 2d6b 6579 0d63 7573 746f 6d2d 6865 6164 6572",
            &[("custom-key", "custom-header")],
            &[("custom-key", "custom-header")],
            55,
        )],
    );
    run(
        4096,
        &[(
            "040c 2f73 616d 706c 652f 7061 7468",
            &[(":path", "/sample/path")],
            &[],
            0,
        )],
    );
    let mut decoder = proto_decoder(4096, 4096, Limits::wide()).expect("decoder");
    let mut out = Fields::with_budget(1024);
    let wire = hex("1008 7061 7373 776f 7264 0673 6563 7265 74");
    assert_eq!(decoder.decode(&wire, &mut out), Ok(()));
    assert_eq!(
        fields(&out),
        vec![("password".to_owned(), "secret".to_owned(), true)]
    );
    assert!(decoder.table().is_empty());
    run(4096, &[("82", &[(":method", "GET")], &[], 0)]);
}

const REQUEST_1: &[(&str, &str)] = &[
    (":method", "GET"),
    (":scheme", "http"),
    (":path", "/"),
    (":authority", "www.example.com"),
];
const REQUEST_2: &[(&str, &str)] = &[
    (":method", "GET"),
    (":scheme", "http"),
    (":path", "/"),
    (":authority", "www.example.com"),
    ("cache-control", "no-cache"),
];
const REQUEST_3: &[(&str, &str)] = &[
    (":method", "GET"),
    (":scheme", "https"),
    (":path", "/index.html"),
    (":authority", "www.example.com"),
    ("custom-key", "custom-value"),
];
const TABLE_1: &[(&str, &str)] = &[(":authority", "www.example.com")];
const TABLE_2: &[(&str, &str)] = &[
    ("cache-control", "no-cache"),
    (":authority", "www.example.com"),
];
const TABLE_3: &[(&str, &str)] = &[
    ("custom-key", "custom-value"),
    ("cache-control", "no-cache"),
    (":authority", "www.example.com"),
];

#[test]
fn appendix_c3_requests_without_huffman() {
    run(
        4096,
        &[
            (
                "8286 8441 0f77 7777 2e65 7861 6d70 6c65 2e63 6f6d",
                REQUEST_1,
                TABLE_1,
                57,
            ),
            (
                "8286 84be 5808 6e6f 2d63 6163 6865",
                REQUEST_2,
                TABLE_2,
                110,
            ),
            (
                "8287 85bf 400a 6375 7374 6f6d 2d6b 6579 0c63 7573 746f 6d2d 7661 6c75 65",
                REQUEST_3,
                TABLE_3,
                164,
            ),
        ],
    );
}

#[test]
fn appendix_c4_requests_with_huffman() {
    run(
        4096,
        &[
            (
                "8286 8441 8cf1 e3c2 e5f2 3a6b a0ab 90f4 ff",
                REQUEST_1,
                TABLE_1,
                57,
            ),
            ("8286 84be 5886 a8eb 1064 9cbf", REQUEST_2, TABLE_2, 110),
            (
                "8287 85bf 4088 25a8 49e9 5ba9 7d7f 8925 a849 e95b b8e8 b4bf",
                REQUEST_3,
                TABLE_3,
                164,
            ),
        ],
    );
}

const COOKIE: &str = "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1";
const RESPONSE_1: &[(&str, &str)] = &[
    (":status", "302"),
    ("cache-control", "private"),
    ("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
    ("location", "https://www.example.com"),
];
const RESPONSE_2: &[(&str, &str)] = &[
    (":status", "307"),
    ("cache-control", "private"),
    ("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
    ("location", "https://www.example.com"),
];
const RESPONSE_3: &[(&str, &str)] = &[
    (":status", "200"),
    ("cache-control", "private"),
    ("date", "Mon, 21 Oct 2013 20:13:22 GMT"),
    ("location", "https://www.example.com"),
    ("content-encoding", "gzip"),
    ("set-cookie", COOKIE),
];
const RESPONSE_TABLE_1: &[(&str, &str)] = &[
    ("location", "https://www.example.com"),
    ("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
    ("cache-control", "private"),
    (":status", "302"),
];
const RESPONSE_TABLE_2: &[(&str, &str)] = &[
    (":status", "307"),
    ("location", "https://www.example.com"),
    ("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
    ("cache-control", "private"),
];
const RESPONSE_TABLE_3: &[(&str, &str)] = &[
    ("set-cookie", COOKIE),
    ("content-encoding", "gzip"),
    ("date", "Mon, 21 Oct 2013 20:13:22 GMT"),
];

#[test]
fn appendix_c5_responses_without_huffman() {
    run(
        256,
        &[
            (
                "4803 3330 3258 0770 7269 7661 7465 611d 4d6f 6e2c 2032 3120 4f63 7420 3230 3133 \
                 2032 303a 3133 3a32 3120 474d 546e 1768 7474 7073 3a2f 2f77 7777 2e65 7861 6d70 \
                 6c65 2e63 6f6d",
                RESPONSE_1,
                RESPONSE_TABLE_1,
                222,
            ),
            ("4803 3330 37c1 c0bf", RESPONSE_2, RESPONSE_TABLE_2, 222),
            (
                "88c1 611d 4d6f 6e2c 2032 3120 4f63 7420 3230 3133 2032 303a 3133 3a32 3220 474d \
                 54c0 5a04 677a 6970 7738 666f 6f3d 4153 444a 4b48 514b 425a 584f 5157 454f 5049 \
                 5541 5851 5745 4f49 553b 206d 6178 2d61 6765 3d33 3630 303b 2076 6572 7369 6f6e \
                 3d31",
                RESPONSE_3,
                RESPONSE_TABLE_3,
                215,
            ),
        ],
    );
}

#[test]
fn appendix_c6_responses_with_huffman() {
    run(
        256,
        &[
            (
                "4882 6402 5885 aec3 771a 4b61 96d0 7abe 9410 54d4 44a8 2005 9504 0b81 66e0 82a6 \
                 2d1b ff6e 919d 29ad 1718 63c7 8f0b 97c8 e9ae 82ae 43d3",
                RESPONSE_1,
                RESPONSE_TABLE_1,
                222,
            ),
            ("4883 640e ffc1 c0bf", RESPONSE_2, RESPONSE_TABLE_2, 222),
            (
                "88c1 6196 d07a be94 1054 d444 a820 0595 040b 8166 e084 a62d 1bff c05a 839b d9ab \
                 77ad 94e7 821d d7f2 e6c7 b335 dfdf cd5b 3960 d5af 2708 7f36 72c1 ab27 0fb5 291f \
                 9587 3160 65c0 03ed 4ee5 b106 3d50 07",
                RESPONSE_3,
                RESPONSE_TABLE_3,
                215,
            ),
        ],
    );
}

fn rejects(limit: usize, limits: Limits, wire: &[u8]) -> Result<(), DecodeError> {
    let mut decoder = proto_decoder(limit, limit, limits).expect("decoder");
    let mut out = Fields::with_budget(1 << 12);
    decoder.decode(wire, &mut out)
}

#[test]
fn rejected_blocks() {
    let wide = Limits::wide();
    // Section 2.3.3: index 62 with an empty dynamic table.
    assert_eq!(rejects(4096, wide, &[0xbe]), Err(DecodeError::Compression));
    // Section 6.1: index 0.
    assert_eq!(rejects(4096, wide, &[0x80]), Err(DecodeError::Compression));
    // Section 5.2: padding of eight one bits ("custom-key" then 0xff).
    assert_eq!(
        rejects(4096, wide, &hex("0088 25a8 49e9 5ba9 7d7f ff81 00")),
        Err(DecodeError::Compression)
    );
    // Section 5.2: EOS in the data (30 one bits, then padding).
    assert_eq!(
        rejects(4096, wide, &hex("0084 ffff ffff 8100")),
        Err(DecodeError::Compression)
    );
    // Section 5.1: an integer past the value limit, and one past 2^64.
    let narrow = Limits {
        field_index: Bound {
            value_max: 100,
            octets_max: 11,
        },
        ..wide
    };
    assert_eq!(
        rejects(4096, narrow, &[0xff, 0x7f]),
        Err(DecodeError::Compression)
    );
    assert_eq!(
        rejects(4096, wide, &hex("ff80 ffff ffff ffff ffff 7f")),
        Err(DecodeError::Compression)
    );
    // Section 6.3: a size update above the limit.
    assert_eq!(
        rejects(4096, wide, &[0x3f, 0xe2, 0x1f]),
        Err(DecodeError::Compression)
    );
    // Section 4.2: a size update after a field.
    assert_eq!(
        rejects(4096, wide, &[0x82, 0x20]),
        Err(DecodeError::Compression)
    );
    // Section 3.1: a block that ends inside a representation.
    assert_eq!(
        rejects(4096, wide, &[0x41, 0x05, b'a']),
        Err(DecodeError::Compression)
    );
}

#[test]
fn pending_reduction_must_open_the_block() {
    let mut decoder = proto_decoder(4096, 4096, Limits::wide()).expect("decoder");
    let mut out = Fields::with_budget(1024);
    assert!(decoder.set_limit(100));
    assert_eq!(
        decoder.decode(&[0x82], &mut out),
        Err(DecodeError::Compression)
    );
    let mut decoder = proto_decoder(4096, 4096, Limits::wide()).expect("decoder");
    assert!(decoder.set_limit(100));
    assert_eq!(decoder.decode(&[0x3f, 0x45, 0x82], &mut out), Ok(()));
    assert_eq!(decoder.max_size(), 100);
    assert_eq!(decoder.pending_min(), None);
}

#[test]
fn the_budget_bounds_what_a_block_expands_to() {
    let mut decoder = proto_decoder(4096, 4096, Limits::wide()).expect("decoder");
    let mut out = Fields::with_budget(100);
    // :method GET is 7 + 3 + 32 = 42; two fit, a third does not.
    assert_eq!(decoder.decode(&[0x82, 0x82], &mut out), Ok(()));
    assert_eq!(out.charged(), 84);
    assert_eq!(
        decoder.decode(&[0x82, 0x82, 0x82], &mut out),
        Err(DecodeError::TooLarge)
    );
}
