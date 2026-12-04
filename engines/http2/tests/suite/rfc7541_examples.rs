//! RFC 7541 Appendix C: the header block examples, decoded by the engine's
//! HPACK context (`hpack::Table::decode`). Each check is what the RFC says
//! the decoder produces: the decoded header list, in order, and the dynamic
//! table after the block (its entries, newest first, and its size, RFC 7541
//! section 4.1). C.3 to C.6 decode their blocks in sequence on one context,
//! as a decoder on one connection does.

use fictionet_engine_http2::hpack::{Fields, Table};

type Field = (&'static str, &'static str);

/// The octets of a hex string, spaces ignored.
fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            _ => panic!("not a hex digit"),
        })
        .collect();
    digits
        .chunks(2)
        .map(|pair| pair[0] * 16 + pair[1])
        .collect()
}

fn owned(fields: &[Field]) -> Vec<(Vec<u8>, Vec<u8>)> {
    fields
        .iter()
        .map(|(name, value)| (name.as_bytes().to_vec(), value.as_bytes().to_vec()))
        .collect()
}

fn decoded(fields: &Fields) -> Vec<(Vec<u8>, Vec<u8>)> {
    (0..fields.len())
        .map(|index| {
            let (name, value) = fields.field(index);
            (name.to_vec(), value.to_vec())
        })
        .collect()
}

/// The dynamic table, newest first: entry `62 + i` read back by an indexed
/// representation (RFC 7541 section 2.3.3), which leaves the table as it is.
fn dynamic(table: &mut Table) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut entries = Vec::new();
    for index in 0..table.len() {
        let block = [0x80 | (62 + index) as u8];
        let mut out = Fields::with_budget(1 << 16);
        assert_eq!(table.decode(&block, &mut out), Ok(()));
        entries.extend(decoded(&out));
    }
    entries
}

/// One example: the block, the header list it decodes to, and the dynamic
/// table after it with its size.
struct Example {
    block: &'static str,
    list: &'static [Field],
    table: &'static [Field],
    size: usize,
}

/// Decodes the examples in order on one context of maximum size `limit`.
fn run(limit: usize, examples: &[Example]) {
    let Some(mut table) = Table::new(4096, limit) else {
        panic!("the limit is within the room")
    };
    for example in examples {
        let mut out = Fields::with_budget(1 << 16);
        assert_eq!(table.decode(&hex(example.block), &mut out), Ok(()));
        assert_eq!(decoded(&out), owned(example.list));
        assert_eq!(table.size(), example.size);
        assert_eq!(dynamic(&mut table), owned(example.table));
    }
}

#[test]
fn c2_1_literal_with_indexing() {
    run(
        4096,
        &[Example {
            block: "400a 6375 7374 6f6d 2d6b 6579 0d63 7573 746f 6d2d 6865 6164 6572",
            list: &[("custom-key", "custom-header")],
            table: &[("custom-key", "custom-header")],
            size: 55,
        }],
    );
}

#[test]
fn c2_2_literal_without_indexing() {
    run(
        4096,
        &[Example {
            block: "040c 2f73 616d 706c 652f 7061 7468",
            list: &[(":path", "/sample/path")],
            table: &[],
            size: 0,
        }],
    );
}

/// RFC 7541 section 6.2.3: a never-indexed literal is marked so, for an
/// intermediary to keep it so (section 7.1.3).
#[test]
fn c2_3_literal_never_indexed() {
    run(
        4096,
        &[Example {
            block: "1008 7061 7373 776f 7264 0673 6563 7265 74",
            list: &[("password", "secret")],
            table: &[],
            size: 0,
        }],
    );
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("the limit is within the room")
    };
    let mut out = Fields::with_budget(1 << 16);
    assert_eq!(
        table.decode(&hex("1008 7061 7373 776f 7264 0673 6563 7265 74"), &mut out),
        Ok(())
    );
    assert!(out.row(0).is_some_and(|row| row.never));
}

#[test]
fn c2_4_indexed() {
    run(
        4096,
        &[Example {
            block: "82",
            list: &[(":method", "GET")],
            table: &[],
            size: 0,
        }],
    );
}

const AUTHORITY: Field = (":authority", "www.example.com");
const NO_CACHE: Field = ("cache-control", "no-cache");
const CUSTOM: Field = ("custom-key", "custom-value");

const REQUEST_1: &[Field] = &[
    (":method", "GET"),
    (":scheme", "http"),
    (":path", "/"),
    AUTHORITY,
];
const REQUEST_2: &[Field] = &[
    (":method", "GET"),
    (":scheme", "http"),
    (":path", "/"),
    AUTHORITY,
    NO_CACHE,
];
const REQUEST_3: &[Field] = &[
    (":method", "GET"),
    (":scheme", "https"),
    (":path", "/index.html"),
    AUTHORITY,
    CUSTOM,
];

#[test]
fn c3_requests_without_huffman() {
    run(
        4096,
        &[
            Example {
                block: "8286 8441 0f77 7777 2e65 7861 6d70 6c65 2e63 6f6d",
                list: REQUEST_1,
                table: &[AUTHORITY],
                size: 57,
            },
            Example {
                block: "8286 84be 5808 6e6f 2d63 6163 6865",
                list: REQUEST_2,
                table: &[NO_CACHE, AUTHORITY],
                size: 110,
            },
            Example {
                block: "8287 85bf 400a 6375 7374 6f6d 2d6b 6579 0c63 7573 746f 6d2d 7661 6c75 65",
                list: REQUEST_3,
                table: &[CUSTOM, NO_CACHE, AUTHORITY],
                size: 164,
            },
        ],
    );
}

#[test]
fn c4_requests_with_huffman() {
    run(
        4096,
        &[
            Example {
                block: "8286 8441 8cf1 e3c2 e5f2 3a6b a0ab 90f4 ff",
                list: REQUEST_1,
                table: &[AUTHORITY],
                size: 57,
            },
            Example {
                block: "8286 84be 5886 a8eb 1064 9cbf",
                list: REQUEST_2,
                table: &[NO_CACHE, AUTHORITY],
                size: 110,
            },
            Example {
                block: "8287 85bf 4088 25a8 49e9 5ba9 7d7f 8925 a849 e95b b8e8 b4bf",
                list: REQUEST_3,
                table: &[CUSTOM, NO_CACHE, AUTHORITY],
                size: 164,
            },
        ],
    );
}

const PRIVATE: Field = ("cache-control", "private");
const DATE_1: Field = ("date", "Mon, 21 Oct 2013 20:13:21 GMT");
const DATE_2: Field = ("date", "Mon, 21 Oct 2013 20:13:22 GMT");
const LOCATION: Field = ("location", "https://www.example.com");
const GZIP: Field = ("content-encoding", "gzip");
const COOKIE: Field = (
    "set-cookie",
    "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1",
);

const RESPONSE_1: &[Field] = &[(":status", "302"), PRIVATE, DATE_1, LOCATION];
const RESPONSE_2: &[Field] = &[(":status", "307"), PRIVATE, DATE_1, LOCATION];
const RESPONSE_3: &[Field] = &[(":status", "200"), PRIVATE, DATE_2, LOCATION, GZIP, COOKIE];

const TABLE_1: &[Field] = &[LOCATION, DATE_1, PRIVATE, (":status", "302")];
const TABLE_2: &[Field] = &[(":status", "307"), LOCATION, DATE_1, PRIVATE];
const TABLE_3: &[Field] = &[COOKIE, GZIP, DATE_2];

/// C.5 and C.6 run with a maximum table size of 256 octets, so later
/// blocks evict (RFC 7541 section 4.4).
#[test]
fn c5_responses_without_huffman() {
    run(
        256,
        &[
            Example {
                block: "4803 3330 3258 0770 7269 7661 7465 611d 4d6f 6e2c 2032 3120 4f63 7420 \
                        3230 3133 2032 303a 3133 3a32 3120 474d 546e 1768 7474 7073 3a2f 2f77 \
                        7777 2e65 7861 6d70 6c65 2e63 6f6d",
                list: RESPONSE_1,
                table: TABLE_1,
                size: 222,
            },
            Example {
                block: "4803 3330 37c1 c0bf",
                list: RESPONSE_2,
                table: TABLE_2,
                size: 222,
            },
            Example {
                block: "88c1 611d 4d6f 6e2c 2032 3120 4f63 7420 3230 3133 2032 303a 3133 3a32 \
                        3220 474d 54c0 5a04 677a 6970 7738 666f 6f3d 4153 444a 4b48 514b 425a \
                        584f 5157 454f 5049 5541 5851 5745 4f49 553b 206d 6178 2d61 6765 3d33 \
                        3630 303b 2076 6572 7369 6f6e 3d31",
                list: RESPONSE_3,
                table: TABLE_3,
                size: 215,
            },
        ],
    );
}

#[test]
fn c6_responses_with_huffman() {
    run(
        256,
        &[
            Example {
                block: "4882 6402 5885 aec3 771a 4b61 96d0 7abe 9410 54d4 44a8 2005 9504 0b81 \
                        66e0 82a6 2d1b ff6e 919d 29ad 1718 63c7 8f0b 97c8 e9ae 82ae 43d3",
                list: RESPONSE_1,
                table: TABLE_1,
                size: 222,
            },
            Example {
                block: "4883 640e ffc1 c0bf",
                list: RESPONSE_2,
                table: TABLE_2,
                size: 222,
            },
            Example {
                block: "88c1 6196 d07a be94 1054 d444 a820 0595 040b 8166 e084 a62d 1bff c05a \
                        839b d9ab 77ad 94e7 821d d7f2 e6c7 b335 dfdf cd5b 3960 d5af 2708 7f36 \
                        72c1 ab27 0fb5 291f 9587 3160 65c0 03ed 4ee5 b106 3d50 07",
                list: RESPONSE_3,
                table: TABLE_3,
                size: 215,
            },
        ],
    );
}
