//! Differential test: the HPACK cases of h2spec (sections "hpack" 2.3.3,
//! 4.2, 5.2, 6.1, 6.3 and "generic" 5, the field blocks octet for octet)
//! and the h2 crate's HPACK decoder tests, run on both HPACK decoders of
//! ours: the engine's `hpack::Table` and the protocol crate's
//! `decoder::Decoder`.
//!
//! The check is what RFC 7541 fixes: the header list a valid block decodes
//! to, in order, with the never-indexed mark (sections 3.2 and 6.2.3); the
//! dynamic table after it (sections 2.3 and 4); and a decoding error for
//! the blocks the RFC says MUST be one. The two decoders must give the same
//! answer for every block. HTTP/2 turns a decoding error into a connection
//! error of type COMPRESSION_ERROR (RFC 9113 section 4.3); that step waits
//! for the engine's frame input.

use fictionet_engine_http2::hpack::{DecodeError as EngineError, Fields as EngineFields, Table};
use fictionet_proto_hpack::decoder::{
    DecodeError as ProtoError, Decoder, Fields as ProtoFields, Limits,
};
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

/// A decoded field: name, value, and the never-indexed mark.
type Field = (Vec<u8>, Vec<u8>, bool);

#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    Fields(Vec<Field>),
    /// RFC 7541's decoding error.
    Compression,
    /// The decoded list is over the decoder's budget.
    TooLarge,
}

/// Both decoders on one context each, fed the same blocks.
struct Both {
    engine: Table,
    proto: Decoder<Vec<u8>, Vec<Row>>,
    engine_out: EngineFields,
    proto_out: ProtoFields,
}

impl Both {
    fn new(room: usize, limit: usize) -> Both {
        Both::with_budget(room, limit, 1 << 16)
    }

    fn with_budget(room: usize, limit: usize, budget: usize) -> Both {
        Both {
            engine: Table::new(room, limit).expect("engine table"),
            proto: proto_decoder(room, limit, Limits::wide()).expect("protocol decoder"),
            engine_out: EngineFields::with_budget(budget),
            proto_out: ProtoFields::with_budget(budget),
        }
    }

    /// RFC 9113 section 4.3.1: our SETTINGS_HEADER_TABLE_SIZE took effect.
    fn set_limit(&mut self, limit: usize) {
        assert!(self.engine.set_limit(limit));
        assert!(self.proto.set_limit(limit));
    }

    fn decode(&mut self, block: &[u8]) -> Outcome {
        let engine = match self.engine.decode(block, &mut self.engine_out) {
            Ok(()) => Outcome::Fields(
                (0..self.engine_out.len())
                    .map(|index| {
                        let (name, value) = self.engine_out.field(index);
                        let row = self.engine_out.row(index).expect("row");
                        (name.to_vec(), value.to_vec(), row.never)
                    })
                    .collect(),
            ),
            Err(EngineError::Compression) => Outcome::Compression,
            Err(EngineError::TooLarge) => Outcome::TooLarge,
        };
        let proto = match self.proto.decode(block, &mut self.proto_out) {
            Ok(()) => Outcome::Fields(
                (0..self.proto_out.len())
                    .map(|index| {
                        let row = self.proto_out.row(index).expect("row");
                        let octets = self.proto_out.octets(index);
                        (
                            octets[..row.name].to_vec(),
                            octets[row.name..row.name + row.value].to_vec(),
                            row.never,
                        )
                    })
                    .collect(),
            ),
            Err(ProtoError::Compression) => Outcome::Compression,
            Err(ProtoError::TooLarge) => Outcome::TooLarge,
        };
        assert_eq!(engine, proto, "the two decoders disagree on {block:02x?}");
        engine
    }

    /// The dynamic table, newest first, from the protocol decoder, after
    /// checking the engine's table has the same size and entry count.
    fn table(&self) -> Vec<(Vec<u8>, Vec<u8>)> {
        let table = self.proto.table();
        assert_eq!(self.engine.len(), table.len());
        assert_eq!(self.engine.size(), table.size());
        (0..table.len())
            .map(|index| {
                let row = table.row(index).expect("entry");
                let mut name = vec![0; row.name];
                let mut value = vec![0; row.value];
                table.read(row.start, &mut name);
                table.read(table.value_start(row), &mut value);
                (name, value)
            })
            .collect()
    }
}

fn field(name: &str, value: &str) -> Field {
    (name.as_bytes().to_vec(), value.as_bytes().to_vec(), false)
}

fn never(name: &str, value: &str) -> Field {
    (name.as_bytes().to_vec(), value.as_bytes().to_vec(), true)
}

/// h2spec's common request (`spec.CommonHeaders`): GET, http, /, and the
/// authority as a literal with incremental indexing on the static name.
fn common() -> Vec<u8> {
    let mut block = vec![0x82, 0x86, 0x84, 0x41, 9];
    block.extend_from_slice(b"localhost");
    block
}

fn common_fields() -> Vec<Field> {
    vec![
        field(":method", "GET"),
        field(":scheme", "http"),
        field(":path", "/"),
        field(":authority", "localhost"),
    ]
}

fn after_common(rep: &[u8]) -> Vec<u8> {
    let mut block = common();
    block.extend_from_slice(rep);
    block
}

// ===== h2spec "hpack": what MUST be a decoding error =====

// hpack/2.3.3/1: "Indices strictly greater than the sum of the lengths of
// both tables MUST be treated as a decoding error." Index 70 with one
// dynamic entry (62 is the last valid index).
#[test]
fn h2spec_2_3_3_indexed_field_past_both_tables() {
    let mut both = Both::new(4096, 4096);
    assert_eq!(both.decode(&after_common(&[0xc6])), Outcome::Compression);
    // The last valid index decodes: 62 is the authority just inserted.
    let mut both = Both::new(4096, 4096);
    let mut expected = common_fields();
    expected.push(field(":authority", "localhost"));
    assert_eq!(
        both.decode(&after_common(&[0xbe])),
        Outcome::Fields(expected)
    );
    let mut both = Both::new(4096, 4096);
    assert_eq!(both.decode(&after_common(&[0xbf])), Outcome::Compression);
}

// hpack/2.3.3/2: a literal with incremental indexing whose name index is
// 70 (0x7f 0x07), empty value.
#[test]
fn h2spec_2_3_3_literal_name_past_both_tables() {
    let mut both = Both::new(4096, 4096);
    assert_eq!(
        both.decode(&after_common(&[0x7f, 0x07, 0x00])),
        Outcome::Compression
    );
    // Without and never indexed name indices are bounded the same way.
    for prefix in [0x0f, 0x1f] {
        let mut both = Both::new(4096, 4096);
        assert_eq!(
            both.decode(&after_common(&[prefix, 70 - 15, 0x00])),
            Outcome::Compression
        );
    }
}

// hpack/4.2/1: a size update at the end of a block ("This dynamic table
// size update MUST occur at the beginning of the first header block";
// section 6.3).
#[test]
fn h2spec_4_2_size_update_after_a_field() {
    let mut both = Both::new(4096, 4096);
    assert_eq!(both.decode(&after_common(&[0x21])), Outcome::Compression);
    // Between two fields too.
    let mut both = Both::new(4096, 4096);
    assert_eq!(both.decode(&[0x82, 0x21, 0x84]), Outcome::Compression);
}

// hpack/5.2/1, 5.2/2, 5.2/3: Huffman padding longer than 7 bits, padding
// not the EOS prefix (zeros), and the EOS symbol inside a string ("MUST be
// treated as a decoding error").
#[test]
fn h2spec_5_2_huffman_padding_and_eos() {
    for rep in [
        &b"\x00\x85\xf2\xb2\x4a\x84\xff\x84\x49\x50\x9f\xff"[..],
        &b"\x00\x85\xf2\xb2\x4a\x84\xff\x83\x49\x50\x90"[..],
        &b"\x00\x85\xf2\xb2\x4a\x84\xff\x87\x49\x51\xff\xff\xff\xfa\x7f"[..],
    ] {
        let mut both = Both::new(4096, 4096);
        assert_eq!(both.decode(&after_common(rep)), Outcome::Compression);
    }
    // The same field with its padding right decodes: x-test: test.
    let mut both = Both::new(4096, 4096);
    let mut expected = common_fields();
    expected.push(field("x-test", "test"));
    assert_eq!(
        both.decode(&after_common(
            b"\x00\x85\xf2\xb2\x4a\x84\xff\x83\x49\x50\x9f"
        )),
        Outcome::Fields(expected)
    );
}

// hpack/6.1/1: "The index value of 0 is not used. It MUST be treated as a
// decoding error if found in an indexed header field representation."
#[test]
fn h2spec_6_1_index_zero() {
    let mut both = Both::new(4096, 4096);
    assert_eq!(both.decode(&after_common(&[0x80])), Outcome::Compression);
}

// hpack/6.3/1: a size update of SETTINGS_HEADER_TABLE_SIZE + 1 ("A value
// that exceeds this limit MUST be treated as a decoding error").
#[test]
fn h2spec_6_3_size_update_above_the_limit() {
    for limit in [4096usize, 0, 100, 65536] {
        let mut both = Both::new(65536, limit);
        let mut block = size_update(limit as u64 + 1);
        block.extend_from_slice(&common());
        assert_eq!(both.decode(&block), Outcome::Compression, "limit {limit}");
        let mut both = Both::new(65536, limit);
        let mut block = size_update(limit as u64);
        block.extend_from_slice(&common());
        assert!(
            matches!(both.decode(&block), Outcome::Fields(_)),
            "limit {limit}"
        );
    }
}

/// A dynamic table size update (RFC 7541 sections 5.1 and 6.3).
fn size_update(mut size: u64) -> Vec<u8> {
    if size < 31 {
        return vec![0x20 | size as u8];
    }
    let mut out = vec![0x3f];
    size -= 31;
    while size >= 128 {
        out.push((size % 128) as u8 | 0x80);
        size /= 128;
    }
    out.push(size as u8);
    out
}

// http2/4.3/1: a block that ends inside a representation ("A decoding
// error in a field block MUST be treated as a connection error of type
// COMPRESSION_ERROR"): 0x40 with no name length.
#[test]
fn h2spec_4_3_block_ending_inside_a_representation() {
    for block in [
        &[0x40][..],
        &[0x40, 0x03, b'f', b'o'][..],
        &[0x40, 0x03, b'f', b'o', b'o'][..],
        &[0x40, 0x03, b'f', b'o', b'o', 0x03, b'b'][..],
        &[0xff][..],
        &[0x3f][..],
        &[0x0f][..],
    ] {
        let mut both = Both::new(4096, 4096);
        assert_eq!(both.decode(block), Outcome::Compression, "{block:02x?}");
    }
}

// ===== h2spec "generic" 5: what MUST be accepted =====

// generic/5/1: an indexed field (0xba, index 58: user-agent).
#[test]
fn h2spec_generic_5_indexed_field() {
    let mut both = Both::new(4096, 4096);
    let mut expected = common_fields();
    expected.push(field("user-agent", ""));
    assert_eq!(
        both.decode(&after_common(&[0xba])),
        Outcome::Fields(expected)
    );
}

// generic/5/2 to 5/13: literals with incremental indexing, without
// indexing and never indexed, each with a literal name and with Huffman
// or plain text, as h2spec sends them. Each must decode to the field it
// carries; only incremental indexing adds it to the table (sections 6.2.1
// to 6.2.3), and a never-indexed field keeps its mark.
#[test]
fn h2spec_generic_5_literals() {
    let cases: [(&[u8], Field, bool); 12] = [
        (
            b"\x40\x87\xb5\x05\xb1\x61\xcc\x5a\x93\x84\x9c\x48\xac\xa4",
            field("user-agent", "h2spec"),
            true,
        ),
        (
            b"\x40\x0a\x75\x73\x65\x72\x2d\x61\x67\x65\x6e\x74\x06\x68\x32\x73\x70\x65\x63",
            field("user-agent", "h2spec"),
            true,
        ),
        (
            b"\x40\x06\x78\x2d\x74\x65\x73\x74\x06\x68\x32\x73\x70\x65\x63",
            field("x-test", "h2spec"),
            true,
        ),
        (
            b"\x40\x85\xf2\xb2\x4a\x84\xff\x84\x9c\x48\xac\xa4",
            field("x-test", "h2spec"),
            true,
        ),
        (
            b"\x00\x0a\x75\x73\x65\x72\x2d\x61\x67\x65\x6e\x74\x06\x68\x32\x73\x70\x65\x63",
            field("user-agent", "h2spec"),
            false,
        ),
        (
            b"\x00\x87\xb5\x05\xb1\x61\xcc\x5a\x93\x84\x9c\x48\xac\xa4",
            field("user-agent", "h2spec"),
            false,
        ),
        (
            b"\x00\x06\x78\x2d\x74\x65\x73\x74\x06\x68\x32\x73\x70\x65\x63",
            field("x-test", "h2spec"),
            false,
        ),
        (
            b"\x00\x85\xf2\xb2\x4a\x84\xff\x84\x9c\x48\xac\xa4",
            field("x-test", "h2spec"),
            false,
        ),
        (
            b"\x10\x0a\x75\x73\x65\x72\x2d\x61\x67\x65\x6e\x74\x06\x68\x32\x73\x70\x65\x63",
            never("user-agent", "h2spec"),
            false,
        ),
        (
            b"\x10\x87\xb5\x05\xb1\x61\xcc\x5a\x93\x84\x9c\x48\xac\xa4",
            never("user-agent", "h2spec"),
            false,
        ),
        (
            b"\x10\x85\xf2\xb2\x4a\x84\xff\x84\x9c\x48\xac\xa4",
            never("x-test", "h2spec"),
            false,
        ),
        // The plain-text never-indexed literal h2spec's labels promise.
        (
            b"\x10\x06\x78\x2d\x74\x65\x73\x74\x06\x68\x32\x73\x70\x65\x63",
            never("x-test", "h2spec"),
            false,
        ),
    ];
    for (rep, carried, indexed) in cases {
        let mut both = Both::new(4096, 4096);
        let mut expected = common_fields();
        expected.push(carried.clone());
        assert_eq!(both.decode(&after_common(rep)), Outcome::Fields(expected));
        let mut table = vec![(b":authority".to_vec(), b"localhost".to_vec())];
        if indexed {
            table.insert(0, (carried.0, carried.1));
        }
        assert_eq!(both.table(), table, "{rep:02x?}");
    }
}

// Indexed names from the static table, in all three literal forms (RFC
// 7541 C.2.2 shape): :path with a new value.
#[test]
fn literals_on_static_names() {
    for (prefix, never_mark, indexed) in [
        (0x44, false, true),
        (0x04, false, false),
        (0x14, true, false),
    ] {
        let mut both = Both::new(4096, 4096);
        let mut block = vec![prefix, 12];
        block.extend_from_slice(b"/sample/path");
        let expected = (b":path".to_vec(), b"/sample/path".to_vec(), never_mark);
        assert_eq!(both.decode(&block), Outcome::Fields(vec![expected]));
        assert_eq!(both.table().len(), usize::from(indexed));
    }
}

// generic/5/14: a size update to 128 opens the block.
#[test]
fn h2spec_generic_5_size_update() {
    let mut both = Both::new(4096, 4096);
    let mut block = size_update(128);
    block.extend_from_slice(&common());
    assert_eq!(both.decode(&block), Outcome::Fields(common_fields()));
    assert_eq!(both.proto.max_size(), 128);
    assert_eq!(both.engine.max_size(), 128);
}

// generic/5/15: two size updates, 128 then 4096 ("at most two dynamic table
// size updates"); the table keeps the second.
#[test]
fn h2spec_generic_5_two_size_updates() {
    let mut both = Both::new(4096, 4096);
    let mut block = b"\x3f\x61\x3f\xe1\x1f".to_vec();
    block.extend_from_slice(&common());
    assert_eq!(both.decode(&block), Outcome::Fields(common_fields()));
    assert_eq!(both.proto.max_size(), 4096);
    assert_eq!(both.engine.max_size(), 4096);
}

// RFC 7541 section 4.2: after a lowered SETTINGS_HEADER_TABLE_SIZE, the
// smallest size since the last block must be signalled; a reduction to 0
// then back up to 4096 empties the table.
#[test]
fn a_reduction_through_zero_empties_the_table() {
    let mut both = Both::new(4096, 4096);
    assert!(matches!(both.decode(&common()), Outcome::Fields(_)));
    assert_eq!(both.table().len(), 1);
    both.set_limit(0);
    both.set_limit(4096);
    let mut block = size_update(0);
    block.extend_from_slice(&size_update(4096));
    block.push(0x82);
    assert_eq!(
        both.decode(&block),
        Outcome::Fields(vec![field(":method", "GET")])
    );
    assert!(both.table().is_empty());
}

// ===== h2 crate: hpack::decoder tests =====

// h2 test_decode_empty: an empty block decodes to an empty list.
#[test]
fn h2_empty_block() {
    let mut both = Both::new(0, 0);
    assert_eq!(both.decode(&[]), Outcome::Fields(Vec::new()));
}

// h2 test_decode_indexed_larger_than_table: on a table of maximum size 0,
// a literal with incremental indexing decodes and the table stays empty
// (RFC 7541 section 4.4: "an attempt to add an entry larger than the
// maximum size causes the table to be emptied ... not an error").
#[test]
fn h2_literal_larger_than_the_table() {
    let mut both = Both::new(0, 0);
    // foo: bar, name and value Huffman-coded as h2 sends them.
    let block = [0x40, 0x82, 0x94, 0xe7, 0x83, 0x8c, 0x76, 0x7f];
    assert_eq!(
        both.decode(&block),
        Outcome::Fields(vec![field("foo", "bar")])
    );
    assert!(both.table().is_empty());
    // And on a 4096 table, a 4064-octet field evicts all and fits exactly
    // (4064 + 32 = 4096), a 4065-octet one empties the table.
    let mut both = Both::with_budget(4096, 4096, 1 << 16);
    assert!(matches!(both.decode(&common()), Outcome::Fields(_)));
    let fits = literal_block(b"x", &vec![b'v'; 4063]);
    assert!(matches!(both.decode(&fits), Outcome::Fields(_)));
    assert_eq!(both.table().len(), 1);
    assert_eq!(both.proto.table().size(), 4096);
    let over = literal_block(b"x", &vec![b'v'; 4064]);
    assert!(matches!(both.decode(&over), Outcome::Fields(_)));
    assert!(both.table().is_empty());
}

/// A literal with incremental indexing, plain-text name and value.
fn literal_block(name: &[u8], value: &[u8]) -> Vec<u8> {
    let mut block = vec![0x40];
    put_length(name.len(), &mut block);
    block.extend_from_slice(name);
    put_length(value.len(), &mut block);
    block.extend_from_slice(value);
    block
}

fn put_length(mut length: usize, out: &mut Vec<u8>) {
    if length < 127 {
        out.push(length as u8);
        return;
    }
    out.push(127);
    length -= 127;
    while length >= 128 {
        out.push((length % 128) as u8 | 0x80);
        length /= 128;
    }
    out.push(length as u8);
}

// h2 test_decode_continuation_header_with_non_huff_encoded_name: a block
// cut inside a Huffman value is not a complete block; once the rest
// arrives the whole block decodes to foo: bar.
#[test]
fn h2_value_cut_inside_a_huffman_string() {
    let whole = [0x40, 0x03, b'f', b'o', b'o', 0x83, 0x8c, 0x76, 0x7f];
    let mut both = Both::new(0, 0);
    assert_eq!(both.decode(&whole[..6]), Outcome::Compression);
    let mut both = Both::new(0, 0);
    assert_eq!(
        both.decode(&whole),
        Outcome::Fields(vec![field("foo", "bar")])
    );
}

// h2's `decode_int` refuses an integer of more than 5 octets. RFC 7541
// section 5.1 lets a decoder set such a limit ("Integer encodings that
// exceed implementation limits ... MUST be treated as decoding errors")
// but sets none itself. Ours, with the wide limits (11 octets), reads a
// name index written in six octets with redundant zero continuations:
// 15 + 0, accept-charset (Appendix A).
#[test]
fn long_integer_encodings() {
    for block in [
        &[0x0f, 0x80, 0x00, 0x01, b'a'][..],
        &[0x0f, 0x80, 0x80, 0x80, 0x80, 0x00, 0x01, b'a'][..],
    ] {
        let mut both = Both::new(4096, 4096);
        assert_eq!(
            both.decode(block),
            Outcome::Fields(vec![field("accept-charset", "a")])
        );
    }
}

// The decoded list's budget: fields whose sizes sum past it are refused,
// not truncated (RFC 9113 section 6.5.2 SETTINGS_MAX_HEADER_LIST_SIZE
// counts each field as its octets plus 32).
#[test]
fn a_list_past_the_budget_is_refused() {
    let mut both = Both::with_budget(4096, 4096, 32 + 7 + 3);
    assert_eq!(
        both.decode(&[0x82]),
        Outcome::Fields(vec![field(":method", "GET")])
    );
    let mut both = Both::with_budget(4096, 4096, 32 + 7 + 2);
    assert_eq!(both.decode(&[0x82]), Outcome::TooLarge);
}
