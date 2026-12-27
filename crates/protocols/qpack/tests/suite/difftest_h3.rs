//! Differential test: the QPACK unit tests of the h3 crate (h3-v0.0.8,
//! `h3/src/qpack/`: decoder.rs, dynamic.rs, static_.rs, field.rs, block.rs, stream.rs,
//! encoder.rs, prefix_int.rs and prefix_string/), as scenarios on this
//! crate's decoder, readers and emitters.
//!
//! h3 tests its own encoder's bookkeeping (which entries it tracks, which
//! streams it counts as blocked). The HTTP/3 engine's encoder inserts
//! nothing (crates/engines/http3/src/lib.rs, `prepare_decoder`), so those cases
//! become what the RFC makes of their wire output at the decoder: the
//! instructions h3 writes are applied, the sections it writes decode to
//! the fields it encoded, and the wire it must never write (an eviction of
//! a referenced entry, one blocked stream too many) is refused with the
//! error RFC 9204 names.
//!
//! Where h3 compares encoded bytes, the check here is the value read back,
//! since RFC 9204 section 4.1.2 lets an encoder choose Huffman coding or
//! not, and section 4.5 lets it choose the representation.

use crate::memory;
use crate::support;

use fictionet_codec::parse::Span;
use fictionet_proto_hpack::hpack::Literal;
use fictionet_proto_qpack::decoder::{
    EncoderStreamError, Excess, Fail, Feedback, Instruction, Limits, Name, Outcome, Reference,
    Representation, read_feedback, read_instruction, read_representation,
};
use fictionet_proto_qpack::qpack::{
    Base, DecoderInstruction, ENTRY_OVERHEAD, EncoderInstruction, Prefix, Section, static_entry,
    static_find, static_find_name,
};
use support::encoder::emit_all;

const LIMITS: Limits = Limits {
    octets_max: 9,
    string_max: 4096,
};

/// h3's `TABLE_SIZE` in its qpack tests.
const TABLE_SIZE: usize = 4096;

/// A decoder that advertised `max` and `blocked`, with its table set to
/// `max` (h3's `build_table` starts at its maximum).
fn decoder(max: usize, blocked: usize) -> memory::VecDecoder {
    let mut decoder = memory::decoder(max, blocked, 8, LIMITS, Excess::Reject).expect("decoder");
    if max > 0 {
        assert_eq!(apply(&mut decoder, &set_capacity(max as u64)), Ok(()));
    }
    decoder
}

/// Applies encoder stream octets that end on an instruction.
fn apply(decoder: &mut memory::VecDecoder, bytes: &[u8]) -> Result<(), EncoderStreamError> {
    let used = decoder.encoder_stream(bytes)?;
    assert_eq!(used, bytes.len(), "octets left inside an instruction");
    Ok(())
}

fn text(arena: &mut Vec<u8>, octets: &[u8]) -> Literal {
    let start = arena.len();
    arena.extend_from_slice(octets);
    Literal {
        value: Span {
            start,
            end: arena.len(),
        },
        huffman: false,
    }
}

fn set_capacity(capacity: u64) -> Vec<u8> {
    emit_all(
        EncoderInstruction::SetCapacity(capacity)
            .emitter(&[], false)
            .unwrap(),
    )
}

/// Insert with Literal Name, Huffman-coded or not.
fn insert(name: &str, value: &str, huffman: bool) -> Vec<u8> {
    let mut arena = Vec::new();
    let name = text(&mut arena, name.as_bytes());
    let value = text(&mut arena, value.as_bytes());
    emit_all(
        EncoderInstruction::InsertWithLiteralName { name, value }
            .emitter(&arena, huffman)
            .unwrap(),
    )
}

/// Insert with Name Reference.
fn insert_ref(is_static: bool, index: u64, value: &str) -> Vec<u8> {
    let mut arena = Vec::new();
    let value = text(&mut arena, value.as_bytes());
    emit_all(
        EncoderInstruction::InsertWithNameRef {
            is_static,
            index,
            value,
        }
        .emitter(&arena, false)
        .unwrap(),
    )
}

fn duplicate(index: u64) -> Vec<u8> {
    emit_all(
        EncoderInstruction::Duplicate(index)
            .emitter(&[], false)
            .unwrap(),
    )
}

/// The dynamic table, newest entry first.
fn table(decoder: &memory::VecDecoder) -> Vec<(String, String)> {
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

/// A field section: the prefix for `at` under `max` capacity, then parts.
fn section(at: Base, max: usize, parts: &[Section], arena: &[u8]) -> Vec<u8> {
    let prefix = Prefix::of(at, max as u64 / ENTRY_OVERHEAD).unwrap();
    let mut out = emit_all(Section::Prefix(prefix).emitter(&[], false).unwrap());
    for part in parts {
        out.extend(emit_all(part.emitter(arena, false).unwrap()));
    }
    out
}

fn decode(
    decoder: &mut memory::VecDecoder,
    stream: u64,
    section: &[u8],
) -> (Outcome, Vec<(String, String)>) {
    let mut out = memory::lines(1 << 16);
    let outcome = decoder.decode_section(stream, section, &mut out);
    let lines = (0..out.len())
        .map(|index| {
            let row = out.row(index).expect("row");
            let octets = out.octets(index);
            (
                String::from_utf8(octets[..row.name].to_vec()).expect("name"),
                String::from_utf8(octets[row.name..].to_vec()).expect("value"),
            )
        })
        .collect();
    (outcome, lines)
}

// ===== dynamic.rs: the table (RFC 9204 section 3.2) =====

// h3 test_table_size_is_sum_of_its_entries, field.rs
// test_field_size_is_offset_by_32: the size of the table is the sum of its
// entries' sizes, each its name and value lengths plus 32 (section 3.2.1).
#[test]
fn table_size_is_the_sum_of_entry_sizes() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("Name", "Value", false)).unwrap();
    apply(&mut decoder, &insert("Another-Name", "", true)).unwrap();
    assert_eq!(decoder.table().size(), 4 + 5 + 12 + 2 * 32);
    assert_eq!(
        table(&decoder),
        pairs(&[("Another-Name", ""), ("Name", "Value")])
    );
}

// h3 test_try_set_too_large_maximum_table_size: a capacity above the
// SETTINGS_QPACK_MAX_TABLE_CAPACITY the decoder sent is
// QPACK_ENCODER_STREAM_ERROR (sections 3.2.3 and 4.3.1).
#[test]
fn capacity_above_the_maximum_is_an_encoder_stream_error() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    assert_eq!(
        apply(&mut decoder, &set_capacity(TABLE_SIZE as u64 + 10)),
        Err(EncoderStreamError)
    );
}

// h3 test_maximum_table_size_can_reach_zero and _can_reach_maximum: zero
// and the maximum itself are valid capacities (section 4.3.1: "MUST NOT
// exceed"; section 3.2.2: zero is valid).
#[test]
fn capacity_may_be_zero_or_the_maximum() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &set_capacity(0)).unwrap();
    assert_eq!(decoder.capacity(), 0);
    apply(&mut decoder, &set_capacity(TABLE_SIZE as u64)).unwrap();
    assert_eq!(decoder.capacity(), TABLE_SIZE);
}

// h3 test_table_supports_duplicated_entries: duplicate entries MUST NOT be
// treated as an error (section 3.2), whether inserted twice or with
// Duplicate (section 4.3.4).
#[test]
fn duplicate_entries_are_not_an_error() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("Name", "Value", false)).unwrap();
    apply(&mut decoder, &insert("Name", "Value", false)).unwrap();
    apply(&mut decoder, &duplicate(0)).unwrap();
    assert_eq!(decoder.insert_count(), 3);
    assert_eq!(table(&decoder), pairs(&[("Name", "Value"); 3]));
}

// h3 test_add_field_fitting_free_space, test_add_field_reduce_free_space.
#[test]
fn an_insert_that_fits_takes_its_size() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("Name", "Value", false)).unwrap();
    assert_eq!(table(&decoder), pairs(&[("Name", "Value")]));
    assert_eq!(decoder.table().size() as u64, 4 + 5 + ENTRY_OVERHEAD);
}

// h3 test_add_field_drop_older_fields_to_have_enough_space: before an
// insert, entries are evicted oldest first until it fits (section 3.2.2).
#[test]
fn an_insert_evicts_the_oldest_until_it_fits() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("Name-A", "Value-A", false)).unwrap();
    apply(&mut decoder, &insert("Name-B", "Value-B", false)).unwrap();
    let full = decoder.table().size();
    apply(&mut decoder, &set_capacity(full as u64)).unwrap();
    apply(&mut decoder, &insert("Name-Large", "Value-Large", false)).unwrap();
    assert_eq!(table(&decoder), pairs(&[("Name-Large", "Value-Large")]));
    assert_eq!(decoder.insert_count(), 3);
}

// h3 test_try_add_field_larger_than_maximum_size: an entry larger than the
// capacity is QPACK_ENCODER_STREAM_ERROR (section 3.2.2).
#[test]
fn an_insert_larger_than_the_capacity_is_an_encoder_stream_error() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("Name-A", "Value-A", false)).unwrap();
    let size = decoder.table().size();
    apply(&mut decoder, &set_capacity(size as u64)).unwrap();
    assert_eq!(
        apply(&mut decoder, &insert("Name-Large", "Value-Large", false)),
        Err(EncoderStreamError)
    );
}

// h3 test_set_maximum_table_size_to_zero_clear_entries: reducing the
// capacity evicts entries until the size fits (sections 3.2.2 and 4.3.1);
// at zero the table is empty, and it can be restored.
#[test]
fn capacity_zero_clears_the_table_and_can_be_restored() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("Name", "Value", false)).unwrap();
    apply(&mut decoder, &insert("Name", "Value", false)).unwrap();
    apply(&mut decoder, &set_capacity(0)).unwrap();
    assert!(table(&decoder).is_empty());
    assert_eq!(decoder.table().size(), 0);
    apply(&mut decoder, &set_capacity(TABLE_SIZE as u64)).unwrap();
    apply(&mut decoder, &insert("Name", "Again", false)).unwrap();
    assert_eq!(table(&decoder), pairs(&[("Name", "Again")]));
    // Absolute indexes keep counting across the eviction (section 3.2.4).
    assert_eq!(decoder.insert_count(), 3);
}

// h3 test_eviction_is_fifo.
#[test]
fn eviction_is_oldest_first() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("Name-A", "Value-A", false)).unwrap();
    apply(&mut decoder, &insert("Name-B", "Value-B", false)).unwrap();
    let full = decoder.table().size();
    apply(&mut decoder, &set_capacity(full as u64)).unwrap();
    apply(&mut decoder, &insert("Name-C", "Value-C", false)).unwrap();
    assert_eq!(
        table(&decoder),
        pairs(&[("Name-C", "Value-C"), ("Name-B", "Value-B")])
    );
}

// h3 encoder_insert, insert_static, encoder_insertion_with_ref_tracks_both:
// what h3's encoder writes for a repeated field (Duplicate), a new value
// for a dynamic name (Insert with Name Reference, relative to the newest
// entry: section 4.3.2) and a new value for a static name.
#[test]
fn inserts_with_name_references_and_duplicates() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("Name-A", "Value-A", false)).unwrap();
    apply(&mut decoder, &insert("Name-B", "Value-B", false)).unwrap();
    // Duplicated { relative: 1 }: Name-A again.
    apply(&mut decoder, &duplicate(1)).unwrap();
    // InsertedWithNameRef { relative: 1 }: two back from the newest is B.
    apply(&mut decoder, &insert_ref(false, 1, "New Value-B")).unwrap();
    // relative 0: the newest, whose name is Name-B.
    apply(&mut decoder, &insert_ref(false, 0, "Newer Value-B")).unwrap();
    apply(&mut decoder, &insert("Name-C", "Value-C", true)).unwrap();
    // insert_static: index 15 is :method (Appendix A), index 1 is :path.
    apply(&mut decoder, &insert_ref(true, 15, "Value-B")).unwrap();
    apply(&mut decoder, &insert_ref(true, 1, "/baz")).unwrap();
    assert_eq!(
        table(&decoder),
        pairs(&[
            (":path", "/baz"),
            (":method", "Value-B"),
            ("Name-C", "Value-C"),
            ("Name-B", "Newer Value-B"),
            ("Name-B", "New Value-B"),
            ("Name-A", "Value-A"),
            ("Name-B", "Value-B"),
            ("Name-A", "Value-A"),
        ])
    );
}

// h3 encoder_does_not_evict_referenced, decoder side. Section 2.1.1: the
// encoder MUST NOT evict an entry it may still reference. A section that
// references one anyway names an evicted entry, which is
// QPACK_DECOMPRESSION_FAILED (section 2.2.3).
#[test]
fn a_reference_to_an_evicted_entry_fails_the_section() {
    let mut decoder = decoder(95, 0);
    apply(&mut decoder, &insert("foo", "bar", false)).unwrap();
    apply(&mut decoder, &insert_ref(false, 0, "quxx")).unwrap();
    // 38 + 39 = 77; a third entry of 38 evicts foo: bar (absolute 0).
    apply(&mut decoder, &insert_ref(false, 0, "baz")).unwrap();
    assert_eq!(table(&decoder), pairs(&[("foo", "baz"), ("foo", "quxx")]));
    let wire = section(
        Base {
            required: 3,
            base: 3,
        },
        95,
        &[Section::Indexed {
            is_static: false,
            index: 2,
        }],
        &[],
    );
    assert!(matches!(
        decode(&mut decoder, 4, &wire).0,
        Outcome::Failed(_)
    ));
    // The entries still in the table decode.
    let wire = section(
        Base {
            required: 3,
            base: 3,
        },
        95,
        &[
            Section::Indexed {
                is_static: false,
                index: 0,
            },
            Section::Indexed {
                is_static: false,
                index: 1,
            },
        ],
        &[],
    );
    assert_eq!(
        decode(&mut decoder, 8, &wire),
        (
            Outcome::Decoded { required: 3 },
            pairs(&[("foo", "baz"), ("foo", "quxx")])
        )
    );
}

// The same rule on the encoder stream: a Duplicate or a name reference of
// an evicted entry is QPACK_ENCODER_STREAM_ERROR (section 2.2.3).
#[test]
fn an_instruction_naming_an_evicted_entry_is_an_encoder_stream_error() {
    for instruction in [duplicate(2), insert_ref(false, 2, "v")] {
        let mut decoder = decoder(95, 0);
        apply(&mut decoder, &insert("foo", "bar", false)).unwrap();
        apply(&mut decoder, &insert_ref(false, 0, "quxx")).unwrap();
        apply(&mut decoder, &insert_ref(false, 0, "baz")).unwrap();
        assert_eq!(apply(&mut decoder, &instruction), Err(EncoderStreamError));
    }
}

// h3 blocked_stream_registered, unblock_stream_smaller/_larger, decoder
// side: a section whose Required Insert Count is past the insert count is
// held (section 2.1.2), and decodes once the inserts arrive.
#[test]
fn a_blocked_section_is_held_until_its_inserts_arrive() {
    let mut decoder = decoder(TABLE_SIZE, 2);
    apply(&mut decoder, &insert("foo1", "quxx", false)).unwrap();
    let wire = section(
        Base {
            required: 3,
            base: 3,
        },
        TABLE_SIZE,
        &[
            Section::Indexed {
                is_static: false,
                index: 0,
            },
            Section::Indexed {
                is_static: false,
                index: 2,
            },
        ],
        &[],
    );
    let Outcome::Blocked { required, at, .. } = decode(&mut decoder, 42, &wire).0 else {
        panic!("not held");
    };
    assert_eq!(required, 3);
    let mut out = memory::lines(1 << 16);
    apply(&mut decoder, &insert("foo2", "quxx", false)).unwrap();
    assert_eq!(decoder.resume(42, &wire[at..], &mut out), None);
    apply(&mut decoder, &insert("foo3", "quxx", false)).unwrap();
    assert_eq!(
        decoder.resume(42, &wire[at..], &mut out),
        Some(Outcome::Decoded { required: 3 })
    );
    assert_eq!(out.len(), 2);
}

// h3 no_insert_when_max_blocked_0 and no_insert_after_max_blocked_reached,
// decoder side: more blocked streams than SETTINGS_QPACK_BLOCKED_STREAMS
// is QPACK_DECOMPRESSION_FAILED (section 2.1.2).
#[test]
fn one_blocked_stream_past_the_setting_fails() {
    for allowed in [0, 2] {
        let mut decoder = decoder(TABLE_SIZE, allowed);
        let wire = section(
            Base {
                required: 1,
                base: 1,
            },
            TABLE_SIZE,
            &[Section::Indexed {
                is_static: false,
                index: 0,
            }],
            &[],
        );
        for stream in 0..allowed as u64 {
            assert!(
                matches!(
                    decode(&mut decoder, 4 * stream, &wire).0,
                    Outcome::Blocked { .. }
                ),
                "stream {stream} of {allowed}"
            );
        }
        assert!(
            matches!(
                decode(&mut decoder, 4 * allowed as u64, &wire).0,
                Outcome::Failed(_)
            ),
            "a blocked stream past {allowed}"
        );
    }
}

// ===== static_.rs: the static table (RFC 9204 Appendix A) =====

// h3 test_static_table_index_is_0_based, _is_full, _can_get_field,
// invalid_index.
#[test]
fn the_static_table_has_99_entries_from_index_0() {
    assert_eq!(static_entry(0), Some((&b":authority"[..], &b""[..])));
    assert_eq!(
        static_entry(98),
        Some((&b"x-frame-options"[..], &b"sameorigin"[..]))
    );
    assert_eq!(static_entry(99), None);
}

// h3 find_by_name, find.
#[test]
fn static_lookups() {
    assert_eq!(static_find_name(b"last-modified"), Some(10));
    assert_eq!(static_find_name(b"does-not-exist"), None);
    assert_eq!(static_find(b":method", b"GET"), Some(17));
    assert_eq!(static_find(b"foo", b"bar"), None);
}

// ===== block.rs: field line representations (RFC 9204 section 4.5) =====

fn representation(part: Section, arena: &[u8]) -> Representation {
    let wire = emit_all(part.emitter(arena, false).unwrap());
    let (found, used) = read_representation(&wire, 0, LIMITS).expect("representation");
    assert_eq!(used, wire.len(), "{part:?} read to its end");
    found
}

fn literal_text(found: Representation, wire_value: &[u8]) {
    let value = match found {
        Representation::NameReference { value, .. } | Representation::Literal { value, .. } => {
            value
        }
        Representation::Indexed(_) => panic!("not a literal"),
    };
    assert!(!value.huffman);
    assert_eq!(value.length, wire_value.len());
}

// h3 indexed_static, indexed_dynamic, indexed_with_postbase (sections
// 4.5.2 and 4.5.3).
#[test]
fn indexed_field_lines() {
    assert_eq!(
        representation(
            Section::Indexed {
                is_static: true,
                index: 42
            },
            &[]
        ),
        Representation::Indexed(Reference::Static(42))
    );
    assert_eq!(
        representation(
            Section::Indexed {
                is_static: false,
                index: 42
            },
            &[]
        ),
        Representation::Indexed(Reference::Relative(42))
    );
    assert_eq!(
        representation(Section::IndexedPostBase(42), &[]),
        Representation::Indexed(Reference::PostBase(42))
    );
}

// h3 literal_with_name_ref, literal_with_post_base_name_ref, literal
// (sections 4.5.4 to 4.5.6).
#[test]
fn literal_field_lines() {
    let mut arena = Vec::new();
    let foo = text(&mut arena, b"foo");
    let bar = text(&mut arena, b"bar");
    let found = representation(
        Section::LiteralWithNameRef {
            never_indexed: false,
            is_static: true,
            index: 42,
            value: foo,
        },
        &arena,
    );
    assert!(matches!(
        found,
        Representation::NameReference {
            never: false,
            name: Reference::Static(42),
            ..
        }
    ));
    literal_text(found, b"foo");
    let found = representation(
        Section::LiteralWithPostBaseName {
            never_indexed: true,
            index: 42,
            value: foo,
        },
        &arena,
    );
    assert!(matches!(
        found,
        Representation::NameReference {
            never: true,
            name: Reference::PostBase(42),
            ..
        }
    ));
    literal_text(found, b"foo");
    let found = representation(
        Section::LiteralWithLiteralName {
            never_indexed: false,
            name: foo,
            value: bar,
        },
        &arena,
    );
    let Representation::Literal { never, name, .. } = found else {
        panic!("{found:?}");
    };
    assert!(!never);
    assert_eq!(name.length, 3);
    literal_text(found, b"bar");
}

// ===== stream.rs: encoder and decoder instructions (sections 4.3, 4.4) =====

fn instruction(wire: &[u8]) -> Instruction {
    let (found, used) = read_instruction(wire, 0, LIMITS).expect("instruction");
    assert_eq!(used, wire.len());
    found
}

// h3 insert_with_name_ref, insert_without_name_ref, insert_duplicate,
// dynamic_table_size_update.
#[test]
fn encoder_instructions_read_back() {
    assert!(matches!(
        instruction(&insert_ref(true, 0, "value")),
        Instruction::InsertNameRef {
            name: Name::Static(0),
            value,
        } if value.length == 5
    ));
    assert!(matches!(
        instruction(&insert_ref(false, 22, "value")),
        Instruction::InsertNameRef {
            name: Name::Dynamic(22),
            value,
        } if value.length == 5
    ));
    assert!(matches!(
        instruction(&insert("key", "value", true)),
        Instruction::InsertLiteral { name, value }
            if name.length == 3 && value.length == 5 && name.huffman && value.huffman
    ));
    assert_eq!(instruction(&duplicate(42)), Instruction::Duplicate(42));
    assert_eq!(
        instruction(&set_capacity(1000)),
        Instruction::SetCapacity(1000)
    );
}

// h3 insert_count_increment, header_ack, stream_cancel.
#[test]
fn decoder_instructions_read_back() {
    for (sent, read) in [
        (
            DecoderInstruction::InsertCountIncrement(42),
            Feedback::Increment(42),
        ),
        (DecoderInstruction::SectionAck(42), Feedback::SectionAck(42)),
        (
            DecoderInstruction::StreamCancel(42),
            Feedback::StreamCancel(42),
        ),
        (
            DecoderInstruction::SectionAck(1 << 40),
            Feedback::SectionAck(1 << 40),
        ),
    ] {
        let wire = emit_all(sent.emitter().unwrap());
        assert_eq!(read_feedback(&wire, 0, LIMITS), Ok((read, wire.len())));
    }
    // Section 4.4.3: an increment of 0 is an error, so it is not written.
    assert!(
        DecoderInstruction::InsertCountIncrement(0)
            .emitter()
            .is_err()
    );
}

// ===== encoder.rs: what h3's encoder writes, decoded here =====

// h3 encode_static, encode_static_nameref, encode_dynamic_insert,
// encode_literal: each field as h3 encodes it into an empty table of
// TABLE_SIZE (or capacity 0 for encode_literal) decodes to the field.
#[test]
fn single_fields_as_h3_encodes_them() {
    // :method GET: Indexed static 17, no encoder octets.
    let mut fresh = decoder(TABLE_SIZE, 0);
    let wire = section(
        Base {
            required: 0,
            base: 0,
        },
        TABLE_SIZE,
        &[Section::Indexed {
            is_static: true,
            index: 17,
        }],
        &[],
    );
    assert_eq!(
        decode(&mut fresh, 1, &wire),
        (
            Outcome::Decoded { required: 0 },
            pairs(&[(":method", "GET")])
        )
    );
    // location /bar: insert with static name ref 12, then post-base 0.
    // foo bar: insert with literal name, then post-base 0.
    for (instruction, field) in [
        (insert_ref(true, 12, "/bar"), ("location", "/bar")),
        (insert("foo", "bar", false), ("foo", "bar")),
    ] {
        let mut fresh = decoder(TABLE_SIZE, 0);
        apply(&mut fresh, &instruction).unwrap();
        let wire = section(
            Base {
                required: 1,
                base: 0,
            },
            TABLE_SIZE,
            &[Section::IndexedPostBase(0)],
            &[],
        );
        assert_eq!(
            decode(&mut fresh, 1, &wire),
            (Outcome::Decoded { required: 1 }, pairs(&[field]))
        );
    }
    // Capacity 0: a literal with a literal name.
    let mut empty = memory::decoder(0, 0, 8, LIMITS, Excess::Reject).unwrap();
    let mut arena = Vec::new();
    let name = text(&mut arena, b"foo");
    let value = text(&mut arena, b"bar");
    let wire = section(
        Base {
            required: 0,
            base: 0,
        },
        0,
        &[Section::LiteralWithLiteralName {
            never_indexed: false,
            name,
            value,
        }],
        &arena,
    );
    assert_eq!(
        decode(&mut empty, 1, &wire),
        (Outcome::Decoded { required: 0 }, pairs(&[("foo", "bar")]))
    );
}

// h3 encode_literal_postbase_nameref: at capacity 63 h3 inserts foo: bar
// (38 octets), then has no room for foo: quxx, so sends it as a literal
// with a post-Base name reference to the entry it just inserted.
#[test]
fn literal_with_post_base_name_as_h3_encodes_it() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &set_capacity(63)).unwrap();
    apply(&mut decoder, &insert("foo", "bar", false)).unwrap();
    let mut arena = Vec::new();
    let quxx = text(&mut arena, b"quxx");
    let wire = section(
        Base {
            required: 1,
            base: 0,
        },
        TABLE_SIZE,
        &[
            Section::IndexedPostBase(0),
            Section::LiteralWithPostBaseName {
                never_indexed: false,
                index: 0,
                value: quxx,
            },
        ],
        &arena,
    );
    assert_eq!(
        decode(&mut decoder, 1, &wire),
        (
            Outcome::Decoded { required: 1 },
            pairs(&[("foo", "bar"), ("foo", "quxx")])
        )
    );
}

// h3 encode_with_header_block: four entries foo1..foo4 in the table, then
// h3 encodes five fields with three inserts and the prefix (required 7,
// base 4) and the representations it asserts.
#[test]
fn a_mixed_section_as_h3_encodes_it() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    for index in 1..5 {
        apply(
            &mut decoder,
            &insert(&format!("foo{index}"), &format!("bar{index}"), false),
        )
        .unwrap();
    }
    // Dynamic name ref relative 1 from the newest (foo4) is foo3.
    apply(&mut decoder, &insert_ref(false, 1, "new bar3")).unwrap();
    apply(&mut decoder, &insert_ref(true, 15, "staticnameref")).unwrap();
    apply(&mut decoder, &insert("newfoo", "newbar", false)).unwrap();
    let wire = section(
        Base {
            required: 7,
            base: 4,
        },
        TABLE_SIZE,
        &[
            Section::Indexed {
                is_static: true,
                index: 17,
            },
            Section::Indexed {
                is_static: false,
                index: 3,
            },
            Section::IndexedPostBase(0),
            Section::IndexedPostBase(1),
            Section::IndexedPostBase(2),
        ],
        &[],
    );
    assert_eq!(
        decode(&mut decoder, 1, &wire),
        (
            Outcome::Decoded { required: 7 },
            pairs(&[
                (":method", "GET"),
                ("foo1", "bar1"),
                ("foo3", "new bar3"),
                (":method", "staticnameref"),
                ("newfoo", "newbar"),
            ])
        )
    );
}

// ===== prefix_int.rs: prefixed integers (RFC 9204 section 4.1.1) =====

// h3 codec_5_bits with QPACK's 5-bit prefix instruction, Set Dynamic Table
// Capacity (001xxxxx): h3's continuation octets read to the same values.
#[test]
fn five_bit_prefix_integers() {
    for (value, continuation) in [
        (10u64, &[0b0010_1010][..]),
        (0, &[0b0010_0000]),
        (1337, &[0b0011_1111, 154, 10]),
        (31, &[0b0011_1111, 0]),
    ] {
        assert_eq!(
            read_instruction(continuation, 0, LIMITS),
            Ok((Instruction::SetCapacity(value), continuation.len())),
            "{value}"
        );
        // What this crate writes reads back to the value.
        assert_eq!(
            instruction(&set_capacity(value)),
            Instruction::SetCapacity(value)
        );
    }
}

// h3 number_never_ends_with_0x80 with a 4-bit prefix: Indexed Field Line
// with Post-Base Index (0001xxxx), 15 + 0 + 1 * 128 = 143.
#[test]
fn four_bit_prefix_with_a_zero_continuation_octet() {
    assert_eq!(
        read_representation(&[0b0001_1111, 128, 1], 0, LIMITS),
        Ok((Representation::Indexed(Reference::PostBase(143)), 3))
    );
}

// h3 overflow, overflow2, allow_62_bit, codec_5_bits' 2^63 + 30: values
// past 62 bits. Section 4.1.1 requires decoding up to 62 bits and leaves
// larger ones to the implementation; h3 reads up to 64 bits, this crate
// refuses past 2^62 - 1 (decoder.rs VALUE_MAX). Both are allowed.
#[test]
fn integers_past_62_bits_are_refused() {
    // 2^62 - 1 in a 5-bit prefix reads.
    let mut most = Vec::new();
    support::integer(0x20, 5, (1 << 62) - 1, &mut most);
    assert_eq!(
        read_instruction(&most, 0, LIMITS),
        Ok((Instruction::SetCapacity((1 << 62) - 1), most.len()))
    );
    for wire in [
        // 2^62 in a 5-bit prefix.
        {
            let mut wire = Vec::new();
            support::integer(0x20, 5, 1 << 62, &mut wire);
            wire
        },
        // overflow2: h3's octets after a 5-bit prefix.
        vec![0x3f, 225, 255, 255, 255, 255, 255, 255, 255, 255, 1],
        // codec_5_bits: 2^63 + 30.
        vec![0x3f, 255, 255, 255, 255, 255, 255, 255, 255, 127],
    ] {
        assert_eq!(
            read_instruction(&wire, 0, LIMITS),
            Err(Fail::OverLimit),
            "{wire:02x?}"
        );
    }
}

// ===== prefix_string: string literals (RFC 9204 section 4.1.2) =====

// h3 codec_6: "name without ref" Huffman-coded behind Insert with Literal
// Name's 5-bit length (01 H xxxxx), h3's octets.
#[test]
fn huffman_name_from_h3() {
    let mut wire = vec![
        0b0110_1100,
        168,
        116,
        149,
        79,
        6,
        76,
        231,
        181,
        42,
        88,
        89,
        127,
    ];
    wire.extend_from_slice(&[0x01, b'v']);
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &wire).unwrap();
    assert_eq!(table(&decoder), pairs(&[("name without ref", "v")]));
}

// h3 codec_8 and codec_8_empty: Huffman values behind a 7-bit length.
#[test]
fn huffman_values_from_h3() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    // Insert with static Name Reference 0 (:authority).
    let mut wire = vec![
        0xc0,
        0b1000_1010,
        168,
        116,
        149,
        79,
        6,
        76,
        234,
        88,
        89,
        127,
    ];
    wire.extend_from_slice(&[0xc0, 0b1000_0000]);
    apply(&mut decoder, &wire).unwrap();
    assert_eq!(
        table(&decoder),
        pairs(&[(":authority", ""), (":authority", "name with ref")])
    );
}

// h3 decode_non_huffman and decode_too_short.
#[test]
fn plain_strings_and_cut_strings() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &[0b0100_0011, b'b', b'a', b'r', 0x00]).unwrap();
    assert_eq!(table(&decoder), pairs(&[("bar", "")]));
    assert_eq!(
        read_instruction(&[0b0100_0011, b'b', b'a'], 0, LIMITS),
        Err(Fail::Truncated)
    );
}

// ===== decoder.rs: h3's decoder tests =====
//
// h3's decoder also writes Insert Count Increments after each insert;
// writing decoder instructions is the engine's (crates/engines/http3), so here
// the check is the table and the decoded fields.

/// A table holding foo1: bar .. fooN: bar, as h3's
/// `build_table_with_size(n)`, under capacity TABLE_SIZE.
fn foo_table(entries: usize, blocked: usize) -> memory::VecDecoder {
    let mut decoder = decoder(TABLE_SIZE, blocked);
    for index in 1..=entries {
        apply(&mut decoder, &insert(&format!("foo{index}"), "bar", false)).unwrap();
    }
    decoder
}

fn foo(index: usize) -> (String, String) {
    (format!("foo{index}"), "bar".to_owned())
}

// h3 test_header_too_long: a section whose fields are past the decoder's
// limit is refused (RFC 9114 section 4.2.2 bounds the field section).
#[test]
fn h3_decoder_header_too_long() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    let mut arena = Vec::new();
    let name = text(&mut arena, b"trailer");
    let value = text(&mut arena, b"value");
    let wire = section(
        Base {
            required: 0,
            base: 0,
        },
        TABLE_SIZE,
        &[Section::LiteralWithLiteralName {
            never_indexed: false,
            name,
            value,
        }],
        &arena,
    );
    let mut small = memory::lines(2);
    assert_eq!(
        decoder.decode_section(4, &wire, &mut small),
        Outcome::TooLarge
    );
}

// h3 test_insert_field_with_name_ref_into_dynamic_table,
// test_insert_field_without_name_ref (sections 4.3.2 and 4.3.3).
#[test]
fn h3_decoder_inserts() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert_ref(true, 1, "serial value")).unwrap();
    apply(&mut decoder, &insert("key", "value", true)).unwrap();
    assert_eq!(
        table(&decoder),
        pairs(&[("key", "value"), (":path", "serial value")])
    );
    assert_eq!(decoder.insert_count(), 2);
}

// h3 test_insert_field_with_wrong_name_index_from_static_table and
// _from_dynamic_table: an index past the static table (section 3.1) or
// the dynamic table (section 3.2.4) is QPACK_ENCODER_STREAM_ERROR
// (section 4.3.2).
#[test]
fn h3_decoder_insert_with_a_bad_name_index() {
    for instruction in [insert_ref(true, 3000, ""), insert_ref(false, 3000, "")] {
        let mut decoder = decoder(TABLE_SIZE, 0);
        assert_eq!(apply(&mut decoder, &instruction), Err(EncoderStreamError));
        assert_eq!(decoder.insert_count(), 0);
    }
}

// h3 test_duplicate_field: Duplicate 1 of two empty entries (section
// 4.3.4).
#[test]
fn h3_decoder_duplicate() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &insert("", "", false)).unwrap();
    apply(&mut decoder, &insert("", "", false)).unwrap();
    apply(&mut decoder, &duplicate(1)).unwrap();
    assert_eq!(decoder.insert_count(), 3);
    assert_eq!(table(&decoder), pairs(&[("", ""); 3]));
}

// h3 test_dynamic_table_size_update (section 4.3.1).
#[test]
fn h3_decoder_set_capacity() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    apply(&mut decoder, &set_capacity(25)).unwrap();
    assert_eq!(decoder.capacity(), 25);
    assert_eq!(decoder.insert_count(), 0);
}

// h3 enc_recv_buf_too_short and enc_recv_accepts_truncated_messages: an
// encoder stream cut inside an instruction applies nothing of it and
// leaves its octets for later (section 4.3: instructions may be split
// across reads); complete ones before it are applied.
#[test]
fn h3_decoder_cut_instructions_wait() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    assert_eq!(decoder.encoder_stream(&[]), Ok(0));
    assert_eq!(decoder.encoder_stream(&[0b1000_0000]), Ok(0));
    let first = insert("keyfoobarbaz", "value", false);
    assert_eq!(decoder.encoder_stream(&first[..2]), Ok(0));
    assert_eq!(decoder.encoder_stream(&first[..first.len() - 1]), Ok(0));
    assert_eq!(decoder.insert_count(), 0);
    let mut both = first.clone();
    both.extend(insert("keyfoobarbaz2", "value", false));
    assert_eq!(
        decoder.encoder_stream(&both[..both.len() - 1]),
        Ok(first.len())
    );
    assert_eq!(table(&decoder), pairs(&[("keyfoobarbaz", "value")]));
}

// h3 largest_ref_too_big: a Required Insert Count of 8 with no inserts.
// h3 fails the section; RFC 9204 section 2.1.2 blocks the stream when the
// decoder allows blocked streams, and fails it when it allows none.
#[test]
fn h3_decoder_required_insert_count_ahead() {
    let wire = section(
        Base {
            required: 8,
            base: 8,
        },
        TABLE_SIZE,
        &[],
        &[],
    );
    let mut none = decoder(TABLE_SIZE, 0);
    assert!(matches!(decode(&mut none, 4, &wire).0, Outcome::Failed(_)));
    let mut some = decoder(TABLE_SIZE, 1);
    assert!(matches!(
        decode(&mut some, 4, &wire).0,
        Outcome::Blocked { required: 8, .. }
    ));
}

// h3 decode_indexed_header_field: base 2, relative 0 and 1, static 18.
#[test]
fn h3_decoder_indexed() {
    let mut decoder = foo_table(2, 0);
    let wire = section(
        Base {
            required: 2,
            base: 2,
        },
        TABLE_SIZE,
        &[
            Section::Indexed {
                is_static: false,
                index: 0,
            },
            Section::Indexed {
                is_static: false,
                index: 1,
            },
            Section::Indexed {
                is_static: true,
                index: 18,
            },
        ],
        &[],
    );
    let (outcome, lines) = decode(&mut decoder, 4, &wire);
    assert_eq!(outcome, Outcome::Decoded { required: 2 });
    assert_eq!(
        lines,
        [foo(2), foo(1), (":method".to_owned(), "HEAD".to_owned())]
    );
}

// h3 decode_post_base_indexed: four entries, base 2, relative 0 then
// post-Base 0 and 1.
#[test]
fn h3_decoder_post_base_indexed() {
    let mut decoder = foo_table(4, 0);
    let wire = section(
        Base {
            required: 4,
            base: 2,
        },
        TABLE_SIZE,
        &[
            Section::Indexed {
                is_static: false,
                index: 0,
            },
            Section::IndexedPostBase(0),
            Section::IndexedPostBase(1),
        ],
        &[],
    );
    let (outcome, lines) = decode(&mut decoder, 4, &wire);
    assert_eq!(outcome, Outcome::Decoded { required: 4 });
    assert_eq!(lines, [foo(2), foo(3), foo(4)]);
}

// h3 decode_name_ref_header_field and decode_post_base_name_ref_header_field:
// required 2, base 2 over four entries; a dynamic name reference relative
// 1 (foo1), a static one (18, :method), and a post-Base name 0 (foo3).
//
// The first section references only absolute 0, so the lowest Required
// Insert Count that decodes it is 1, and h3 sends 2. RFC 9204 section
// 2.2.1: a decoder MAY treat a larger count than expected as
// QPACK_DECOMPRESSION_FAILED. This crate makes that a setting (`Excess`);
// under Reject it fails, under Accept it decodes.
#[test]
fn h3_decoder_name_references() {
    let mut decoder = foo_table(4, 0);
    let mut accepting = memory::decoder(TABLE_SIZE, 0, 8, LIMITS, Excess::Accept).expect("decoder");
    apply(&mut accepting, &set_capacity(TABLE_SIZE as u64)).unwrap();
    for index in 1..=4 {
        apply(
            &mut accepting,
            &insert(&format!("foo{index}"), "bar", false),
        )
        .unwrap();
    }
    let mut arena = Vec::new();
    let bar1 = text(&mut arena, b"new bar1");
    let put = text(&mut arena, b"PUT");
    let bar3 = text(&mut arena, b"new bar3");
    let wire = section(
        Base {
            required: 2,
            base: 2,
        },
        TABLE_SIZE,
        &[
            Section::LiteralWithNameRef {
                never_indexed: false,
                is_static: false,
                index: 1,
                value: bar1,
            },
            Section::LiteralWithNameRef {
                never_indexed: false,
                is_static: true,
                index: 18,
                value: put,
            },
        ],
        &arena,
    );
    assert_eq!(
        decode(&mut accepting, 4, &wire),
        (
            Outcome::Decoded { required: 2 },
            pairs(&[("foo1", "new bar1"), (":method", "PUT")])
        )
    );
    assert!(matches!(
        decode(&mut foo_table(4, 0), 4, &wire).0,
        Outcome::Failed(_)
    ));
    // h3 writes Required Insert Count 2 with a post-Base reference to
    // absolute 2, the third entry. RFC 9204 section 2.2.3: an absolute
    // index at or past the Required Insert Count MUST be treated as
    // QPACK_DECOMPRESSION_FAILED. h3 decodes it; that is a bug in h3.
    let wire = section(
        Base {
            required: 2,
            base: 2,
        },
        TABLE_SIZE,
        &[Section::LiteralWithPostBaseName {
            never_indexed: false,
            index: 0,
            value: bar3,
        }],
        &arena,
    );
    assert!(matches!(
        decode(&mut decoder, 8, &wire).0,
        Outcome::Failed(_)
    ));
    // With the Required Insert Count the reference needs, it decodes.
    let wire = section(
        Base {
            required: 3,
            base: 2,
        },
        TABLE_SIZE,
        &[Section::LiteralWithPostBaseName {
            never_indexed: false,
            index: 0,
            value: bar3,
        }],
        &arena,
    );
    assert_eq!(
        decode(&mut foo_table(4, 0), 12, &wire),
        (
            Outcome::Decoded { required: 3 },
            pairs(&[("foo3", "new bar3")])
        )
    );
}

// h3 decode_without_name_ref_header_field.
#[test]
fn h3_decoder_literal() {
    let mut decoder = decoder(TABLE_SIZE, 0);
    let mut arena = Vec::new();
    let name = text(&mut arena, b"foo");
    let value = text(&mut arena, b"bar");
    let wire = section(
        Base {
            required: 0,
            base: 0,
        },
        TABLE_SIZE,
        &[Section::LiteralWithLiteralName {
            never_indexed: false,
            name,
            value,
        }],
        &arena,
    );
    assert_eq!(
        decode(&mut decoder, 4, &wire),
        (Outcome::Decoded { required: 0 }, pairs(&[("foo", "bar")]))
    );
}

// h3 decode_single_pass_encoded: base 0, every entry post-Base.
#[test]
fn h3_decoder_single_pass() {
    let mut decoder = foo_table(4, 0);
    let wire = section(
        Base {
            required: 4,
            base: 0,
        },
        TABLE_SIZE,
        &[
            Section::IndexedPostBase(0),
            Section::IndexedPostBase(1),
            Section::IndexedPostBase(2),
            Section::IndexedPostBase(3),
        ],
        &[],
    );
    let (outcome, lines) = decode(&mut decoder, 4, &wire);
    assert_eq!(outcome, Outcome::Decoded { required: 4 });
    assert_eq!(lines, [foo(1), foo(2), foo(3), foo(4)]);
}
