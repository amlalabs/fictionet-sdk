//! The HPACK context against a model of the spec's table operations
//! (`Hpack.insertEntry`, `Hpack.evictTo`, `Hpack.step`).

use crate::hpack::{DecodeError, Fields, Table};
use fictionet_codec::emit::Emit;
use fictionet_codec::parse::Span;
use fictionet_proto_hpack::hpack::{Indexing, Literal, Name, Representation, static_entry};
use std::vec;
use std::vec::Vec;

type Field = (Vec<u8>, Vec<u8>);

fn size(field: &Field) -> usize {
    field.0.len() + field.1.len() + 32
}

/// The spec's dynamic table, newest first.
#[derive(Clone, Default)]
struct Model {
    table: Vec<Field>,
    max: usize,
}

impl Model {
    /// `evictTo`: the longest newest-first prefix that fits.
    fn evict_to(&mut self, max: usize) {
        let mut kept = 0;
        let mut total = 0;
        for field in &self.table {
            if total + size(field) > max {
                break;
            }
            total += size(field);
            kept += 1;
        }
        self.table.truncate(kept);
    }

    /// `insertEntry`.
    fn insert(&mut self, field: Field) {
        if size(&field) > self.max {
            self.table.clear();
        } else {
            self.evict_to(self.max - size(&field));
            self.table.insert(0, field);
        }
    }
}

/// A block from representations, with string literals laid out in `text`.
fn block(representations: &[Representation], text: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for representation in representations {
        let Ok(mut put) = representation.emitter(text) else {
            panic!("emittable")
        };
        let mut room = [0u8; 4096];
        let (written, done) = put.emit(&mut room);
        assert!(done);
        out.extend_from_slice(&room[..written]);
    }
    out
}

/// Literal fields with incremental indexing for `fields`.
fn literals(fields: &[Field], indexing: Indexing) -> Vec<u8> {
    let mut text = Vec::new();
    let mut representations = Vec::new();
    for (name, value) in fields {
        let name_start = text.len();
        text.extend_from_slice(name);
        let value_start = text.len();
        text.extend_from_slice(value);
        representations.push(Representation::Literal {
            name: Name::Literal(Literal {
                value: Span {
                    start: name_start,
                    end: value_start,
                },
                huffman: false,
            }),
            value: Literal {
                value: Span {
                    start: value_start,
                    end: text.len(),
                },
                huffman: false,
            },
            indexing,
        });
    }
    block(&representations, &text)
}

fn decoded(fields: &Fields) -> Vec<Field> {
    (0..fields.len())
        .map(|index| {
            let (name, value) = fields.field(index);
            (name.to_vec(), value.to_vec())
        })
        .collect()
}

/// The dynamic table as the decoder sees it: each entry read back by an
/// indexed representation, newest first.
fn table_contents(table: &mut Table) -> Vec<Field> {
    let mut contents = Vec::new();
    for index in 0..table.len() as u64 {
        let wire = block(&[Representation::Indexed(62 + index)], &[]);
        let mut out = Fields::with_budget(1 << 16);
        assert_eq!(table.decode(&wire, &mut out), Ok(()));
        contents.extend(decoded(&out));
    }
    contents
}

/// A deterministic stream of field names and values of varied lengths.
fn fields(seed: u64, count: usize) -> Vec<Field> {
    let mut state = seed;
    let mut next = move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as usize
    };
    (0..count)
        .map(|_| {
            let name_length = 1 + next() % 20;
            let value_length = next() % 120;
            let name = (0..name_length)
                .map(|i| b'a' + ((i + next()) % 26) as u8)
                .collect();
            let value = (0..value_length)
                .map(|i| b' ' + ((i * 7 + next()) % 90) as u8)
                .collect();
            (name, value)
        })
        .collect()
}

#[test]
fn literal_fields_decode_and_the_table_matches_the_spec() {
    for seed in 0..20 {
        let max = 64 + (seed as usize * 97) % 1000;
        let Some(mut table) = Table::new(4096, max) else {
            panic!("limit within room")
        };
        let mut model = Model {
            table: Vec::new(),
            max,
        };
        for round in 0..6 {
            let batch = fields(seed * 31 + round, 1 + (round as usize % 4));
            let wire = literals(&batch, Indexing::Incremental);
            let mut out = Fields::with_budget(1 << 16);
            assert_eq!(table.decode(&wire, &mut out), Ok(()));
            assert_eq!(decoded(&out), batch);
            for field in batch {
                model.insert(field);
            }
            let model_size: usize = model.table.iter().map(size).sum();
            assert_eq!(table.size(), model_size);
            assert!(table.size() <= table.max_size());
            assert_eq!(table_contents(&mut table), model.table);
        }
    }
}

#[test]
fn fields_not_indexed_leave_the_table() {
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    let batch = fields(7, 3);
    for indexing in [Indexing::Without, Indexing::Never] {
        let mut out = Fields::with_budget(1 << 16);
        assert_eq!(table.decode(&literals(&batch, indexing), &mut out), Ok(()));
        assert_eq!(decoded(&out), batch);
        let never = matches!(indexing, Indexing::Never);
        assert!((0..out.len()).all(|i| out.row(i).is_some_and(|row| row.never == never)));
        assert_eq!(table.len(), 0);
    }
}

#[test]
fn static_indices_name_the_codec_table() {
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    for index in 1..=61u64 {
        let mut out = Fields::with_budget(1 << 16);
        let wire = block(&[Representation::Indexed(index)], &[]);
        assert_eq!(table.decode(&wire, &mut out), Ok(()));
        let Some((name, value)) = static_entry(index) else {
            panic!("static")
        };
        assert_eq!(decoded(&out), vec![(name.to_vec(), value.to_vec())]);
    }
    // An index past the empty dynamic table names nothing.
    let mut out = Fields::with_budget(1 << 16);
    let wire = block(&[Representation::Indexed(62)], &[]);
    assert_eq!(table.decode(&wire, &mut out), Err(DecodeError::Compression));
}

#[test]
fn size_updates_obey_the_limit_and_come_first() {
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    let mut out = Fields::with_budget(1 << 16);
    let over = block(&[Representation::SizeUpdate(4097)], &[]);
    assert_eq!(table.decode(&over, &mut out), Err(DecodeError::Compression));
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    let mut late = literals(&fields(3, 1), Indexing::Without);
    late.extend(block(&[Representation::SizeUpdate(100)], &[]));
    assert_eq!(table.decode(&late, &mut out), Err(DecodeError::Compression));
}

#[test]
fn a_lowered_limit_must_be_signalled_first() {
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    let batch = fields(11, 4);
    let mut out = Fields::with_budget(1 << 16);
    assert_eq!(
        table.decode(&literals(&batch, Indexing::Incremental), &mut out),
        Ok(())
    );
    assert!(table.set_limit(1000));
    assert!(table.set_limit(2000));
    assert_eq!(table.pending_min(), Some(1000));
    // Without the update the block is an error.
    let Some(mut copy) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    assert_eq!(
        copy.decode(&literals(&batch, Indexing::Incremental), &mut out),
        Ok(())
    );
    assert!(copy.set_limit(1000));
    assert_eq!(
        copy.decode(&literals(&batch, Indexing::Without), &mut out),
        Err(DecodeError::Compression)
    );
    // An update above the smallest limit since does not meet it.
    let mut wire = block(&[Representation::SizeUpdate(1500)], &[]);
    wire.extend(literals(&batch, Indexing::Without));
    assert_eq!(table.decode(&wire, &mut out), Err(DecodeError::Compression));
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    assert_eq!(
        table.decode(&literals(&batch, Indexing::Incremental), &mut out),
        Ok(())
    );
    assert!(table.set_limit(1000));
    let mut wire = block(&[Representation::SizeUpdate(900)], &[]);
    wire.extend(literals(&batch, Indexing::Without));
    assert_eq!(table.decode(&wire, &mut out), Ok(()));
    assert_eq!(table.pending_min(), None);
    assert_eq!(table.max_size(), 900);
    assert!(table.size() <= 900);
}

#[test]
fn fields_over_the_budget_are_refused() {
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    let batch = fields(5, 6);
    let total: usize = batch.iter().map(size).sum();
    let mut enough = Fields::with_budget(total);
    assert_eq!(
        table.decode(&literals(&batch, Indexing::Without), &mut enough),
        Ok(())
    );
    let mut short = Fields::with_budget(total - 1);
    assert_eq!(
        table.decode(&literals(&batch, Indexing::Without), &mut short),
        Err(DecodeError::TooLarge)
    );
}

#[test]
fn huffman_text_decodes_like_plain_text() {
    use fictionet_proto_huffman::huffman::{Encode, encoded_len};
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid")
    };
    for (name, value) in fields(9, 8) {
        let mut text = Vec::new();
        for plain in [&name, &value] {
            let mut coded = vec![0u8; encoded_len(plain)];
            let mut put = Encode::new(plain);
            let (written, done) = put.emit(&mut coded);
            assert!(done);
            assert_eq!(written, coded.len());
            text.push(coded);
        }
        let joined: Vec<u8> = text.concat();
        let wire = block(
            &[Representation::Literal {
                name: Name::Literal(Literal {
                    value: Span {
                        start: 0,
                        end: text[0].len(),
                    },
                    huffman: true,
                }),
                value: Literal {
                    value: Span {
                        start: text[0].len(),
                        end: joined.len(),
                    },
                    huffman: true,
                },
                indexing: Indexing::Without,
            }],
            &joined,
        );
        let mut out = Fields::with_budget(1 << 16);
        assert_eq!(table.decode(&wire, &mut out), Ok(()));
        assert_eq!(decoded(&out), vec![(name, value)]);
    }
}

/// RFC 7541 section 4.2: a limit above the table's storage is refused and
/// changes nothing; a raise within it lets the peer grow the table, which
/// then decodes and evicts as the model does.
#[test]
fn a_limit_past_the_storage_is_refused() {
    let Some(mut table) = Table::new(2048, 1024) else {
        panic!("valid")
    };
    assert!(!table.set_limit(2049));
    assert_eq!(table.limit(), 1024);
    assert_eq!(table.max_size(), 1024);
    assert_eq!(table.pending_min(), None);
    // The peer cannot use a size the refused limit would have allowed.
    let mut out = Fields::with_budget(1 << 16);
    let too_big = block(&[Representation::SizeUpdate(2049)], &[]);
    assert_eq!(
        table.decode(&too_big, &mut out),
        Err(DecodeError::Compression)
    );
    let Some(mut table) = Table::new(2048, 1024) else {
        panic!("valid")
    };
    assert!(table.set_limit(2048));
    let batch = fields(21, 40);
    let mut wire = block(&[Representation::SizeUpdate(2048)], &[]);
    wire.extend(literals(&batch, Indexing::Incremental));
    assert_eq!(table.decode(&wire, &mut out), Ok(()));
    assert_eq!(decoded(&out), batch);
    let mut model = Model {
        table: Vec::new(),
        max: 2048,
    };
    for field in &batch {
        model.insert(field.clone());
    }
    assert_eq!(table.max_size(), 2048);
    assert_eq!(table.len(), model.table.len());
    assert_eq!(table.size(), model.table.iter().map(size).sum::<usize>());
    // Each kept entry reads back as the model's, newest first.
    for (index, field) in model.table.iter().enumerate() {
        let indexed = block(&[Representation::Indexed(62 + index as u64)], &[]);
        assert_eq!(table.decode(&indexed, &mut out), Ok(()));
        assert_eq!(decoded(&out), vec![field.clone()]);
    }
}
