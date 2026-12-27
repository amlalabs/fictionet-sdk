//! A QPACK encoder for the interop files, made of this crate's emitters:
//! `EncoderInstruction::emitter` for the encoder stream and
//! `Section::emitter` for field sections, with `Prefix::of` for the
//! section prefix. The choices (what to insert, when to use post-Base
//! references, when to Huffman-code) are this harness's; the RFC permits
//! each of them, and the decoders under test must read them all.
//!
//! It runs in immediate-ack mode: every section and insert counts as
//! acknowledged once written, so the only entries it must not evict are
//! those the section being encoded references (RFC 9204 section 2.1.1).

use fictionet_codec::emit::Emit;
use fictionet_codec::parse::Span;
use fictionet_proto_hpack::hpack::Literal;
use fictionet_proto_qpack::qpack::{
    Base, ENTRY_OVERHEAD, EncoderInstruction, Prefix, Section, static_find, static_find_name,
};

use super::Field;

/// Writes an emitter whole.
pub fn emit_all(mut put: impl Emit) -> Vec<u8> {
    let mut out = Vec::new();
    let mut room = [0u8; 256];
    loop {
        let (written, done) = put.emit(&mut room);
        out.extend_from_slice(&room[..written]);
        if done {
            return out;
        }
        assert!(
            written > 0,
            "an emitter that writes nothing and is not done"
        );
    }
}

/// Where one field line of a section comes from.
enum Plan {
    Static(u64),
    StaticName(u64),
    Dynamic(u64),
    DynamicName(u64),
    Literal,
}

pub struct Encoder {
    /// The negotiated maximum and the capacity set on the encoder stream.
    capacity: u64,
    /// Retained entries, oldest first, with their absolute indexes.
    entries: Vec<(u64, Field)>,
    size: u64,
    inserted: u64,
    /// Whether strings are Huffman-coded when that is shorter.
    huffman: bool,
}

fn entry_size(field: &Field) -> u64 {
    (field.0.len() + field.1.len()) as u64 + ENTRY_OVERHEAD
}

fn literal(text: &[u8], arena: &mut Vec<u8>) -> Literal {
    let start = arena.len();
    arena.extend_from_slice(text);
    Literal {
        value: Span {
            start,
            end: arena.len(),
        },
        huffman: false,
    }
}

impl Encoder {
    /// An encoder for a decoder that advertised `capacity`; it sets the
    /// table to that capacity before its first insert.
    pub fn new(capacity: u64, huffman: bool) -> Self {
        Self {
            capacity,
            entries: Vec::new(),
            size: 0,
            inserted: 0,
            huffman,
        }
    }

    fn max_entries(&self) -> u64 {
        self.capacity / ENTRY_OVERHEAD
    }

    fn find(&self, field: &Field) -> Option<u64> {
        self.entries
            .iter()
            .rev()
            .find(|(_, entry)| entry == field)
            .map(|(absolute, _)| *absolute)
    }

    fn find_name(&self, name: &[u8]) -> Option<u64> {
        self.entries
            .iter()
            .rev()
            .find(|(_, entry)| entry.0 == name)
            .map(|(absolute, _)| *absolute)
    }

    /// Makes room for `size` without evicting an entry at or above
    /// `pinned`, the oldest entry this section references.
    fn room(&mut self, size: u64, pinned: u64) -> bool {
        if size > self.capacity {
            return false;
        }
        let mut freed = self.size;
        let mut evict = 0;
        for (absolute, entry) in &self.entries {
            if self.capacity - (freed) >= size {
                break;
            }
            if *absolute >= pinned {
                return false;
            }
            freed -= entry_size(entry);
            evict += 1;
        }
        if self.capacity - freed < size {
            return false;
        }
        self.entries.drain(..evict);
        self.size = freed;
        true
    }

    fn insert(&mut self, field: Field) -> u64 {
        let absolute = self.inserted;
        self.size += entry_size(&field);
        self.entries.push((absolute, field));
        self.inserted += 1;
        absolute
    }

    /// Encodes one header list: the encoder stream octets it needs, and
    /// the field section.
    pub fn encode(&mut self, list: &[Field], first: bool) -> (Vec<u8>, Vec<u8>) {
        let mut stream = Vec::new();
        if first && self.capacity > 0 {
            let set = EncoderInstruction::SetCapacity(self.capacity);
            stream.extend(emit_all(set.emitter(&[], false).unwrap()));
        }
        let base = self.inserted;
        let mut pinned = u64::MAX;
        let mut plans = Vec::with_capacity(list.len());
        for field in list {
            let exact = static_find(&field.0, &field.1);
            let plan = if let Some(index) = exact {
                Plan::Static(index)
            } else if let Some(absolute) = self.find(field) {
                Plan::Dynamic(absolute)
            } else if self.max_entries() > 0
                && entry_size(field) <= self.capacity / 2
                && self.room(entry_size(field), pinned)
            {
                let mut arena = Vec::new();
                let value = literal(&field.1, &mut arena);
                let instruction = if let Some(index) = static_find_name(&field.0) {
                    EncoderInstruction::InsertWithNameRef {
                        is_static: true,
                        index,
                        value,
                    }
                } else if let Some(absolute) = self.find_name(&field.0) {
                    EncoderInstruction::InsertWithNameRef {
                        is_static: false,
                        index: self.inserted - 1 - absolute,
                        value,
                    }
                } else {
                    let name = literal(&field.0, &mut arena);
                    EncoderInstruction::InsertWithLiteralName { name, value }
                };
                stream.extend(emit_all(instruction.emitter(&arena, self.huffman).unwrap()));
                Plan::Dynamic(self.insert(field.clone()))
            } else if let Some(index) = static_find_name(&field.0) {
                Plan::StaticName(index)
            } else if let Some(absolute) = self.find_name(&field.0) {
                Plan::DynamicName(absolute)
            } else {
                Plan::Literal
            };
            if let Plan::Dynamic(absolute) | Plan::DynamicName(absolute) = plan {
                pinned = pinned.min(absolute);
            }
            plans.push(plan);
        }
        let required = plans
            .iter()
            .filter_map(|plan| match plan {
                Plan::Dynamic(absolute) | Plan::DynamicName(absolute) => Some(absolute + 1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        // The Base is the insert count before this section's inserts, so
        // older entries are relative and new ones post-Base.
        let base = if required == 0 { 0 } else { base };
        let prefix = Prefix::of(Base { required, base }, self.max_entries()).unwrap();
        let mut section = emit_all(Section::Prefix(prefix).emitter(&[], false).unwrap());
        for (field, plan) in list.iter().zip(&plans) {
            let mut arena = Vec::new();
            let part = match *plan {
                Plan::Static(index) => Section::Indexed {
                    is_static: true,
                    index,
                },
                Plan::Dynamic(absolute) if absolute < base => Section::Indexed {
                    is_static: false,
                    index: base - 1 - absolute,
                },
                Plan::Dynamic(absolute) => Section::IndexedPostBase(absolute - base),
                Plan::StaticName(index) => Section::LiteralWithNameRef {
                    never_indexed: false,
                    is_static: true,
                    index,
                    value: literal(&field.1, &mut arena),
                },
                Plan::DynamicName(absolute) if absolute < base => Section::LiteralWithNameRef {
                    never_indexed: false,
                    is_static: false,
                    index: base - 1 - absolute,
                    value: literal(&field.1, &mut arena),
                },
                Plan::DynamicName(absolute) => Section::LiteralWithPostBaseName {
                    never_indexed: false,
                    index: absolute - base,
                    value: literal(&field.1, &mut arena),
                },
                Plan::Literal => {
                    let name = literal(&field.0, &mut arena);
                    let value = literal(&field.1, &mut arena);
                    Section::LiteralWithLiteralName {
                        never_indexed: false,
                        name,
                        value,
                    }
                }
            };
            section.extend(emit_all(part.emitter(&arena, self.huffman).unwrap()));
        }
        (stream, section)
    }

    /// Encodes header lists into interop blocks: each list's encoder
    /// octets on stream 0, then its section on stream `index + 1`.
    pub fn encode_all(&mut self, lists: &[Vec<Field>]) -> Vec<(u64, Vec<u8>)> {
        let mut blocks = Vec::new();
        for (index, list) in lists.iter().enumerate() {
            let (stream, section) = self.encode(list, index == 0);
            if !stream.is_empty() {
                blocks.push((0, stream));
            }
            blocks.push((index as u64 + 1, section));
        }
        blocks
    }
}
