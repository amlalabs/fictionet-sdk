//! HPACK field block encoding (RFC 7541 sections 2.1, 4.2, 6.2.2, 6.2.3
//! and 6.3).
//!
//! `Encoder` is the encoding context of one connection, `Hpack.Ctx` in the
//! spec, and `Encoder::encode` writes one complete field block for a header
//! list held in a [`Fields`] arena. The block starts with the size update a
//! reduction of the protocol's limit requires (section 4.2), then has one
//! literal with a new name per field, in list order (section 2.1): never
//! indexed when the field is marked so (sections 6.2.3 and 7.1.3), otherwise
//! without indexing (section 6.2.2). Strings are written raw, integers in
//! their shortest form (section 5.1). The encoder inserts nothing into the
//! dynamic table, so it keeps none.

use crate::decoder::Fields;
use fictionet_codec::emit::Emit;
use fictionet_codec::emit::room;
use fictionet_proto_prefix_int::prefix_int::PutInteger;

/// Why a field block was not written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    /// The block does not fit the output. The context is as it was.
    Room,
}

/// An HPACK encoding context (`Hpack.Ctx`, without the table: this encoder
/// never adds to it).
///
/// It holds the dynamic table's maximum size as the last size update set
/// it, the protocol's limit on it, and the smallest limit since the last
/// block when that fell below the maximum.
#[derive(Clone, Copy, Debug)]
pub struct Encoder {
    max_size: usize,
    limit: usize,
    pending_min: Option<usize>,
}

impl Encoder {
    /// The initial context (`Ctx.initial limit`): the maximum size is the
    /// protocol's limit (in HTTP/2, 4,096 octets; RFC 9113 section 4.3.1).
    #[must_use]
    pub const fn new(limit: usize) -> Self {
        Self {
            max_size: limit,
            limit,
            pending_min: None,
        }
    }

    /// The table's maximum size, as the last size update set it.
    #[must_use]
    pub const fn max_size(&self) -> usize {
        self.max_size
    }

    /// The protocol's limit on the maximum size.
    #[must_use]
    pub const fn limit(&self) -> usize {
        self.limit
    }

    /// The smallest limit since the last block, when it fell below the
    /// maximum size.
    #[must_use]
    pub const fn pending_min(&self) -> Option<usize> {
        self.pending_min
    }

    /// RFC 7541 section 4.2 (`Ctx.setLimit`): the protocol's limit changed.
    /// A limit below the maximum size obliges the next block to start with
    /// a size update no larger than the smallest limit since the last block.
    pub const fn set_limit(&mut self, limit: usize) {
        if limit < self.max_size {
            self.pending_min = Some(least(self.pending_min, limit));
        }
        self.limit = limit;
    }

    /// Writes the field block for the header list `fields` at the start of
    /// `out` and gives its length: the size update a pending reduction
    /// requires, then each field as a literal with a new name, never
    /// indexed when it is marked so. The context then has the signalled
    /// maximum and no pending reduction.
    ///
    /// # Errors
    ///
    /// `Room` when the block is longer than `out`; the context is then
    /// unchanged and `out` may hold part of the block.
    pub fn encode(&mut self, fields: &Fields, out: &mut [u8]) -> Result<usize, EncodeError> {
        let pending = self.pending_min;
        let start = match size_update(pending, out) {
            Ok(at) => at,
            Err(error) => return Err(error),
        };
        let end = match field_list(fields, out, start) {
            Ok(at) => at,
            Err(error) => return Err(error),
        };
        self.finish(pending);
        Ok(end)
    }

    /// The context after a block that signalled `pending`.
    const fn finish(&mut self, pending: Option<usize>) {
        if let Some(size) = pending {
            self.max_size = size;
        }
        self.pending_min = None;
    }
}

/// The smaller of the pending minimum, if any, and `limit`.
const fn least(pending: Option<usize>, limit: usize) -> usize {
    match pending {
        Some(least) => {
            if limit < least {
                limit
            } else {
                least
            }
        }
        None => limit,
    }
}

/// Section 6.3: the size update a pending reduction requires, at the start
/// of `out`; nothing when none is pending. Gives where it ends.
fn size_update(pending: Option<usize>, out: &mut [u8]) -> Result<usize, EncodeError> {
    match pending {
        Some(size) => put_integer(out, 0, 5, 32, size as u64),
        None => Ok(0),
    }
}

/// Every field of `fields`, in order, from `at`.
fn field_list(fields: &Fields, out: &mut [u8], at: usize) -> Result<usize, EncodeError> {
    let mut index = 0;
    let mut end = at;
    while index < fields.len() {
        end = match field(fields, index, out, end) {
            Ok(next) => next,
            Err(error) => return Err(error),
        };
        index += 1;
    }
    Ok(end)
}

/// Sections 6.2.2 and 6.2.3: the `index`th field as a literal with a new
/// name (index 0 in the 4-bit prefix), never indexed when it is marked so,
/// otherwise without indexing, from `at`.
fn field(fields: &Fields, index: usize, out: &mut [u8], at: usize) -> Result<usize, EncodeError> {
    let Some(row) = fields.row(index) else {
        return Ok(at);
    };
    let octets = fields.octets(index);
    let flags = if row.never { 16 } else { 0 };
    let at = match put_integer(out, at, 4, flags, 0) {
        Ok(next) => next,
        Err(error) => return Err(error),
    };
    let at = match put_string(out, at, &octets[..row.name]) {
        Ok(next) => next,
        Err(error) => return Err(error),
    };
    put_string(out, at, &octets[row.name..])
}

/// Section 5.2: a raw string literal (H = 0), its length then its octets,
/// from `at`.
fn put_string(out: &mut [u8], at: usize, bytes: &[u8]) -> Result<usize, EncodeError> {
    let at = match put_integer(out, at, 7, 0, bytes.len() as u64) {
        Ok(next) => next,
        Err(error) => return Err(error),
    };
    if bytes.len() > out.len() - at {
        return Err(EncodeError::Room);
    }
    out[at..at + bytes.len()].copy_from_slice(bytes);
    Ok(at + bytes.len())
}

/// Section 5.1: `value` in its shortest form with a `prefix`-bit prefix
/// under the representation's `flags`, from `at`, which is at most the
/// length of `out`.
fn put_integer(
    out: &mut [u8],
    at: usize,
    prefix: u8,
    flags: u8,
    value: u64,
) -> Result<usize, EncodeError> {
    let Ok(mut put) = PutInteger::new(prefix, flags, value) else {
        return Err(EncodeError::Room);
    };
    let (written, done) = put.emit(room(out, at));
    if !done {
        return Err(EncodeError::Room);
    }
    Ok(at + written)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decoder::{Decoder, Limits};
    use crate::table::{self, Row};
    use std::vec;
    use std::vec::Vec;

    fn list(entries: &[(&[u8], &[u8], bool)]) -> Fields {
        let mut fields = Fields::with_budget(4096);
        for (name, value, never) in entries {
            fields.push_field(name, value, *never).expect("fits");
        }
        fields
    }

    fn decoded(fields: &Fields) -> Vec<(Vec<u8>, Vec<u8>, bool)> {
        (0..fields.len())
            .map(|index| {
                let row = fields.row(index).expect("row");
                let octets = fields.octets(index);
                (
                    octets[..row.name].to_vec(),
                    octets[row.name..].to_vec(),
                    row.never,
                )
            })
            .collect()
    }

    /// RFC 7541 section 6.2.2 with a new name: `00`, the name `:path` and
    /// the value `/sample/path` of Appendix C.2.2, each after its length.
    #[test]
    fn literal_without_indexing() {
        let fields = list(&[(b":path", b"/sample/path", false)]);
        let mut encoder = Encoder::new(4096);
        let mut out = [0; 64];
        let length = encoder.encode(&fields, &mut out).expect("fits");
        assert_eq!(&out[..length], b"\x00\x05:path\x0c/sample/path".as_slice());
    }

    /// RFC 7541 Appendix C.2.3: `password: secret`, never indexed, is
    /// `10 08 7061 7373 776f 7264 06 7365 6372 6574`.
    #[test]
    fn literal_never_indexed() {
        let fields = list(&[(b"password", b"secret", true)]);
        let mut encoder = Encoder::new(4096);
        let mut out = [0; 64];
        let length = encoder.encode(&fields, &mut out).expect("fits");
        assert_eq!(&out[..length], b"\x10\x08password\x06secret".as_slice());
    }

    /// Section 4.2: after the limit fell twice, the block starts with the
    /// smallest; the context then holds it and nothing is pending.
    #[test]
    fn pending_reduction_comes_first() {
        let mut encoder = Encoder::new(4096);
        encoder.set_limit(100);
        encoder.set_limit(2000);
        assert_eq!(encoder.pending_min(), Some(100));
        let fields = list(&[]);
        let mut out = [0; 8];
        let length = encoder.encode(&fields, &mut out).expect("fits");
        // 100 = 31 + 69: `3f 45`.
        assert_eq!(&out[..length], [0x3f, 0x45].as_slice());
        assert_eq!(encoder.max_size(), 100);
        assert_eq!(encoder.limit(), 2000);
        assert_eq!(encoder.pending_min(), None);
        assert_eq!(encoder.encode(&fields, &mut out), Ok(0));
    }

    /// A raised limit leaves nothing pending.
    #[test]
    fn raised_limit_needs_no_update() {
        let mut encoder = Encoder::new(4096);
        encoder.set_limit(8192);
        assert_eq!(encoder.pending_min(), None);
        assert_eq!(encoder.limit(), 8192);
    }

    /// A block that does not fit is refused and the context kept.
    #[test]
    fn short_output_is_refused() {
        let fields = list(&[(b"a", b"b", false)]);
        let mut encoder = Encoder::new(4096);
        encoder.set_limit(10);
        let mut out = [0; 5];
        assert_eq!(encoder.encode(&fields, &mut out), Err(EncodeError::Room));
        assert_eq!(encoder.max_size(), 4096);
        assert_eq!(encoder.limit(), 10);
        assert_eq!(encoder.pending_min(), Some(10));
        let mut out = [0; 6];
        assert_eq!(encoder.encode(&fields, &mut out), Ok(6));
        assert_eq!(&out, &[0x2a, 0x00, 0x01, b'a', 0x01, b'b']);
    }

    /// What the encoder writes decodes, under the decoder's strict rules,
    /// to the same fields with the same never-indexed marks, and the two
    /// contexts agree on the maximum size.
    #[test]
    fn blocks_decode_to_their_fields() {
        let long = [b'x'; 300];
        let fields = list(&[
            (b":method", b"GET", false),
            (b"authorization", b"secret", true),
            (b"x-long", &long, false),
            (b"", b"", false),
        ]);
        let mut encoder = Encoder::new(4096);
        let layout = table::layout(4096);
        let empty = Row {
            start: 0,
            name: 0,
            value: 0,
        };
        let mut decoder = Decoder::new(
            vec![0; layout.octets],
            vec![empty; layout.rows],
            4096,
            Limits::wide(),
        )
        .expect("decoder");
        let mut out = [0; 512];
        for limit in [4096, 50, 3000, 0, 4096] {
            encoder.set_limit(limit);
            assert!(decoder.set_limit(limit));
            let length = encoder.encode(&fields, &mut out).expect("fits");
            let mut back = Fields::with_budget(4096);
            decoder.decode(&out[..length], &mut back).expect("decodes");
            assert_eq!(decoded(&back), decoded(&fields));
            assert_eq!(decoder.max_size(), encoder.max_size());
        }
    }

    /// A field that does not fit the arena is refused and the arena kept.
    #[test]
    fn push_field_keeps_the_list_when_full() {
        let mut fields = Fields::with_budget(40);
        fields.push_field(b"a", b"b", false).expect("fits");
        assert!(fields.push_field(b"c", b"d", false).is_err());
        assert!(fields.push_field(&[0; 50], b"", false).is_err());
        assert_eq!(decoded(&fields), [(b"a".to_vec(), b"b".to_vec(), false)]);
    }
}
