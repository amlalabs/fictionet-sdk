//! Header-first handshake reassembly (RFC 8446, sections 4 and 5.1).

use alloc::vec::Vec;

pub const HEADER: usize = 4;
pub const MESSAGE_LIMIT: usize = 0x00ff_ffff;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fragment {
    /// A message wholly in this record, starting at the supplied offset.
    Direct { end: usize },
    /// A complete message in the reassembly buffer. Read it before clearing.
    Assembled { end: usize },
    /// All available octets were consumed into an incomplete message.
    Pending,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Range,
    Undrained,
}

/// One reusable handshake buffer, growing only as actual fragment bytes
/// arrive. A complete message in one record is read there in place.
pub struct Reassembly {
    buffer: Vec<u8>,
    target: usize,
}

impl Reassembly {
    /// Keeps the capacity of the supplied buffer for reuse.
    pub fn new(buffer: Vec<u8>) -> Self {
        let mut reassembly = Self { buffer, target: 0 };
        reassembly.clear();
        reassembly
    }

    pub fn pending(&self) -> &[u8] {
        &self.buffer
    }

    // Aeneas models Vec::resize with a specification for the resulting list.
    #[allow(clippy::vec_resize_to_zero)]
    pub fn clear(&mut self) {
        self.buffer.resize(0, 0);
        self.target = 0;
    }

    /// Takes one handshake message or consumes the remainder of the record.
    /// The result includes the original handshake header. The caller checks
    /// the body before checking key-change alignment and accepting it.
    pub fn next(&mut self, record: &[u8], start: usize) -> Result<Fragment, Error> {
        if start > record.len() {
            return Err(Error::Range);
        }
        let available = record.len() - start;
        let held = self.buffer.len();
        if held == 0 {
            if available >= HEADER {
                let target = wire_length(record, start);
                if target <= available {
                    return Ok(Fragment::Direct {
                        end: start + target,
                    });
                }
                self.buffer.extend_from_slice(&record[start..]);
                self.target = target;
                return Ok(Fragment::Pending);
            }
        } else if held == self.target {
            return Err(Error::Undrained);
        }
        self.collect(record, start)
    }

    fn collect(&mut self, record: &[u8], start: usize) -> Result<Fragment, Error> {
        let mut start = start;
        let held = self.buffer.len();
        if held < HEADER {
            let count = (HEADER - held).min(record.len() - start);
            self.buffer.extend_from_slice(&record[start..start + count]);
            start += count;
            if self.buffer.len() < HEADER {
                return Ok(Fragment::Pending);
            }
            self.target = wire_length(&self.buffer, 0);
        }
        self.collect_body(record, start)
    }

    fn collect_body(&mut self, record: &[u8], start: usize) -> Result<Fragment, Error> {
        let wanted = self.target - self.buffer.len();
        let count = wanted.min(record.len() - start);
        let end = start + count;
        self.buffer.extend_from_slice(&record[start..end]);
        if count < wanted {
            return Ok(Fragment::Pending);
        }
        Ok(Fragment::Assembled { end })
    }
}

fn wire_length(bytes: &[u8], start: usize) -> usize {
    let high = bytes[start + 1] as usize;
    let middle = bytes[start + 2] as usize;
    let low = bytes[start + 3] as usize;
    HEADER + high * 65536 + middle * 256 + low
}

/// After decoding, these messages may change a traffic key and must end
/// their record.
pub fn ends_record(kind: u8) -> bool {
    matches!(kind, 1 | 2 | 5 | 20 | 24)
}
