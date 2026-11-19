//! Header-first handshake reassembly (RFC 8446, sections 4 and 5.1).

use alloc::vec::Vec;
use fictionet_proto_tls::body::{self, Body, ErrorKind};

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

    fn prefix_byte(&self, record: &[u8], offset: usize) -> usize {
        if offset < self.buffer.len() {
            return self.buffer[offset] as usize;
        }
        record[offset - self.buffer.len()] as usize
    }

    fn incomplete(&self, record: &[u8]) -> bool {
        let held = self.buffer.len();
        if held >= HEADER {
            return record.len() < self.target - held;
        }
        if record.len() < HEADER - held {
            return true;
        }
        let high = self.prefix_byte(record, 1);
        let middle = self.prefix_byte(record, 2);
        let low = self.prefix_byte(record, 3);
        let target = HEADER + high * 65536 + middle * 256 + low;
        record.len() < target - held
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

/// Adjacent application keys alternate the tag. A partial message may
/// continue only under the epoch in which its first byte arrived.
#[derive(Clone, Copy)]
pub enum Epoch {
    Plaintext,
    Early,
    Handshake,
    Application(bool),
}

impl Epoch {
    fn same(self, other: Self) -> bool {
        match (self, other) {
            (Self::Plaintext, Self::Plaintext)
            | (Self::Early, Self::Early)
            | (Self::Handshake, Self::Handshake) => true,
            (Self::Application(a), Self::Application(b)) => a == b,
            _ => false,
        }
    }
}

pub enum MessageFragment {
    Direct { end: usize, body: Body },
    Assembled { end: usize, body: Body },
    Pending,
    Alert(u8),
}

/// Receive staging for the handshake content of a record. The decoded spans
/// count from the body after the four-octet header, in the record or scratch.
pub struct Receiver {
    fragments: Reassembly,
    epoch: Epoch,
}

impl Receiver {
    pub fn new(buffer: Vec<u8>) -> Self {
        Self {
            fragments: Reassembly::new(buffer),
            epoch: Epoch::Plaintext,
        }
    }

    pub fn pending(&self) -> &[u8] {
        self.fragments.pending()
    }

    /// Consume the assembled message after using its body and transcript bytes.
    pub fn clear(&mut self) {
        self.fragments.clear();
    }

    /// Retain a record that ends before the next full handshake message.
    /// Such a record can be committed with zero output slots. A complete
    /// message or a continuation in a different epoch leaves the buffer intact.
    pub(crate) fn retain_pending(&mut self, record: &[u8], epoch: Epoch) -> bool {
        if !self.pending().is_empty() {
            if !self.epoch.same(epoch) {
                return false;
            }
        }
        if !self.fragments.incomplete(record) {
            return false;
        }
        match self.fragments.next(record, 0) {
            Ok(Fragment::Pending) => {
                self.epoch = epoch;
                true
            }
            _ => unreachable!("the header and extent were checked before buffering"),
        }
    }

    pub(crate) fn accepts_epoch(&self, epoch: Epoch) -> bool {
        if self.pending().is_empty() {
            return true;
        }
        self.epoch.same(epoch)
    }

    pub fn next_message(
        &mut self,
        record: &[u8],
        start: usize,
        epoch: Epoch,
    ) -> Result<MessageFragment, Error> {
        if !self.pending().is_empty() {
            if !self.epoch.same(epoch) {
                return Ok(MessageFragment::Alert(10));
            }
        }
        self.frame_message(record, start, epoch)
    }

    fn frame_message(
        &mut self,
        record: &[u8],
        start: usize,
        epoch: Epoch,
    ) -> Result<MessageFragment, Error> {
        match self.fragments.next(record, start) {
            Ok(Fragment::Pending) => {
                self.epoch = epoch;
                Ok(MessageFragment::Pending)
            }
            Ok(Fragment::Direct { end }) => {
                match decode_aligned(&record[start..end], end == record.len()) {
                    Ok(body) => Ok(MessageFragment::Direct { end, body }),
                    Err(alert) => Ok(MessageFragment::Alert(alert)),
                }
            }
            Ok(Fragment::Assembled { end }) => {
                match decode_aligned(self.pending(), end == record.len()) {
                    Ok(body) => Ok(MessageFragment::Assembled { end, body }),
                    Err(alert) => Ok(MessageFragment::Alert(alert)),
                }
            }
            Err(error) => Err(error),
        }
    }
}

fn decode_aligned(frame: &[u8], aligned: bool) -> Result<Body, u8> {
    let kind = frame[0];
    let body = match body::decode(kind, &frame[HEADER..]) {
        Ok(body) => body,
        Err(ErrorKind::Malformed) => return Err(50),
        Err(ErrorKind::Unknown) => return Err(10),
    };
    if !aligned & ends_record(kind) {
        return Err(10);
    }
    Ok(body)
}
