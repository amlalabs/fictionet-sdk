//! Header-first handshake reassembly (RFC 8446, sections 4 and 5.1).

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
    Room,
    Boundary,
    Undrained,
}

/// One reusable handshake buffer. The caller chooses its backing storage at
/// setup. No space is allocated when parsing a fragment. An unfragmented
/// message is read in place even when it exceeds the reassembly buffer.
pub struct Reassembly<B> {
    buffer: B,
    held: usize,
    target: usize,
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Reassembly<B> {
    pub fn new(buffer: B) -> Self {
        Self {
            buffer,
            held: 0,
            target: 0,
        }
    }

    pub fn pending(&self) -> &[u8] {
        &self.buffer.as_ref()[..self.held]
    }

    pub fn clear(&mut self) {
        self.held = 0;
        self.target = 0;
    }

    /// Takes one handshake message or consumes the remainder of the record.
    /// The result includes the original handshake header. The caller checks
    /// the body and updates the transcript after accepting the message.
    pub fn next(&mut self, record: &[u8], start: usize) -> Result<Fragment, Error> {
        if start > record.len() {
            return Err(Error::Range);
        }
        if self.held == 0 {
            if record.len() - start >= HEADER {
                let target = wire_length(record, start);
                if target <= record.len() - start {
                    let end = start + target;
                    return finish(record[start], end, record.len(), Fragment::Direct { end });
                }
            }
        } else if self.held == self.target {
            return Err(Error::Undrained);
        }
        self.collect(record, start)
    }

    fn collect(&mut self, record: &[u8], start: usize) -> Result<Fragment, Error> {
        let mut start = start;
        if self.held < HEADER {
            let room = self.buffer.as_ref().len();
            let count = (HEADER - self.held).min(record.len() - start);
            if self.held + count > room {
                return Err(Error::Room);
            }
            self.copy(record, start, count);
            start += count;
            if self.held < HEADER {
                return Ok(Fragment::Pending);
            }
            self.target = wire_length(self.buffer.as_ref(), 0);
        }
        if self.target > self.buffer.as_ref().len() {
            return Err(Error::Room);
        }
        let count = (self.target - self.held).min(record.len() - start);
        let end = start + count;
        if count < self.target - self.held {
            self.copy(record, start, count);
            return Ok(Fragment::Pending);
        }
        match finish(
            self.buffer.as_ref()[0],
            end,
            record.len(),
            Fragment::Assembled { end },
        ) {
            Ok(frame) => {
                self.copy(record, start, count);
                Ok(frame)
            }
            Err(error) => Err(error),
        }
    }

    fn copy(&mut self, record: &[u8], start: usize, count: usize) {
        let end = self.held + count;
        self.buffer.as_mut()[self.held..end].copy_from_slice(&record[start..start + count]);
        self.held = end;
    }
}

fn wire_length(bytes: &[u8], start: usize) -> usize {
    let high = bytes[start + 1] as usize;
    let middle = bytes[start + 2] as usize;
    let low = bytes[start + 3] as usize;
    HEADER + high * 65536 + middle * 256 + low
}

fn finish(kind: u8, end: usize, record: usize, frame: Fragment) -> Result<Fragment, Error> {
    if ends_record(kind) & (end != record) {
        return Err(Error::Boundary);
    }
    Ok(frame)
}

/// These messages may change a traffic key and must end their record.
pub fn ends_record(kind: u8) -> bool {
    matches!(kind, 1 | 2 | 5 | 20 | 24)
}
