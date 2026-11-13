//! Writing a fuzz input as the reads of [`Input`](crate::input::Input)
//! will take it apart, for the seeds a target lists.

/// An input, written from the front.
#[derive(Default)]
pub struct Seed {
    bytes: Vec<u8>,
}

impl Seed {
    pub fn new() -> Seed {
        Seed::default()
    }

    pub fn u8(&mut self, v: u8) -> &mut Seed {
        self.bytes.push(v);
        self
    }

    pub fn bool(&mut self, v: bool) -> &mut Seed {
        self.u8(u8::from(v))
    }

    pub fn u16(&mut self, v: u16) -> &mut Seed {
        self.bytes.extend_from_slice(&v.to_be_bytes());
        self
    }

    pub fn u32(&mut self, v: u32) -> &mut Seed {
        self.bytes.extend_from_slice(&v.to_be_bytes());
        self
    }

    pub fn u64(&mut self, v: u64) -> &mut Seed {
        self.bytes.extend_from_slice(&v.to_be_bytes());
        self
    }

    /// What [`Input::bytes`](crate::input::Input::bytes) reads back as
    /// `v`, when `v` is no longer than its `max`.
    pub fn bytes(&mut self, v: &[u8]) -> &mut Seed {
        self.u16(u16::try_from(v.len()).expect("a short field"));
        self.raw(v)
    }

    /// Bytes as they are, for a read of several values.
    pub fn raw(&mut self, v: &[u8]) -> &mut Seed {
        self.bytes.extend_from_slice(v);
        self
    }

    pub fn take(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.bytes)
    }
}
