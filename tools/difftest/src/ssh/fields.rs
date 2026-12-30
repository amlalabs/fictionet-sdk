//! The data types of RFC 4251 section 5, written and read one field at a time.

use num_bigint::BigUint;

/// Octets being written.
#[derive(Clone, Default)]
pub struct Writer(pub Vec<u8>);

impl Writer {
    /// A message, from its number on.
    pub fn message(number: u8) -> Self {
        Self(vec![number])
    }

    pub fn byte(mut self, value: u8) -> Self {
        self.0.push(value);
        self
    }

    pub fn boolean(self, value: bool) -> Self {
        self.byte(u8::from(value))
    }

    pub fn uint32(self, value: u32) -> Self {
        self.raw(&value.to_be_bytes())
    }

    pub fn string(self, value: &[u8]) -> Self {
        self.uint32(value.len() as u32).raw(value)
    }

    pub fn names<T: AsRef<[u8]>>(self, names: &[T]) -> Self {
        let names: Vec<&[u8]> = names.iter().map(AsRef::as_ref).collect();
        self.string(&names.join(&b','))
    }

    pub fn mpint(self, value: &BigUint) -> Self {
        let mut octets = value.to_bytes_be();
        if octets[0] >= 0x80 {
            octets.insert(0, 0);
        }
        self.string(if octets == [0] { &[] } else { &octets })
    }

    pub fn raw(mut self, value: &[u8]) -> Self {
        self.0.extend_from_slice(value);
        self
    }
}

/// Octets being read. Each read gives `None` when they end inside the field.
pub struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn take(&mut self, len: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(head)
    }

    pub fn byte(&mut self) -> Option<u8> {
        self.take(1).map(|octets| octets[0])
    }

    pub fn boolean(&mut self) -> Option<bool> {
        self.byte().map(|octet| octet != 0)
    }

    pub fn uint32(&mut self) -> Option<u32> {
        let octets = self.take(4)?;
        Some(u32::from_be_bytes([
            octets[0], octets[1], octets[2], octets[3],
        ]))
    }

    pub fn string(&mut self) -> Option<&'a [u8]> {
        let len = self.uint32()?;
        self.take(len as usize)
    }

    /// A string that ends what is read.
    pub fn last(&mut self) -> Option<&'a [u8]> {
        self.string().filter(|_| self.0.is_empty())
    }
}
