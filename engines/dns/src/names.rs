//! Domain names held by the engine: the uncompressed wire form, labels with
//! their length octets and the root octet last (RFC 1035 section 3.1).

/// A name in wire form: `wire[..len]`. At most 255 octets (RFC 1035
/// section 2.3.4).
#[derive(Clone, Copy)]
pub struct Name {
    pub len: u8,
    pub wire: [u8; 255],
}

impl Name {
    /// The root name.
    pub const ROOT: Name = Name {
        len: 1,
        wire: [0; 255],
    };

    /// The name whose wire form is `bytes`, when it fits.
    pub fn from_wire(bytes: &[u8]) -> Option<Name> {
        if bytes.len() > 255 {
            return None;
        }
        let mut name = Name {
            len: bytes.len() as u8,
            wire: [0; 255],
        };
        let mut at = 0;
        while at < bytes.len() {
            if at < 255 {
                name.wire[at] = bytes[at];
            }
            at += 1;
        }
        Some(name)
    }

    /// The wire octets.
    pub fn bytes(&self) -> &[u8] {
        let len = self.len as usize;
        &self.wire[..len]
    }

    /// `Dns.Name.Valid`: labels of 1 to 63 octets ending in the root, at
    /// most 255 octets in all.
    pub fn valid(&self) -> bool {
        valid_from(&self.wire, self.len as usize, 0)
    }
}

/// The labels of `wire[at..len]` are valid and end in the root at `len`.
fn valid_from(wire: &[u8; 255], len: usize, start: usize) -> bool {
    let mut at = start;
    while at < len {
        let tag = wire[at] as usize;
        if tag == 0 {
            return at + 1 == len;
        }
        if tag > 63 {
            return false;
        }
        at += tag + 1;
    }
    false
}
