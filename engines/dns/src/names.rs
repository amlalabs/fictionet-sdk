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

    /// The name with the case of its letters flipped where `case` says:
    /// the letter at octet `i` of the wire form flips when bit `i % 8` of
    /// `case[i / 8]` is set (draft-vixie-dnsext-dns0x20: one random bit
    /// per letter of the query's name sets its case). Length octets and
    /// octets that are not letters are kept. With random bits each
    /// letter's case is random, as Unbound's `use-caps-for-id` makes it
    /// (`serviced_perturb_qname`).
    #[must_use]
    pub fn with_case(&self, case: &[u8; 32]) -> Name {
        let mut out = *self;
        let len = self.len as usize;
        let mut at = 0;
        while at < len {
            let tag = self.wire[at] as usize;
            if tag == 0 {
                return out;
            }
            let mut k = 1;
            while k <= tag {
                let i = at + k;
                if i < 255 {
                    out.wire[i] = flip(self.wire[i], case[i / 8] >> (i % 8));
                }
                k += 1;
            }
            at += tag + 1;
        }
        out
    }

    /// `Dns.Name.Valid`: labels of 1 to 63 octets ending in the root, at
    /// most 255 octets in all.
    pub fn valid(&self) -> bool {
        valid_from(&self.wire, self.len as usize, 0)
    }
}

/// `octet` with its case flipped when it is an ASCII letter and the low
/// bit of `bits` is set.
const fn flip(octet: u8, bits: u8) -> u8 {
    let letter = ((octet >= b'a') & (octet <= b'z')) | ((octet >= b'A') & (octet <= b'Z'));
    if letter & ((bits & 1) == 1) {
        octet ^ 0x20
    } else {
        octet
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
