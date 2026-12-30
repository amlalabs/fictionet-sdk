//! Domain names.

use core::error::Error;
use core::fmt;

use crate::zones;

/// The longest name on the wire, in octets (RFC 1035 section 2.3.4).
const NAME_MAX: usize = 255;
/// The longest label (RFC 1035 section 2.3.4).
const LABEL_MAX: usize = 63;

/// A domain name, always whole and valid.
///
/// ```
/// use fictionet_engine_dns::Name;
///
/// let www = Name::from_text("www.example.")?;
/// assert_eq!(www, Name::from_wire(b"\x03www\x07example\0")?);
/// assert_eq!(www.to_string(), "www.example.");
/// # Ok::<(), fictionet_engine_dns::NameError>(())
/// ```
///
/// Two names are equal without regard to the case of ASCII letters (RFC 4343
/// section 3). Each keeps the case it was given.
#[derive(Clone, Copy)]
pub struct Name {
    pub(crate) len: u8,
    pub(crate) wire: [u8; NAME_MAX],
}

/// Why octets or a text are no [`Name`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameError {
    /// A label is empty: two dots in a row, a dot at the start, or no text.
    EmptyLabel,
    /// A label is longer than 63 octets.
    LongLabel,
    /// The name takes more than 255 octets on the wire.
    LongName,
    /// A backslash that no octet follows: neither three digits up to 255 nor
    /// another character.
    Escape,
    /// The text has a character outside ASCII. Write an internationalized
    /// name in its `xn--` form, and any other octet as `\DDD`.
    NotAscii,
    /// The octets are not exactly one valid name in wire form.
    NotOneName,
}

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::EmptyLabel => "a name with an empty label",
            Self::LongLabel => "a name with a label of more than 63 octets",
            Self::LongName => "a name of more than 255 octets",
            Self::Escape => "a name with a backslash that no octet follows",
            Self::NotAscii => "a name with a character outside ASCII",
            Self::NotOneName => "octets that are not exactly one valid name",
        })
    }
}

impl Error for NameError {}

impl Name {
    /// The root name.
    pub const ROOT: Self = Self {
        len: 1,
        wire: [0; NAME_MAX],
    };

    /// The name `text` spells, such as `"www.example."`.
    ///
    /// The last dot may be left out: a name is always counted from the root.
    /// `"."` is the root. As in a zone file, `\.` is a dot inside a label and
    /// `\DDD` the octet with that decimal number (RFC 1035 section 5.1).
    ///
    /// # Errors
    ///
    /// The [`NameError`] of what is wrong with the text.
    pub const fn from_text(text: &str) -> Result<Self, NameError> {
        let text = text.as_bytes();
        let mut wire = [0; NAME_MAX];
        // The label being read has its length octet at `start`; its next
        // octet goes to `end`.
        let mut start = 0;
        let mut end = 1;
        let mut at = 0;
        while at < text.len() {
            if text[at] == b'.' {
                if end == start + 1 {
                    // "." alone is the root.
                    if text.len() == 1 {
                        return Ok(Self::ROOT);
                    }
                    return Err(NameError::EmptyLabel);
                }
                start = end;
                end += 1;
                at += 1;
                continue;
            }
            let (octet, next) = match read_octet(text, at) {
                Ok(read) => read,
                Err(error) => return Err(error),
            };
            if end - start > LABEL_MAX {
                return Err(NameError::LongLabel);
            }
            // The root octet has to follow.
            if end + 1 >= NAME_MAX {
                return Err(NameError::LongName);
            }
            wire[end] = octet;
            wire[start] += 1;
            end += 1;
            at = next;
        }
        // Without a last dot the open label is the last one, and the root
        // octet follows it. With one the open label is the root.
        if end > start + 1 {
            return Ok(Self {
                len: end as u8 + 1,
                wire,
            });
        }
        if start == 0 {
            return Err(NameError::EmptyLabel);
        }
        Ok(Self {
            len: end as u8,
            wire,
        })
    }

    /// The name with the wire form `wire`: each label after its length, then
    /// a zero octet (RFC 1035 section 3.1). A compressed name has no such
    /// form.
    ///
    /// # Errors
    ///
    /// [`NameError::NotOneName`] when the octets are anything else.
    pub const fn from_wire(wire: &[u8]) -> Result<Self, NameError> {
        if !zones::valid_name(wire, 0) {
            return Err(NameError::NotOneName);
        }
        if zones::name_end(wire, 0) != wire.len() {
            return Err(NameError::NotOneName);
        }
        Ok(Self::copied(wire, 0, wire.len()))
    }

    /// The name whose wire form is the `len` octets of `x` from `at` on.
    pub(crate) const fn copied(x: &[u8], at: usize, len: usize) -> Self {
        let mut name = Self::ROOT;
        let mut i = 0;
        while i < len {
            name.wire[i] = x[at + i];
            i += 1;
        }
        name.len = len as u8;
        name
    }

    /// The wire form: each label after its length, then a zero octet.
    #[must_use]
    pub fn wire(&self) -> &[u8] {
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
    pub fn with_case(&self, case: &[u8; 32]) -> Self {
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

    /// Whether the names are equal in the case of every letter too.
    pub(crate) fn same_octets(&self, other: &Self) -> bool {
        if self.len != other.len {
            return false;
        }
        let mut at = 0;
        while at < self.len as usize {
            if self.wire[at] != other.wire[at] {
                return false;
            }
            at += 1;
        }
        true
    }

    /// `Dns.Name.Valid`: labels of 1 to 63 octets ending in the root, at
    /// most 255 octets in all.
    pub(crate) fn valid(&self) -> bool {
        valid_from(&self.wire, self.len as usize, 0)
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        zones::same_name(&self.wire, 0, &other.wire, 0)
    }
}

impl Eq for Name {}

impl fmt::Display for Name {
    /// The text that [`Name::from_text`] reads as this name.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut left = 0;
        for &octet in self.wire() {
            if left > 0 {
                left -= 1;
                match octet {
                    b'.' | b'\\' => write!(f, "\\{}", char::from(octet))?,
                    b'!'..=b'~' => write!(f, "{}", char::from(octet))?,
                    _ => write!(f, "\\{octet:03}")?,
                }
                if left == 0 {
                    f.write_str(".")?;
                }
            } else {
                left = octet;
            }
        }
        if self.len == 1 {
            f.write_str(".")
        } else {
            Ok(())
        }
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Name({self})")
    }
}

/// The octet of a label that `text` spells from `at` on, and where the text
/// goes on after it.
const fn read_octet(text: &[u8], at: usize) -> Result<(u8, usize), NameError> {
    let first = text[at];
    if first >= 128 {
        return Err(NameError::NotAscii);
    }
    if first != b'\\' {
        return Ok((first, at + 1));
    }
    let left = text.len() - at;
    if left < 2 {
        return Err(NameError::Escape);
    }
    let second = text[at + 1];
    if !is_digit(second) {
        if second >= 128 {
            return Err(NameError::NotAscii);
        }
        return Ok((second, at + 2));
    }
    if left < 4 {
        return Err(NameError::Escape);
    }
    let (third, fourth) = (text[at + 2], text[at + 3]);
    if !(is_digit(third) & is_digit(fourth)) {
        return Err(NameError::Escape);
    }
    let number = (second - b'0') as u16 * 100 + (third - b'0') as u16 * 10 + (fourth - b'0') as u16;
    if number > 255 {
        return Err(NameError::Escape);
    }
    Ok((number as u8, at + 4))
}

const fn is_digit(octet: u8) -> bool {
    (octet >= b'0') & (octet <= b'9')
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
