//! The files of pictures.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use fictionet_interface_http::Shared;

use crate::{Fault, Mistake, Reddit};

/// The longest file that Reddit takes, in octets.
const LONGEST: usize = 20_000_000;

/// The kinds of picture: how a file of each begins, the end of its name, and
/// its media type.
const KINDS: [(&[u8], &str, &str); 3] = [
    (b"\xff\xd8\xff", "jpg", "image/jpeg"),
    (b"\x89PNG\r\n\x1a\n", "png", "image/png"),
    (b"GIF8", "gif", "image/gif"),
];

impl Reddit {
    /// The file of the picture `name`.
    pub(crate) fn picture(&self, name: &str) -> Result<&Shared, Mistake> {
        let picture = self.pictures.get(name);
        picture.ok_or_else(|| Mistake::missing(format!("there is no picture {name}")).of("url"))
    }

    /// A name that no picture has yet, for `file`.
    pub(crate) fn picture_name(&self, file: &[u8]) -> Result<String, Mistake> {
        let end = end(file)?;
        let mut names = (self.pictures.len()..).map(|number| format!("upload{number}.{end}"));
        let free = names.find(|name| !self.pictures.contains_key(name));
        free.ok_or_else(|| Mistake::bad("there are too many pictures"))
    }

    /// Adds the picture `name`.
    pub(crate) fn add_picture(&mut self, name: &str, file: &[u8]) -> Result<(), Mistake> {
        let end = end(file)?;
        let bare = name
            .strip_suffix(end)
            .and_then(|name| name.strip_suffix('.'));
        let letters = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-';
        if !bare.is_some_and(|bare| (1..=100).contains(&bare.len()) && bare.chars().all(letters)) {
            return Err(Mistake::bad(format!(
                "the name of this picture must be 1 to 100 letters, digits, underscores or \
                 dashes, and then .{end}"
            )));
        }
        if self.pictures.contains_key(name) {
            let message = format!("there already is a picture {name}");
            return Err(Mistake::new(Fault::Conflict, message));
        }
        self.pictures.insert(name.to_owned(), file.to_vec().into());
        Ok(())
    }
}

/// How the name of the picture `file` ends.
fn end(file: &[u8]) -> Result<&'static str, Mistake> {
    if file.len() > LONGEST {
        let message = "a picture has at most 20 MB";
        return Err(Mistake::new(Fault::BadImage, message).of("file"));
    }
    let kind = KINDS.iter().find(|(start, ..)| file.starts_with(start));
    let kind = kind.ok_or_else(|| {
        Mistake::new(Fault::BadImage, "a picture is a JPEG, PNG or GIF file").of("file")
    })?;
    Ok(kind.1)
}

/// The media type of the picture `name`.
pub fn media_type(name: &str) -> &'static str {
    let kind = KINDS.iter().find(|(_, end, _)| name.ends_with(end));
    kind.map_or("image/jpeg", |&(.., media_type)| media_type)
}

/// A file in JSON: two hexadecimal digits for each octet.
pub mod hex {
    use alloc::string::String;
    use alloc::vec::Vec;

    use serde::de::Error;
    use serde::{Deserialize, Deserializer, Serializer};

    const DIGITS: &[u8; 16] = b"0123456789abcdef";

    pub fn serialize<S: Serializer>(file: &[u8], to: S) -> Result<S::Ok, S::Error> {
        let digits = file.iter().flat_map(|octet| [octet >> 4, octet & 15]);
        let text: String = digits
            .map(|digit| char::from(DIGITS[usize::from(digit)]))
            .collect();
        to.serialize_str(&text)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(from: D) -> Result<Vec<u8>, D::Error> {
        let text = String::deserialize(from)?;
        let digit = |digit: u8| DIGITS.iter().position(|d| *d == digit);
        let octet = |pair: &[u8]| match *pair {
            [high, low] => u8::try_from(digit(high)? * 16 + digit(low)?).ok(),
            _ => None,
        };
        let file: Option<Vec<u8>> = text.as_bytes().chunks(2).map(octet).collect();
        file.ok_or_else(|| Error::custom("a file is written as two hexadecimal digits an octet"))
    }
}
