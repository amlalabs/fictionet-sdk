use crate::Error;
use alloc::{string::String, vec::Vec};
use base64ct::{Base64Unpadded, Encoding};

fn flush(out: &mut String, buf: &mut Vec<u8>) {
    if !buf.is_empty() {
        out.push('&');
        out.push_str(&Base64Unpadded::encode_string(buf).replace('/', ","));
        out.push('-');
        buf.clear();
    }
}

/// Convert Unicode to `IMAP4rev1` modified UTF-7 (RFC 3501 section 5.1.3).
#[must_use]
pub fn encode_mailbox(s: &str) -> String {
    let mut out = String::new();
    let mut buf = Vec::new();
    for c in s.encode_utf16() {
        if (32..=126).contains(&c) {
            flush(&mut out, &mut buf);
            out.push(char::from(c as u8));
            if c == 38 {
                out.push('-');
            }
        } else {
            buf.extend_from_slice(&c.to_be_bytes());
        }
    }
    flush(&mut out, &mut buf);
    out
}

/// Convert a canonical modified UTF-7 name to Unicode.
///
/// # Errors
/// Rejects bad shifts, encoded printable ASCII and invalid UTF-16.
pub fn decode_mailbox(mut s: &str) -> Result<String, Error> {
    let wire = s;
    let mut out = String::new();
    while let Some((head, tail)) = s.split_once('&') {
        out.push_str(head);
        let (data, rest) = tail.split_once('-').ok_or(Error::Encoding)?;
        s = rest;
        if data.is_empty() {
            out.push('&');
            continue;
        }
        let b = Base64Unpadded::decode_vec(&data.replace(',', "/")).map_err(|_| Error::Encoding)?;
        if b.len() % 2 != 0 {
            return Err(Error::Encoding);
        }
        let mut units = Vec::new();
        for pair in b.as_chunks::<2>().0 {
            units.push(u16::from_be_bytes([pair[0], pair[1]]));
        }
        out.push_str(&String::from_utf16(&units).map_err(|_| Error::Encoding)?);
    }
    out.push_str(s);
    if encode_mailbox(&out) != wire {
        return Err(Error::Encoding);
    }
    Ok(out)
}
