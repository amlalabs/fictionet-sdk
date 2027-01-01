//! Parts of an outgoing HTTP/1 head, indexed by spans in one allocation.
use crate::{Error, MAX_FIELDS, MAX_HEADER, MAX_LINE};
use alloc::vec::Vec;
use fictionet_codec::parse::Span;
use fictionet_proto_http1::http1::Field;

#[derive(Clone, Default)]
pub struct Head {
    bytes: Vec<u8>,
    lines: Vec<Field>,
    field_bytes: usize,
}

impl Head {
    pub fn add(&mut self, bytes: &[u8]) -> Span {
        let start = self.bytes.len();
        self.bytes.extend_from_slice(bytes);
        Span {
            start,
            end: self.bytes.len(),
        }
    }

    pub fn field(&mut self, name: &str, value: &[u8]) -> Result<(), Error> {
        let line = name.len().saturating_add(2).saturating_add(value.len());
        if self.lines.len() >= MAX_FIELDS
            || line > MAX_LINE
            || self.field_bytes + line + 4 > MAX_HEADER
        {
            return Err(Error::Limit);
        }
        self.field_bytes += line + 2;
        let name = self.add(name.as_bytes());
        let value = self.add(value);
        self.lines.push(Field { name, value });
        Ok(())
    }
}

impl fictionet_engine_http1::Head for Head {
    fn octets(&self) -> &[u8] {
        &self.bytes
    }
    fn fields(&self) -> usize {
        self.lines.len()
    }
    fn field(&self, index: usize) -> Option<Field> {
        self.lines.get(index).copied()
    }
}

pub fn reserved(name: &str) -> bool {
    [
        "Host",
        "Connection",
        "Proxy-Connection",
        "Content-Length",
        "Transfer-Encoding",
        "TE",
        "Trailer",
        "Upgrade",
        "Keep-Alive",
        "Proxy-Authenticate",
        "Proxy-Authorization",
    ]
    .iter()
    .any(|x| name.eq_ignore_ascii_case(x))
}
