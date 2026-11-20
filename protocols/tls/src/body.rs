//! TLS handshake syntax, before version, extension and negotiation checks.

use crate::tls::{CertificateVerify, Extension, List};
use fictionet_codec::parse::Span;

/// Extension entries in wire order, including any repeated type.
#[derive(Clone, Copy, Debug)]
pub struct ExtensionBlock {
    /// The extensions inside the two-byte length prefix: their span and count.
    pub entries: List<Extension>,
}

/// A `ClientHello` body (RFC 8446 section 4.1.2).
#[derive(Clone, Copy, Debug)]
pub struct ClientHello {
    /// The `legacy_version` field, as sent.
    pub legacy_version: u16,
    /// The 32 random bytes.
    pub random: Span,
    /// The legacy session ID, at most 32 bytes.
    pub session: Span,
    /// The cipher suite list: two bytes per suite, at least one suite.
    pub suites: Span,
    /// The legacy compression methods, at least one byte.
    pub compression: Span,
    /// The extensions, or `None` when the body ends after the compression
    /// methods.
    pub extensions: Option<ExtensionBlock>,
}

/// A `ServerHello` body, including a `HelloRetryRequest` (RFC 8446 section 4.1.3).
#[derive(Clone, Copy, Debug)]
pub struct ServerHello {
    /// The `legacy_version` field, as sent.
    pub legacy_version: u16,
    /// The 32 random bytes.
    pub random: Span,
    /// The echoed legacy session ID, at most 32 bytes.
    pub session: Span,
    /// The selected cipher suite.
    pub suite: u16,
    /// The legacy compression method.
    pub compression: u8,
    /// The extensions, or `None` when the body ends after the compression
    /// method.
    pub extensions: Option<ExtensionBlock>,
}

/// A `CertificateRequest` body (RFC 8446 section 4.3.2).
#[derive(Clone, Copy, Debug)]
pub struct CertificateRequest {
    /// The certificate request context.
    pub context: Span,
    /// The extensions, at least two bytes long.
    pub extensions: ExtensionBlock,
}

/// A Certificate body (RFC 8446 section 4.4.2).
#[derive(Clone, Copy, Debug)]
pub struct Certificate {
    /// The certificate request context.
    pub context: Span,
    /// The certificate list inside its three-byte length prefix.
    pub entries: Span,
    /// The number of certificate entries in `entries`.
    pub count: usize,
}

/// A `NewSessionTicket` body (RFC 8446 section 4.6.1).
#[derive(Clone, Copy, Debug)]
pub struct NewSessionTicket {
    /// The ticket lifetime in seconds.
    pub lifetime: u32,
    /// The value added to the ticket age that the client reports.
    pub age_add: u32,
    /// The ticket nonce.
    pub nonce: Span,
    /// The ticket, at least one byte.
    pub ticket: Span,
    /// The extensions.
    pub extensions: ExtensionBlock,
}

/// Decoded fields and spans relative to the start of the supplied body.
#[derive(Clone, Copy, Debug)]
pub enum Body {
    /// Handshake type 1.
    ClientHello(ClientHello),
    /// Handshake type 2.
    ServerHello(ServerHello),
    /// Handshake type 4.
    NewSessionTicket(NewSessionTicket),
    /// Handshake type 5, whose body is empty.
    EndOfEarlyData,
    /// Handshake type 8: the extensions.
    EncryptedExtensions(ExtensionBlock),
    /// Handshake type 11.
    Certificate(Certificate),
    /// Handshake type 13.
    CertificateRequest(CertificateRequest),
    /// Handshake type 15.
    CertificateVerify(CertificateVerify),
    /// Handshake type 20: the whole body is the verify data.
    Finished(Span),
    /// Handshake type 24: the `request_update` byte, not yet checked.
    KeyUpdate(u8),
}

/// Why a handshake body did not decode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// The body does not follow the syntax of its handshake type.
    Malformed,
    /// The handshake type has no body syntax here.
    Unknown,
}

struct Cursor {
    at: usize,
}

impl Cursor {
    #[inline]
    const fn take(&mut self, count: usize, limit: usize) -> Result<Span, ErrorKind> {
        if self.at > limit {
            return Err(ErrorKind::Malformed);
        }
        if count > limit - self.at {
            return Err(ErrorKind::Malformed);
        }
        let start = self.at;
        self.at += count;
        Ok(Span {
            start,
            end: self.at,
        })
    }

    #[inline]
    fn integer<const WIDTH: usize>(&mut self, bytes: &[u8]) -> Result<u32, ErrorKind> {
        let range = self.take(WIDTH, bytes.len())?;
        let mut at = range.start;
        let mut value = 0;
        while at < range.end {
            value = (value << 8) | u32::from(bytes[at]);
            at += 1;
        }
        Ok(value)
    }

    #[inline]
    fn vector<const WIDTH: usize>(&mut self, bytes: &[u8]) -> Result<Span, ErrorKind> {
        let length = self.integer::<WIDTH>(bytes)? as usize;
        self.take(length, bytes.len())
    }

    fn extensions(&mut self, bytes: &[u8]) -> Result<ExtensionBlock, ErrorKind> {
        let range = self.vector::<2>(bytes)?;
        let mut entry = Self { at: range.start };
        let contents = &bytes[..range.end];
        let mut count = 0;
        let mut valid = true;
        while entry.at < range.end {
            if entry.extension(contents).is_ok() {
                count += 1;
            } else {
                valid = false;
                entry.at = range.end;
            }
        }
        if !valid {
            return Err(ErrorKind::Malformed);
        }
        Ok(ExtensionBlock {
            entries: List::new(range, count),
        })
    }

    #[inline]
    fn extension(&mut self, bytes: &[u8]) -> Result<(), ErrorKind> {
        self.take(2, bytes.len())?;
        self.vector::<2>(bytes)?;
        Ok(())
    }

    fn optional_extensions(&mut self, bytes: &[u8]) -> Result<Option<ExtensionBlock>, ErrorKind> {
        if self.at == bytes.len() {
            return Ok(None);
        }
        Ok(Some(self.extensions(bytes)?))
    }

    fn client_hello(&mut self, bytes: &[u8]) -> Result<Body, ErrorKind> {
        let legacy_version = self.integer::<2>(bytes)? as u16;
        let random = self.take(32, bytes.len())?;
        let session = self.vector::<1>(bytes)?;
        if session.len() > 32 {
            return Err(ErrorKind::Malformed);
        }
        let suites = self.vector::<2>(bytes)?;
        if suites.is_empty() {
            return Err(ErrorKind::Malformed);
        }
        if suites.len() & 1 != 0 {
            return Err(ErrorKind::Malformed);
        }
        let compression = self.vector::<1>(bytes)?;
        if compression.is_empty() {
            return Err(ErrorKind::Malformed);
        }
        let extensions = self.optional_extensions(bytes)?;
        Ok(Body::ClientHello(ClientHello {
            legacy_version,
            random,
            session,
            suites,
            compression,
            extensions,
        }))
    }

    fn server_hello(&mut self, bytes: &[u8]) -> Result<Body, ErrorKind> {
        let legacy_version = self.integer::<2>(bytes)? as u16;
        let random = self.take(32, bytes.len())?;
        let session = self.vector::<1>(bytes)?;
        if session.len() > 32 {
            return Err(ErrorKind::Malformed);
        }
        let suite = self.integer::<2>(bytes)? as u16;
        let compression = self.integer::<1>(bytes)? as u8;
        let extensions = self.optional_extensions(bytes)?;
        Ok(Body::ServerHello(ServerHello {
            legacy_version,
            random,
            session,
            suite,
            compression,
            extensions,
        }))
    }

    fn ticket(&mut self, bytes: &[u8]) -> Result<Body, ErrorKind> {
        let lifetime = self.integer::<4>(bytes)?;
        let age_add = self.integer::<4>(bytes)?;
        let nonce = self.vector::<1>(bytes)?;
        let ticket = self.vector::<2>(bytes)?;
        if ticket.is_empty() {
            return Err(ErrorKind::Malformed);
        }
        let extensions = self.extensions(bytes)?;
        if extensions.entries.span.len() > 65534 {
            return Err(ErrorKind::Malformed);
        }
        Ok(Body::NewSessionTicket(NewSessionTicket {
            lifetime,
            age_add,
            nonce,
            ticket,
            extensions,
        }))
    }

    fn certificate(&mut self, bytes: &[u8]) -> Result<Body, ErrorKind> {
        let context = self.vector::<1>(bytes)?;
        let entries = self.vector::<3>(bytes)?;
        let contents = &bytes[..entries.end];
        let mut entry = Self { at: entries.start };
        let mut count = 0;
        let mut valid = true;
        while entry.at < entries.end {
            if entry.certificate_entry(contents).is_ok() {
                count += 1;
            } else {
                valid = false;
                entry.at = entries.end;
            }
        }
        if !valid {
            return Err(ErrorKind::Malformed);
        }
        Ok(Body::Certificate(Certificate {
            context,
            entries,
            count,
        }))
    }

    fn certificate_entry(&mut self, bytes: &[u8]) -> Result<(), ErrorKind> {
        if self.vector::<3>(bytes)?.is_empty() {
            return Err(ErrorKind::Malformed);
        }
        self.extensions(bytes)?;
        Ok(())
    }

    fn certificate_request(&mut self, bytes: &[u8]) -> Result<Body, ErrorKind> {
        let context = self.vector::<1>(bytes)?;
        let extensions = self.extensions(bytes)?;
        if extensions.entries.span.len() < 2 {
            return Err(ErrorKind::Malformed);
        }
        Ok(Body::CertificateRequest(CertificateRequest {
            context,
            extensions,
        }))
    }

    fn certificate_verify(&mut self, bytes: &[u8]) -> Result<Body, ErrorKind> {
        let algorithm = self.integer::<2>(bytes)? as u16;
        let signature = self.vector::<2>(bytes)?;
        Ok(Body::CertificateVerify(CertificateVerify {
            algorithm,
            signature,
        }))
    }

    fn structured(&mut self, kind: u8, bytes: &[u8]) -> Result<Body, ErrorKind> {
        match kind {
            1 => self.client_hello(bytes),
            2 => self.server_hello(bytes),
            4 => self.ticket(bytes),
            8 => Ok(Body::EncryptedExtensions(self.extensions(bytes)?)),
            11 => self.certificate(bytes),
            13 => self.certificate_request(bytes),
            15 => self.certificate_verify(bytes),
            _ => Err(ErrorKind::Unknown),
        }
    }
}

fn decode_structured(kind: u8, bytes: &[u8]) -> Result<Body, ErrorKind> {
    let mut cursor = Cursor { at: 0 };
    let body = cursor.structured(kind, bytes)?;
    if cursor.at != bytes.len() {
        return Err(ErrorKind::Malformed);
    }
    Ok(body)
}

/// Parse exactly one complete handshake body (RFC 8446 sections 4.1–4.6).
/// The engine checks Finished's negotiated size and `KeyUpdate`'s value.
///
/// # Errors
///
/// [`ErrorKind::Malformed`] when the bytes do not follow the syntax of
/// handshake type `kind`, and [`ErrorKind::Unknown`] for a type with no
/// body syntax here.
pub fn decode(kind: u8, bytes: &[u8]) -> Result<Body, ErrorKind> {
    match kind {
        5 => {
            if bytes.is_empty() {
                Ok(Body::EndOfEarlyData)
            } else {
                Err(ErrorKind::Malformed)
            }
        }
        20 => Ok(Body::Finished(Span {
            start: 0,
            end: bytes.len(),
        })),
        24 => {
            if bytes.len() == 1 {
                Ok(Body::KeyUpdate(bytes[0]))
            } else {
                Err(ErrorKind::Malformed)
            }
        }
        _ => decode_structured(kind, bytes),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hello_syntax_preserves_fields_for_negotiation_checks() {
        let mut hello = [0; 51];
        hello[..2].copy_from_slice(&[3, 1]);
        hello[34..].copy_from_slice(&[0, 0, 2, 0x13, 1, 1, 7, 0, 8, 0, 43, 0, 0, 0, 43, 0, 0]);
        let Ok(Body::ClientHello(fields)) = decode(1, &hello) else {
            panic!("complete ClientHello syntax");
        };
        assert_eq!(fields.legacy_version, 0x0301);
        assert_eq!(fields.compression.of(&hello), Some(&[7][..]));
        assert_eq!(fields.extensions.unwrap().entries.count, 2);
        assert!(
            matches!(decode(1, &hello[..41]), Ok(Body::ClientHello(fields)) if fields.extensions.is_none())
        );
        for len in (0..hello.len()).filter(|&len| len != 41) {
            assert!(matches!(
                decode(1, &hello[..len]),
                Err(ErrorKind::Malformed)
            ));
        }
    }

    #[test]
    fn certificate_vectors_cannot_consume_bytes_past_their_declared_extent() {
        let mut cert = [0, 0, 0, 6, 0, 0, 1, 42, 0, 0];
        assert!(matches!(decode(11, &cert), Ok(Body::Certificate(fields)) if fields.count == 1));
        cert[3] = 5;
        assert!(matches!(decode(11, &cert), Err(ErrorKind::Malformed)));
        cert[3] = 6;
        cert[6] = 0;
        assert!(matches!(decode(11, &cert), Err(ErrorKind::Malformed)));
    }

    #[test]
    fn key_update_and_ticket_policy_are_checked_after_syntax() {
        assert!(matches!(decode(24, &[255]), Ok(Body::KeyUpdate(255))));
        assert!(matches!(decode(24, &[0, 0]), Err(ErrorKind::Malformed)));
        let ticket = [255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 1, 42, 0, 0];
        assert!(
            matches!(decode(4, &ticket), Ok(Body::NewSessionTicket(t)) if t.lifetime == u32::MAX)
        );
    }
}
