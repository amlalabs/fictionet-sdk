//! Handshake encodings both conformance endpoints build, from RFC 8446
//! section 4, and the extension lookups both do through the public codec.

use super::parse;
use fictionet_proto_tls::body::ExtensionBlock;
use fictionet_proto_tls::tls::{Algorithms, Error, Extensions};

/// Encode a handshake message.
pub fn message(kind: u8, body: &[u8]) -> Vec<u8> {
    let mut wire = vec![kind];
    wire.extend_from_slice(&u32::try_from(body.len()).unwrap().to_be_bytes()[1..]);
    wire.extend_from_slice(body);
    wire
}

/// A vector with a `prefix`-byte length.
pub fn vector(prefix: usize, bytes: &[u8]) -> Vec<u8> {
    let length = u32::try_from(bytes.len()).unwrap().to_be_bytes();
    let mut wire = length[4 - prefix..].to_vec();
    wire.extend_from_slice(bytes);
    wire
}

/// One extension.
pub fn extension(kind: u16, data: &[u8]) -> Vec<u8> {
    let mut wire = kind.to_be_bytes().to_vec();
    wire.extend_from_slice(&vector(2, data));
    wire
}

/// Two-byte identifiers.
pub fn pairs(bytes: &[u8]) -> Vec<u16> {
    bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| u16::from_be_bytes([pair[0], pair[1]]))
        .collect()
}

/// The extensions of a block in `body`, in order. A repeated type is
/// refused with `illegal_parameter` (RFC 8446 section 4.2).
pub fn entries(body: &[u8], block: ExtensionBlock) -> Result<Vec<(u16, Vec<u8>)>, u8> {
    let span = block.entries.span;
    let framed = &body[span.start - 2..span.end];
    let list = match parse::<Extensions>(framed) {
        Ok(list) => list,
        Err(Some(Error::DuplicateExtension)) => return Err(47),
        Err(_) => return Err(50),
    };
    Ok(list
        .entries
        .items(framed)
        .map(|entry| (entry.kind, entry.data.of(framed).unwrap().to_vec()))
        .collect())
}

/// The data of the first extension of `kind`.
pub fn find(entries: &[(u16, Vec<u8>)], kind: u16) -> Option<&[u8]> {
    entries
        .iter()
        .find(|(found, _)| *found == kind)
        .map(|(_, data)| data.as_slice())
}

/// The listed identifiers of a `supported_groups` or `signature_algorithms`
/// extension.
pub fn algorithms(data: &[u8]) -> Result<Vec<u16>, u8> {
    let list = parse::<Algorithms>(data).map_err(|_| 50u8)?;
    Ok(pairs(list.algorithms.span.of(data).unwrap()))
}

/// The signed content of a `CertificateVerify` (RFC 8446 section 4.4.3).
pub fn signed(label: &[u8], transcript_hash: &[u8]) -> Vec<u8> {
    let mut message = vec![0x20; 64];
    message.extend_from_slice(label);
    message.push(0);
    message.extend_from_slice(transcript_hash);
    message
}

/// The server's `CertificateVerify` context string.
pub const SERVER_CONTEXT: &[u8] = b"TLS 1.3, server CertificateVerify";
/// The client's `CertificateVerify` context string.
pub const CLIENT_CONTEXT: &[u8] = b"TLS 1.3, client CertificateVerify";

/// The `HelloRetryRequest` random (RFC 8446 section 4.1.3).
pub const RETRY_RANDOM: [u8; 32] = [
    0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c,
];

/// The signature schemes an endpoint can verify in a `CertificateVerify`:
/// the TLS 1.3 schemes main's `fictionet_crypto` checks.
pub const VERIFY_SCHEMES: [u16; 6] = [0x0403, 0x0503, 0x0807, 0x0804, 0x0805, 0x0806];

/// The DER of the first certificate entry of a Certificate body's list.
pub fn leaf(entries: &[u8]) -> Option<Vec<u8>> {
    let length = entries.get(..3)?;
    let length =
        (usize::from(length[0]) << 16) | (usize::from(length[1]) << 8) | usize::from(length[2]);
    entries.get(3..3 + length).map(<[u8]>::to_vec)
}

/// The extension types of every entry of a Certificate body's list, each
/// block checked for repeats (section 4.2).
pub fn entry_extensions(entries: &[u8]) -> Result<Vec<u16>, u8> {
    let mut kinds = Vec::new();
    let mut rest = entries;
    while !rest.is_empty() {
        let length = rest.get(..3).ok_or(50u8)?;
        let length =
            (usize::from(length[0]) << 16) | (usize::from(length[1]) << 8) | usize::from(length[2]);
        rest = rest.get(3 + length..).ok_or(50u8)?;
        let block = rest.get(..2).ok_or(50u8)?;
        let block = 2 + usize::from(u16::from_be_bytes([block[0], block[1]]));
        let framed = rest.get(..block).ok_or(50u8)?;
        let list = match parse::<Extensions>(framed) {
            Ok(list) => list,
            Err(Some(Error::DuplicateExtension)) => return Err(47),
            Err(_) => return Err(50),
        };
        kinds.extend(list.entries.items(framed).map(|entry| entry.kind));
        rest = &rest[block..];
    }
    Ok(kinds)
}

/// A Certificate message with an empty context (section 4.4.2).
pub fn certificate(chain: &[Vec<u8>]) -> Vec<u8> {
    let mut entries = Vec::new();
    for certificate in chain {
        entries.extend_from_slice(&vector(3, certificate));
        entries.extend_from_slice(&vector(2, &[]));
    }
    let mut body = vector(1, &[]);
    body.extend_from_slice(&vector(3, &entries));
    message(11, &body)
}

/// A `CertificateVerify` message.
pub fn certificate_verify(scheme: u16, signature: &[u8]) -> Vec<u8> {
    let mut body = scheme.to_be_bytes().to_vec();
    body.extend_from_slice(&vector(2, signature));
    message(15, &body)
}
