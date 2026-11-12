//! What handling a received handshake message keeps beyond parsing it.
//!
//! A peer's certificate chain, its OCSP response and a decompressed
//! certificate message are copied out of the record they arrived in, and
//! the chain outlives the step. The room for those copies is charged with
//! the parse room, before the message is taken ([`keep_room`]); the copies
//! take their payment out of it ([`CommonState::retain_parse`]) and keep it
//! until they are freed. Refusal leaves the message whole for a retry.

use alloc::vec::Vec;

use pki_types::CertificateDer;

use super::crypto::{BytePayment, PaidShared, PaidValue};
use super::parse_room;
use crate::common_state::{CommonState, Side};
use crate::enums::HandshakeType;
use crate::msgs::handshake::{CertificateChain, CERTIFICATE_MAX_SIZE_LIMIT};
use crate::Error;

/// A peer's certificate chain: one copy, shared by the handshake state,
/// the connection, a kernel connection and the tickets made from it. Its
/// payment is returned when the last owner frees it.
pub(crate) type PeerChain = PaidShared<CertificateChain<'static>>;

/// The least a certificate entry takes on the wire: TLS 1.2's 24-bit
/// length (TLS 1.3 adds a 16-bit extensions length).
const LEAST_ENTRY: usize = 3;

/// The room, besides its parse room, for what handling `message` (its
/// four-byte header included) keeps. `usize::MAX`, which no budget admits,
/// if a layout cannot be computed.
pub(crate) fn keep_room(reader: Side, message: &[u8]) -> usize {
    let Some((&typ, rest)) = message.split_first() else {
        return 0;
    };
    let body = rest.get(3..).unwrap_or_default();
    match HandshakeType::from(typ) {
        HandshakeType::Certificate => chain_room(body.len()),
        // TLS 1.2: the OCSP response is kept beside the chain.
        HandshakeType::CertificateStatus => body.len(),
        HandshakeType::CompressedCertificate => {
            // algorithm (2), uncompressed length (3), compressed bytes. A
            // larger length is refused before anything is allocated.
            let uncompressed = match body.get(2..5) {
                Some(&[a, b, c]) => u32::from_be_bytes([0, a, b, c]) as usize,
                _ => return 0,
            };
            let uncompressed = uncompressed.min(CERTIFICATE_MAX_SIZE_LIMIT);
            uncompressed
                .saturating_add(parse_room(reader, uncompressed))
                .saturating_add(chain_room(uncompressed))
        }
        _ => 0,
    }
}

/// A copy of the chain in a certificate message of `body` bytes, and the
/// shared allocation. After the list's 24-bit length, the certificates
/// and OCSP response are disjoint wire bytes, copied one for one; each
/// entry takes at least [`LEAST_ENTRY`] of them and has a descriptor in
/// their place. A TLS 1.2 message of empty entries reaches this exactly.
fn chain_room(body: usize) -> usize {
    let Ok(shared) = PeerChain::allocation_bytes() else {
        return usize::MAX;
    };
    let entries = body.saturating_sub(3);
    (entries / LEAST_ENTRY)
        .saturating_mul(size_of::<CertificateDer<'static>>() - LEAST_ENTRY)
        .saturating_add(entries)
        .saturating_add(shared)
}

/// The heap a copy of `certs` takes: its descriptor array and each
/// certificate, at exactly their lengths.
fn chain_bytes<'c>(certs: impl ExactSizeIterator<Item = &'c CertificateDer<'c>>) -> Option<usize> {
    let mut bytes = certs
        .len()
        .checked_mul(size_of::<CertificateDer<'static>>());
    for cert in certs {
        bytes = bytes.and_then(|bytes| bytes.checked_add(cert.as_ref().len()));
    }
    bytes
}

/// What [`CommonState::keep_chain`] charges for a copy of `certs`.
#[cfg(test)]
pub(crate) fn paid_for(certs: &[CertificateDer<'_>]) -> usize {
    chain_bytes(certs.iter()).unwrap() + PeerChain::allocation_bytes().unwrap()
}

impl CommonState {
    /// Copies a received chain into storage paid from the message's keep
    /// room. The descriptor array and each certificate are allocated at
    /// exactly their length.
    pub(crate) fn keep_chain<'c, I>(&mut self, certs: I) -> Result<PeerChain, Error>
    where
        I: IntoIterator<Item = &'c CertificateDer<'c>>,
        I::IntoIter: ExactSizeIterator + Clone,
    {
        let certs = certs.into_iter();
        let nested = chain_bytes(certs.clone()).ok_or(Error::InvalidCryptoBudget)?;
        let shared = PeerChain::allocation_bytes()?;
        let paid = self.retain_parse(nested)?;
        let allocation = BytePayment::retained(self.retain_parse(shared)?, shared);
        let mut owned = Vec::with_capacity(certs.len());
        owned.extend(certs.map(|cert| CertificateDer::from(cert.as_ref().to_vec())));
        PaidValue::from_parsed(CertificateChain(owned), paid).share(allocation)
    }

    /// Copies a chain kept from an earlier session into storage charged
    /// to this connection's budget before it is allocated. `None`,
    /// allocating nothing, if the budget refuses: the caller declines the
    /// resumption that needs it.
    pub(crate) fn charge_chain(&mut self, chain: &[CertificateDer<'_>]) -> Option<PeerChain> {
        let bytes = chain_bytes(chain.iter())?;
        let shared = PeerChain::allocation_bytes().ok()?;
        let mut paid = super::Paid::open(&self.account);
        if !paid.grow_by(bytes.checked_add(shared)?) {
            return None;
        }
        let allocation = BytePayment::retained(paid.split(shared), shared);
        let mut owned = Vec::with_capacity(chain.len());
        owned.extend(
            chain
                .iter()
                .map(|cert| CertificateDer::from(cert.as_ref().to_vec())),
        );
        PaidValue::from_parsed(CertificateChain(owned), paid.split(bytes))
            .share(allocation)
            .ok()
    }

    /// Copies received bytes into storage paid from the message's keep room.
    pub(crate) fn keep_bytes(&mut self, bytes: &[u8]) -> Result<PaidValue<Vec<u8>>, Error> {
        let paid = self.retain_parse(bytes.len())?;
        Ok(PaidValue::from_parsed(bytes.to_vec(), paid))
    }

    /// Zeroed storage of `len` bytes, paid from the message's keep room.
    pub(crate) fn keep_zeroed(&mut self, len: usize) -> Result<PaidBuffer, Error> {
        let paid = self.retain_parse(len)?;
        Ok(PaidBuffer {
            bytes: alloc::vec![0; len],
            _paid: super::Paid(paid),
        })
    }
}

/// A writable buffer freed before its payment is returned.
pub(crate) struct PaidBuffer {
    bytes: Vec<u8>,
    _paid: super::Paid,
}

impl core::ops::Deref for PaidBuffer {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.bytes
    }
}

impl core::ops::DerefMut for PaidBuffer {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }
}
