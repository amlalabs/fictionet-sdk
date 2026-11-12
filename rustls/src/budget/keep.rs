//! What handling a received handshake message keeps beyond parsing it.
//!
//! A peer's certificate chain, its OCSP response and a decompressed
//! certificate message are copied out of the record they arrived in, and
//! the chain outlives the step. Room for those copies, the keep room, is
//! charged with the parse room before the message is taken
//! ([`message_room`]) and kept apart from it: the copies take their
//! payment out of it ([`CommonState::retain_keep`]) and keep it until they
//! are freed. Refusal leaves the message whole for a retry.

use alloc::vec::Vec;

use pki_types::CertificateDer;

use super::crypto::{BytePayment, PaidShared, PaidValue};
use super::{parse_room, Account};
use crate::common_state::{CommonState, Side};
use crate::compress::CertDecompressor;
use crate::enums::{AlertDescription, HandshakeType};
use crate::error::{InvalidMessage, PeerMisbehaved};
use crate::msgs::handshake::{
    CertificateChain, CompressedCertificatePayload, CERTIFICATE_MAX_SIZE_LIMIT,
};
use crate::Error;

/// A peer's certificate chain: one copy, shared by the handshake state,
/// the connection, a kernel connection and the tickets made from it. Its
/// payment is returned when the last owner frees it.
pub(crate) type PeerChain = PaidShared<CertificateChain<'static>>;

/// The parse room and the keep room for `message` (its four-byte header
/// included), as a reader on `reader`'s side handles it. `usize::MAX`,
/// which no budget admits, if a layout cannot be computed.
pub(crate) fn message_room(reader: Side, message: &[u8]) -> (usize, usize) {
    let parse = parse_room(reader, message.len());
    let Some((&typ, rest)) = message.split_first() else {
        return (parse, 0);
    };
    let body = rest.get(3..).unwrap_or_default();
    match HandshakeType::from(typ) {
        // TLS 1.2's entries are the shorter.
        HandshakeType::Certificate => (parse, chain_room(body.len(), Layout::Tls12)),
        // TLS 1.2: the OCSP response is kept beside the chain.
        HandshakeType::CertificateStatus => (parse, body.len()),
        HandshakeType::CompressedCertificate => {
            // algorithm (2), uncompressed length (3), compressed bytes. A
            // larger length is refused before anything is allocated. The
            // decompressed message is parsed too.
            let uncompressed = match body.get(2..5) {
                Some(&[a, b, c]) => u32::from_be_bytes([0, a, b, c]) as usize,
                _ => return (parse, 0),
            };
            let uncompressed = uncompressed.min(CERTIFICATE_MAX_SIZE_LIMIT);
            (
                parse.saturating_add(parse_room(reader, uncompressed)),
                uncompressed.saturating_add(chain_room(uncompressed, Layout::Tls13)),
            )
        }
        _ => (parse, 0),
    }
}

/// How a certificate message lays out its chain: what precedes the
/// entries, and the least an entry takes.
#[derive(Clone, Copy)]
enum Layout {
    /// The list's 24-bit length; each entry a 24-bit length.
    Tls12,
    /// The context's 8-bit length and the list's; each entry a 24-bit
    /// length and a 16-bit extensions length.
    Tls13,
}

impl Layout {
    fn header(self) -> usize {
        match self {
            Self::Tls12 => 3,
            Self::Tls13 => 1 + 3,
        }
    }

    fn least_entry(self) -> usize {
        match self {
            Self::Tls12 => 3,
            Self::Tls13 => 3 + 2,
        }
    }
}

/// A copy of the chain in a certificate message of `body` bytes, and the
/// shared allocation. After the header, the certificates and OCSP
/// response are disjoint wire bytes, copied one for one; each entry takes
/// at least the layout's least of them and has a descriptor in their
/// place. A message of empty entries reaches this exactly.
fn chain_room(body: usize, layout: Layout) -> usize {
    let Ok(shared) = PeerChain::allocation_bytes() else {
        return usize::MAX;
    };
    let entries = body.saturating_sub(layout.header());
    let least = layout.least_entry();
    (entries / least)
        .saturating_mul(size_of::<CertificateDer<'static>>() - least)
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

/// Copies `certs` into storage charged to `account` before it is
/// allocated: the descriptor array and each certificate at exactly their
/// lengths, and the shared allocation. `None`, allocating nothing, if the
/// budget refuses.
pub(crate) fn copy_chain<'c>(
    account: &Account,
    certs: impl ExactSizeIterator<Item = &'c [u8]> + Clone,
) -> Option<PeerChain> {
    let mut nested = certs
        .len()
        .checked_mul(size_of::<CertificateDer<'static>>());
    for cert in certs.clone() {
        nested = nested.and_then(|bytes| bytes.checked_add(cert.len()));
    }
    share_paid(account, nested?, || {
        let mut owned = Vec::with_capacity(certs.len());
        owned.extend(certs.map(|cert| CertificateDer::from(cert.to_vec())));
        CertificateChain(owned)
    })
}

/// Shares the value `build` makes in storage charged to `account` before
/// it is made: the `nested` bytes of heap the value holds, and the shared
/// allocation. `None`, making nothing, if the budget refuses.
pub(crate) fn share_paid<T>(
    account: &Account,
    nested: usize,
    build: impl FnOnce() -> T,
) -> Option<PaidShared<T>> {
    let shared = PaidShared::<T>::allocation_bytes().ok()?;
    let mut paid = super::Paid::open(account);
    if !paid.grow_by(nested.checked_add(shared)?) {
        return None;
    }
    let allocation = BytePayment::retained(paid.split(shared), shared);
    PaidValue::from_parsed(build(), paid.split(nested))
        .share(allocation)
        .ok()
}

/// The chain a session store keeps with a ticket: `chain` itself if it is
/// already paid from the store's `account` (a resumed connection's, from
/// the store), else a copy charged to it. `None` if that is refused:
/// the ticket is not kept.
pub(crate) fn store_chain(
    chain: Option<&PeerChain>,
    account: &Account,
) -> Option<Option<PeerChain>> {
    match chain {
        None => Some(None),
        Some(chain) if chain.same_account(account) => Some(Some(chain.clone())),
        Some(chain) => copy_chain(account, chain.iter().map(|cert| cert.as_ref())).map(Some),
    }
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
        let paid = self.retain_keep(nested)?;
        let allocation = BytePayment::retained(self.retain_keep(shared)?, shared);
        let mut owned = Vec::with_capacity(certs.len());
        owned.extend(certs.map(|cert| CertificateDer::from(cert.as_ref().to_vec())));
        PaidValue::from_parsed(CertificateChain(owned), paid).share(allocation)
    }

    /// Copies a chain kept from an earlier session into storage charged
    /// to this connection's budget before it is allocated. `None`,
    /// allocating nothing, if the budget refuses: the caller declines the
    /// resumption that needs it.
    pub(crate) fn charge_chain<'c>(
        &mut self,
        certs: impl ExactSizeIterator<Item = &'c [u8]> + Clone,
    ) -> Option<PeerChain> {
        copy_chain(&self.account, certs)
    }

    /// Copies received bytes into storage paid from the message's keep room.
    pub(crate) fn keep_bytes(&mut self, bytes: &[u8]) -> Result<PaidValue<Vec<u8>>, Error> {
        let paid = self.retain_keep(bytes.len())?;
        Ok(PaidValue::from_parsed(bytes.to_vec(), paid))
    }

    /// Decompresses a received certificate message into storage of its
    /// declared length, paid from the message's keep room, with the first
    /// of `decompressors` for its algorithm. Fails, alerting the peer, if
    /// none is, if the length is past the certificate limit, or if the
    /// bytes do not decompress to it.
    pub(crate) fn decompress_certificate(
        &mut self,
        decompressors: &[&dyn CertDecompressor],
        compressed: &CompressedCertificatePayload<'_>,
    ) -> Result<PaidBuffer, Error> {
        let Some(decompressor) = decompressors
            .iter()
            .find(|item| item.algorithm() == compressed.alg)
        else {
            return Err(self.send_fatal_alert(
                AlertDescription::BadCertificate,
                PeerMisbehaved::SelectedUnofferedCertCompression,
            ));
        };
        let len = compressed.uncompressed_len as usize;
        if len > CERTIFICATE_MAX_SIZE_LIMIT {
            return Err(self.send_fatal_alert(
                AlertDescription::BadCertificate,
                InvalidMessage::MessageTooLarge,
            ));
        }
        let paid = self.retain_keep(len)?;
        let mut buffer = PaidBuffer {
            bytes: alloc::vec![0; len],
            _paid: super::Paid(paid),
        };
        if decompressor
            .decompress(compressed.compressed.0.bytes(), &mut buffer.bytes)
            .is_err()
        {
            return Err(self.send_fatal_alert(
                AlertDescription::BadCertificate,
                PeerMisbehaved::InvalidCertCompression,
            ));
        }
        Ok(buffer)
    }
}

/// A buffer freed before its payment is returned.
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

#[cfg(kani)]
#[path = "../../../verification/tls/kani/share.rs"]
mod share_proofs;
