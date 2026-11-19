//! TLS keying material exporters (RFC 8446, section 7.5).

use alloc::vec::Vec;

use crate::{
    control::{Connection, Output},
    transport::{ReadState, Session, Transport},
};

/// Hash selected by the negotiated cipher suite.
#[derive(Clone, Copy)]
pub enum Hash {
    /// SHA-256 with a 32-byte output.
    Sha256,
    /// SHA-384 with a 48-byte output.
    Sha384,
}

impl Hash {
    const fn output_len(self) -> usize {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
        }
    }
}

/// Digest or secret with the negotiated hash's output length.
pub enum Digest {
    /// SHA-256 output.
    Sha256([u8; 32]),
    /// SHA-384 output.
    Sha384([u8; 48]),
}

impl Digest {
    /// The hash this digest is an output of.
    #[must_use]
    pub const fn hash(&self) -> Hash {
        match self {
            Self::Sha256(_) => Hash::Sha256,
            Self::Sha384(_) => Hash::Sha384,
        }
    }

    const fn bytes(&self) -> &[u8] {
        match self {
            Self::Sha256(digest) => digest,
            Self::Sha384(digest) => digest,
        }
    }
}

/// Cryptographic services only. `expand_digest` expands to one hash
/// output; `expand` returns exactly the requested output length. Both
/// perform HKDF-Expand-Label with the TLS 1.3 label prefix.
pub trait Hkdf {
    /// Hashes the supplied octets.
    fn hash(&self, hash: Hash, bytes: &[u8]) -> Digest;
    /// Expands a TLS label to one digest.
    fn expand_digest(&self, hash: Hash, secret: &[u8], label: &[u8], context: &[u8]) -> Digest;
    /// Expands a TLS label to the requested number of bytes.
    fn expand(
        &self,
        hash: Hash,
        secret: &[u8],
        label: &[u8],
        context: &[u8],
        len: usize,
    ) -> Vec<u8>;
}

/// Normal and early exporter secrets for one connection, each installed by
/// the handshake. A secret's hash is the hash of its digest, so the two
/// cannot disagree.
pub struct Exporters {
    /// `exporter_master_secret`, once the server's Finished is in the transcript.
    pub normal: Option<Digest>,
    /// `early_exporter_master_secret`, when the `ClientHello` offered a PSK.
    pub early: Option<Digest>,
}

impl Exporters {
    /// Creates exporter slots with no installed secrets.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            normal: None,
            early: None,
        }
    }
}

impl Default for Exporters {
    fn default() -> Self {
        Self::new()
    }
}

const fn label_ascii(label: &[u8]) -> bool {
    let mut at = 0;
    while at < label.len() {
        let byte = label[at];
        if (byte == 0) | (byte >= 128) {
            return false;
        }
        at += 1;
    }
    true
}

impl Digest {
    fn derive<C: Hkdf>(
        &self,
        crypto: &C,
        label: &[u8],
        context: Option<&[u8]>,
        len: usize,
    ) -> Vec<u8> {
        let hash = self.hash();
        let empty_hash = crypto.hash(hash, &[]);
        let derived = crypto.expand_digest(hash, self.bytes(), label, empty_hash.bytes());
        let context_hash = match context {
            Some(context) => crypto.hash(hash, context),
            None => empty_hash,
        };
        crypto.expand(
            hash,
            derived.bytes(),
            b"exporter",
            context_hash.bytes(),
            len,
        )
    }

    fn checked<C: Hkdf>(
        &self,
        crypto: &C,
        label: &[u8],
        context: Option<&[u8]>,
        len: usize,
    ) -> Option<Vec<u8>> {
        if len > 255 * self.hash().output_len() {
            return None;
        }
        if label.is_empty() | (label.len() > 249) {
            return None;
        }
        if !label_ascii(label) {
            return None;
        }
        Some(self.derive(crypto, label, context, len))
    }
}

impl<B, S> Connection<B, S> {
    fn export<C: Hkdf>(
        &self,
        crypto: &C,
        early: bool,
        label: &[u8],
        context: Option<&[u8]>,
        len: usize,
    ) -> Option<Vec<u8>> {
        let secret = if early {
            &self.exporters.early
        } else {
            if !self.progress.client_finished {
                return None;
            }
            &self.exporters.normal
        };
        match secret {
            Some(secret) => secret.checked(crypto, label, context, len),
            None => None,
        }
    }
}

impl<B, S, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, S>, P, T>, Output<E>, N>
{
    fn export_value<C: Hkdf>(
        &self,
        crypto: &C,
        early: bool,
        label: &[u8],
        context: Option<&[u8]>,
        len: usize,
    ) -> Option<Vec<u8>> {
        if !self.output_room(1) {
            return None;
        }
        match self.read_state() {
            ReadState::Open(session) | ReadState::Closed(session) => {
                session.state.export(crypto, early, label, context, len)
            }
            ReadState::Failed => None,
        }
    }

    /// Returns false without changing the connection or running HKDF
    /// when the command is unavailable, invalid, or the queue is full.
    pub fn export_keying_material<C: Hkdf>(
        &mut self,
        crypto: &C,
        early: bool,
        label: &[u8],
        context: Option<&[u8]>,
        len: usize,
    ) -> bool {
        let Some(bytes) = self.export_value(crypto, early, label, context, len) else {
            return false;
        };
        self.emit(Output::Exported { bytes, early }).is_ok()
    }
}
