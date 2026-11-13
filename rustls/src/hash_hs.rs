use alloc::vec::Vec;

use crate::budget::crypto::{CryptoBox, CryptoRoom};
use crate::budget::{Account, Paid};
use crate::crypto::hash;
use crate::crypto::hash::Context as _;
use crate::enums::HandshakeType;
use crate::msgs::enums::HashAlgorithm;
use crate::msgs::message::{Message, MessagePayload};
use crate::Error;

/// Handshake messages kept as bytes: all of them before the hash is
/// chosen, and in TLS 1.2 with client authentication until the
/// CertificateVerify that signs them.
///
/// The bytes are paid through deallocation. Growth is admitted before
/// the message that needs it is taken ([`Self::admit`]): paid before it is
/// allocated, the old allocation included while both are live, and the
/// old payment returned after the old allocation is freed. A refusal
/// leaves the message for a retry. Bytes added past what was admitted are
/// never allocated: the bytes kept so far are freed and the transcript is
/// lost, which fails what needed it with [`Error::BudgetExhausted`].
///
/// Not `Clone`: a copy needs a payment of its own.
#[derive(fictionet_buf::Fork)]
pub(crate) struct TranscriptBytes {
    bytes: Vec<u8>,
    paid: Paid,
    lost: bool,
}

impl TranscriptBytes {
    pub(crate) fn new(account: &Account) -> Self {
        Self {
            bytes: Vec::new(),
            paid: Paid::open(account),
            lost: false,
        }
    }

    /// Makes room for `more` bytes, so they are added without allocating.
    /// `false`, changing nothing, if the budget refuses the growth.
    pub(crate) fn admit(&mut self, more: usize) -> bool {
        if self.lost {
            return true;
        }
        let Some(need) = self.bytes.len().checked_add(more) else {
            return false;
        };
        let held = self.bytes.capacity();
        if need <= held {
            return true;
        }
        // At least doubling: bytes are copied a bounded number of times.
        let grown = need.max(held.saturating_mul(2));
        if !self.paid.grow_by(grown) {
            return false;
        }
        let mut bytes = Vec::with_capacity(grown);
        bytes.extend_from_slice(&self.bytes);
        drop(core::mem::replace(&mut self.bytes, bytes));
        self.paid.shrink_by(held);
        true
    }

    fn extend(&mut self, data: &[u8]) {
        if self.lost {
            return;
        }
        if self.bytes.capacity() - self.bytes.len() < data.len() {
            drop(core::mem::take(&mut self.bytes));
            self.paid.shrink_by(self.paid.bytes());
            self.lost = true;
            return;
        }
        self.bytes.extend_from_slice(data);
    }

    /// The bytes kept, unless a growth was refused.
    pub(crate) fn bytes(&self) -> Result<&[u8], Error> {
        match self.lost {
            true => Err(Error::BudgetExhausted),
            false => Ok(&self.bytes),
        }
    }

    /// Reuses the allocation for the transcript a HelloRetryRequest
    /// restarts: the `message_hash` message of the hash so far.
    fn restart(&mut self, provider: &'static dyn hash::Hash) -> Result<(), Error> {
        let old_hash = provider.hash(self.bytes()?);
        self.bytes.clear();
        // The hash is shorter than the hello it replaces.
        self.extend(&message_hash_header(old_hash.as_ref()));
        self.extend(old_hash.as_ref());
        self.bytes().map(drop)
    }

    #[cfg(test)]
    fn try_copy(&self) -> Result<Self, Error> {
        let mut copy = Self {
            bytes: Vec::new(),
            paid: self.paid.nothing(),
            lost: self.lost,
        };
        if !copy.admit(self.bytes.len()) {
            return Err(Error::BudgetExhausted);
        }
        copy.bytes.extend_from_slice(&self.bytes);
        Ok(copy)
    }
}

#[cfg(kani)]
#[path = "../../verification/tls/kani/transcript.rs"]
mod resource_proofs;

/// The header of the `message_hash` handshake message that stands for a
/// transcript a HelloRetryRequest restarts (RFC 8446 section 4.4.1).
fn message_hash_header(hash: &[u8]) -> [u8; 4] {
    [u8::from(HandshakeType::MessageHash), 0, 0, hash.len() as u8]
}

/// Early stage buffering of handshake payloads.
///
/// Before we know the hash algorithm to use to verify the handshake, we just buffer the messages.
/// During the handshake, we may restart the transcript due to a HelloRetryRequest, reverting
/// from the `HandshakeHash` to a `HandshakeHashBuffer` again.
#[derive(fictionet_buf::Fork)]
pub(crate) struct HandshakeHashBuffer {
    buffer: TranscriptBytes,
    client_auth_enabled: bool,
}

impl HandshakeHashBuffer {
    pub(crate) fn new(account: &Account) -> Self {
        Self {
            buffer: TranscriptBytes::new(account),
            client_auth_enabled: false,
        }
    }

    /// A copy with a payment of its own.
    #[cfg(test)]
    pub(crate) fn try_copy(&self) -> Result<Self, Error> {
        Ok(Self {
            buffer: self.buffer.try_copy()?,
            client_auth_enabled: self.client_auth_enabled,
        })
    }

    /// We might be doing client auth, so need to keep a full
    /// log of the handshake.
    pub(crate) fn set_client_auth_enabled(&mut self) {
        self.client_auth_enabled = true;
    }

    /// Makes room for `more` bytes before the message that brings them is
    /// taken ([`TranscriptBytes::admit`]).
    pub(crate) fn admit(&mut self, more: usize) -> bool {
        self.buffer.admit(more)
    }

    /// Buffer a handshake message. Fails if the budget refused a growth
    /// that was not admitted.
    pub(crate) fn add_message(&mut self, m: &Message<'_>) -> Result<(), Error> {
        match &m.payload {
            MessagePayload::Handshake { encoded, .. } => self.add_raw(encoded.bytes()),
            MessagePayload::HandshakeFlight(payload) => self.add_raw(payload.bytes()),
            _ => {}
        };
        self.buffer.bytes().map(drop)
    }

    /// Buffers an encoded handshake message. Fails if the budget refused a
    /// growth that was not admitted.
    pub(crate) fn add_encoded(&mut self, encoded: &[u8]) -> Result<(), Error> {
        self.add_raw(encoded);
        self.buffer.bytes().map(drop)
    }

    /// Hash or buffer a byte slice.
    fn add_raw(&mut self, buf: &[u8]) {
        self.buffer.extend(buf);
    }

    /// Get the hash value if we were to hash `extra` too.
    pub(crate) fn hash_given(
        &self,
        provider: &'static dyn hash::Hash,
        extra: &[u8],
    ) -> Result<hash::Output, Error> {
        Ok(provider.hash_concat(&[self.buffer.bytes()?, extra]))
    }

    /// The hash, given `extra`, of the transcript a HelloRetryRequest
    /// would restart, without restarting this one.
    pub(crate) fn restarted_hash_given(
        &self,
        provider: &'static dyn hash::Hash,
        extra: &[u8],
    ) -> Result<hash::Output, Error> {
        let old_hash = provider.hash(self.buffer.bytes()?);
        let header = message_hash_header(old_hash.as_ref());
        Ok(provider.hash_concat(&[&header, old_hash.as_ref(), extra]))
    }

    /// Restarts the transcript after a HelloRetryRequest, in the same
    /// allocation.
    pub(crate) fn into_hrr_buffer(
        mut self,
        provider: &'static dyn hash::Hash,
    ) -> Result<Self, Error> {
        self.buffer.restart(provider)?;
        Ok(self)
    }

    /// We now know what hash function the verify_data will use. Only TLS
    /// 1.2 signs the transcript's bytes (`tls12`); otherwise they are freed.
    pub(crate) fn start_hash(
        self,
        provider: &'static dyn hash::Hash,
        room: &mut CryptoRoom,
        tls12: bool,
    ) -> Result<HandshakeHash, Error> {
        let mut ctx = provider.start(room)?;
        ctx.update(self.buffer.bytes()?);
        Ok(HandshakeHash {
            provider,
            ctx,
            client_auth: match self.client_auth_enabled && tls12 {
                true => Some(self.buffer),
                false => None,
            },
        })
    }
}

/// This deals with keeping a running hash of the handshake
/// payloads.  This is computed by buffering initially.  Once
/// we know what hash function we need to use we switch to
/// incremental hashing.
///
/// For client auth, we also need to buffer all the messages.
/// This is disabled in cases where client auth is not possible.
#[derive(fictionet_buf::Fork)]
pub(crate) struct HandshakeHash {
    provider: &'static dyn hash::Hash,
    ctx: CryptoBox<hash::HashContext>,

    /// buffer for client-auth.
    client_auth: Option<TranscriptBytes>,
}

impl HandshakeHash {
    /// We decided not to do client auth after all, so discard
    /// the transcript.
    pub(crate) fn abandon_client_auth(&mut self) {
        self.client_auth = None;
    }

    /// Makes room for `more` bytes in the client-authentication
    /// transcript, if one is kept ([`TranscriptBytes::admit`]).
    pub(crate) fn admit(&mut self, more: usize) -> bool {
        self.client_auth
            .as_mut()
            .map_or(true, |buffer| buffer.admit(more))
    }

    /// Hash/buffer a handshake message.
    pub(crate) fn add_message(&mut self, m: &Message<'_>) -> &mut Self {
        match &m.payload {
            MessagePayload::Handshake { encoded, .. } => self.add_raw(encoded.bytes()),
            MessagePayload::HandshakeFlight(payload) => self.add_raw(payload.bytes()),
            _ => self,
        }
    }

    /// Hash/buffer an encoded handshake message.
    pub(crate) fn add(&mut self, bytes: &[u8]) {
        self.add_raw(bytes);
    }

    /// Hash or buffer a byte slice.
    fn add_raw(&mut self, buf: &[u8]) -> &mut Self {
        self.ctx.update(buf);

        if let Some(buffer) = &mut self.client_auth {
            buffer.extend(buf);
        }

        self
    }

    /// Get the hash value if we were to hash `extra` too,
    /// using hash function `hash`.
    pub(crate) fn hash_given(&self, extra: &[u8]) -> hash::Output {
        self.ctx.fork_finish_given(extra)
    }

    /// Take the current hash value, and encapsulate it in a
    /// 'handshake_hash' handshake message.  Start this hash
    /// again, with that message at the front.
    pub(crate) fn rollup_for_hrr(&mut self) {
        let old_hash = self.ctx.fork_finish();
        self.ctx.reset();
        self.add_raw(&message_hash_header(old_hash.as_ref()));
        self.add_raw(old_hash.as_ref());
    }

    /// Get the current hash value.
    pub(crate) fn current_hash(&self) -> hash::Output {
        self.ctx.fork_finish()
    }

    /// Takes this object's buffer containing all handshake messages
    /// so far.  This method only works once; it resets the buffer
    /// to empty.
    #[cfg(feature = "tls12")]
    pub(crate) fn take_handshake_buf(&mut self) -> Option<TranscriptBytes> {
        self.client_auth.take()
    }

    /// The hashing algorithm
    pub(crate) fn algorithm(&self) -> HashAlgorithm {
        self.provider.algorithm()
    }
}

impl HandshakeHash {
    #[cfg(test)]
    pub(crate) fn try_clone(&self, room: &mut CryptoRoom) -> Result<Self, Error> {
        Ok(Self {
            provider: self.provider,
            ctx: self.ctx.fork(room)?,
            client_auth: self
                .client_auth
                .as_ref()
                .map(TranscriptBytes::try_copy)
                .transpose()?,
        })
    }
}

#[cfg(test)]
#[macro_rules_attribute::apply(test_for_each_provider)]
mod tests {
    use super::provider::hash::SHA256;
    use super::*;
    use crate::crypto::hash::Hash;
    use crate::enums::ProtocolVersion;
    use crate::msgs::base::Payload;
    use crate::msgs::handshake::{HandshakeMessagePayload, HandshakePayload};

    fn room() -> CryptoRoom {
        let mut room = CryptoRoom::new(None);
        assert!(room.reserve(2 * SHA256.start_size()));
        room
    }

    fn kept(hh: &HandshakeHash) -> Option<&[u8]> {
        hh.client_auth
            .as_ref()
            .map(|buffer| buffer.bytes().unwrap())
    }

    #[test]
    fn hashes_correctly() {
        let mut hhb = HandshakeHashBuffer::new(&None);
        assert!(hhb.admit(64));
        hhb.add_raw(b"hello");
        assert_eq!(hhb.buffer.bytes().unwrap(), b"hello");
        let mut hh = hhb.start_hash(&SHA256, &mut room(), true).unwrap();
        assert!(hh.client_auth.is_none());
        hh.add_raw(b"world");
        let h = hh.current_hash();
        let h = h.as_ref();
        assert_eq!(h[0], 0x93);
        assert_eq!(h[1], 0x6a);
        assert_eq!(h[2], 0x18);
        assert_eq!(h[3], 0x5c);
    }

    #[test]
    fn hashes_message_types() {
        // handshake protocol encoding of 0x0e 00 00 00
        let server_hello_done_message = Message {
            version: ProtocolVersion::TLSv1_2,
            payload: MessagePayload::handshake(HandshakeMessagePayload(
                HandshakePayload::ServerHelloDone,
            )),
        };

        let app_data_ignored = Message {
            version: ProtocolVersion::TLSv1_3,
            payload: MessagePayload::ApplicationData(Payload::Borrowed(b"hello")),
        };

        let end_of_early_data_flight = Message {
            version: ProtocolVersion::TLSv1_3,
            payload: MessagePayload::HandshakeFlight(Payload::Borrowed(b"\x05\x00\x00\x00")),
        };

        // buffered mode
        let mut hhb = HandshakeHashBuffer::new(&None);
        assert!(hhb.admit(64));
        hhb.add_message(&server_hello_done_message).unwrap();
        hhb.add_message(&app_data_ignored).unwrap();
        hhb.add_message(&end_of_early_data_flight).unwrap();
        assert_eq!(
            hhb.start_hash(&SHA256, &mut room(), false)
                .unwrap()
                .current_hash()
                .as_ref(),
            SHA256.hash(b"\x0e\x00\x00\x00\x05\x00\x00\x00").as_ref()
        );

        // non-buffered mode
        let mut hh = HandshakeHashBuffer::new(&None)
            .start_hash(&SHA256, &mut room(), false)
            .unwrap();
        hh.add_message(&server_hello_done_message);
        hh.add_message(&app_data_ignored);
        hh.add_message(&end_of_early_data_flight);
        assert_eq!(
            hh.current_hash().as_ref(),
            SHA256.hash(b"\x0e\x00\x00\x00\x05\x00\x00\x00").as_ref()
        );
    }

    #[cfg(feature = "tls12")]
    #[test]
    fn buffers_correctly() {
        let mut hhb = HandshakeHashBuffer::new(&None);
        assert!(hhb.admit(64));
        hhb.set_client_auth_enabled();
        hhb.add_raw(b"hello");
        let mut hh = hhb.start_hash(&SHA256, &mut room(), true).unwrap();
        assert_eq!(kept(&hh), Some(&b"hello"[..]));
        hh.add_raw(b"world");
        assert_eq!(kept(&hh), Some(&b"helloworld"[..]));
        let h = hh.current_hash();
        let h = h.as_ref();
        assert_eq!(h[0], 0x93);
        assert_eq!(h[1], 0x6a);
        assert_eq!(h[2], 0x18);
        assert_eq!(h[3], 0x5c);
        let buf = hh.take_handshake_buf().unwrap();
        assert_eq!(buf.bytes().unwrap(), b"helloworld");
    }

    #[test]
    fn tls13_keeps_no_bytes() {
        let mut hhb = HandshakeHashBuffer::new(&None);
        assert!(hhb.admit(64));
        hhb.set_client_auth_enabled();
        hhb.add_raw(b"hello");
        let hh = hhb.start_hash(&SHA256, &mut room(), false).unwrap();
        assert_eq!(kept(&hh), None);
    }

    #[test]
    fn abandon() {
        let mut hhb = HandshakeHashBuffer::new(&None);
        assert!(hhb.admit(64));
        hhb.set_client_auth_enabled();
        hhb.add_raw(b"hello");
        let mut hh = hhb.start_hash(&SHA256, &mut room(), true).unwrap();
        assert_eq!(kept(&hh), Some(&b"hello"[..]));
        hh.abandon_client_auth();
        assert_eq!(kept(&hh), None);
        hh.add_raw(b"world");
        assert_eq!(kept(&hh), None);
        let h = hh.current_hash();
        let h = h.as_ref();
        assert_eq!(h[0], 0x93);
        assert_eq!(h[1], 0x6a);
        assert_eq!(h[2], 0x18);
        assert_eq!(h[3], 0x5c);
    }

    #[test]
    fn restart_matches_the_message_hash_message() {
        let mut hhb = HandshakeHashBuffer::new(&None);
        assert!(hhb.admit(64));
        hhb.add_raw(b"hello");
        let hash = SHA256.hash(b"hello");
        let mut expected = alloc::vec![0xfe, 0, 0, 32];
        expected.extend_from_slice(hash.as_ref());
        let given = hhb.restarted_hash_given(&SHA256, b"world").unwrap();
        let hhb = hhb.into_hrr_buffer(&SHA256).unwrap();
        assert_eq!(hhb.buffer.bytes().unwrap(), &expected[..]);
        assert_eq!(
            hhb.hash_given(&SHA256, b"world").unwrap().as_ref(),
            given.as_ref()
        );
    }

    #[test]
    fn copies_correctly() {
        let mut hhb = HandshakeHashBuffer::new(&None);
        assert!(hhb.admit(64));
        hhb.set_client_auth_enabled();
        hhb.add_raw(b"hello");

        let hh = hhb.start_hash(&SHA256, &mut room(), true).unwrap();
        let hh_hash = hh.current_hash();
        let hh_hash = hh_hash.as_ref();

        // Copying the HH should result in the same current hash and bytes.
        let mut hh_prime = hh.try_clone(&mut room()).unwrap();
        let hh_prime_hash = hh_prime.current_hash();
        let hh_prime_hash = hh_prime_hash.as_ref();
        assert_eq!(hh_hash, hh_prime_hash);
        assert_eq!(kept(&hh_prime), Some(&b"hello"[..]));

        // Updating the HH copy shouldn't affect the original.
        hh_prime.add_raw(b"goodbye");
        assert_eq!(hh.current_hash().as_ref(), hh_hash);
        assert_ne!(hh_prime.current_hash().as_ref(), hh_hash);
        assert_eq!(kept(&hh), Some(&b"hello"[..]));
    }
}
