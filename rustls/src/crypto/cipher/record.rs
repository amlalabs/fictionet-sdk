//! The record ciphers a connection protects its records with: one for each
//! AEAD of the suites this crate builds with.
//!
//! The set is closed, so a connection's record protection is a plain value,
//! called without an indirect call, and forked with the connection.

use fictionet_buf::Fork;

use super::{
    InboundOpaqueMessage, InboundPlainMessage, MessageDecrypter, MessageEncrypter,
    OutboundOpaqueMessage, OutboundPlainMessage,
};
use crate::error::Error;

/// Seals a connection's outgoing records under one key.
#[derive(Fork)]
pub struct RecordEncrypter(Encrypter);

/// Opens a connection's incoming records under one key.
#[derive(Fork)]
pub struct RecordDecrypter(Decrypter);

#[derive(Fork)]
enum Encrypter {
    #[cfg(feature = "ring")]
    Tls13(crate::crypto::ring::tls13::Tls13MessageEncrypter),
    #[cfg(all(feature = "ring", feature = "tls12"))]
    Tls12Gcm(crate::crypto::ring::tls12::GcmMessageEncrypter),
    #[cfg(all(feature = "ring", feature = "tls12"))]
    Tls12ChaCha(crate::crypto::ring::tls12::ChaCha20Poly1305MessageEncrypter),
    /// Ciphers for the crate's tests that misbehave as these never do.
    #[cfg(all(test, feature = "std"))]
    Test(fakes::FakeEncrypter),
}

#[derive(Fork)]
enum Decrypter {
    #[cfg(feature = "ring")]
    Tls13(crate::crypto::ring::tls13::Tls13MessageDecrypter),
    #[cfg(all(feature = "ring", feature = "tls12"))]
    Tls12Gcm(crate::crypto::ring::tls12::GcmMessageDecrypter),
    #[cfg(all(feature = "ring", feature = "tls12"))]
    Tls12ChaCha(crate::crypto::ring::tls12::ChaCha20Poly1305MessageDecrypter),
    #[cfg(all(test, feature = "std"))]
    Test(fakes::FakeDecrypter),
}

/// Each arm of an encrypter or decrypter, named once.
macro_rules! each {
    ($kind:ident, $value:expr, $cipher:pat => $body:expr) => {
        match $value {
            #[cfg(feature = "ring")]
            $kind::Tls13($cipher) => $body,
            #[cfg(all(feature = "ring", feature = "tls12"))]
            $kind::Tls12Gcm($cipher) => $body,
            #[cfg(all(feature = "ring", feature = "tls12"))]
            $kind::Tls12ChaCha($cipher) => $body,
            #[cfg(all(test, feature = "std"))]
            $kind::Test($cipher) => $body,
        }
    };
}

impl MessageEncrypter for RecordEncrypter {
    fn encrypt(
        &mut self,
        msg: OutboundPlainMessage<'_>,
        seq: u64,
    ) -> Result<OutboundOpaqueMessage, Error> {
        each!(Encrypter, self.0, ref mut cipher => cipher.encrypt(msg, seq))
    }

    fn encrypted_payload_len(&self, payload_len: usize) -> usize {
        each!(Encrypter, self.0, ref cipher => cipher.encrypted_payload_len(payload_len))
    }

    fn encrypt_into(
        &mut self,
        msg: OutboundPlainMessage<'_>,
        seq: u64,
        record: &mut [u8],
    ) -> Result<(), Error> {
        each!(Encrypter, self.0, ref mut cipher => cipher.encrypt_into(msg, seq, record))
    }
}

impl MessageDecrypter for RecordDecrypter {
    fn decrypt<'a>(
        &mut self,
        msg: InboundOpaqueMessage<'a>,
        seq: u64,
    ) -> Result<InboundPlainMessage<'a>, Error> {
        each!(Decrypter, self.0, ref mut cipher => cipher.decrypt(msg, seq))
    }
}

#[cfg(feature = "ring")]
impl From<crate::crypto::ring::tls13::Tls13MessageEncrypter> for RecordEncrypter {
    fn from(cipher: crate::crypto::ring::tls13::Tls13MessageEncrypter) -> Self {
        Self(Encrypter::Tls13(cipher))
    }
}

#[cfg(feature = "ring")]
impl From<crate::crypto::ring::tls13::Tls13MessageDecrypter> for RecordDecrypter {
    fn from(cipher: crate::crypto::ring::tls13::Tls13MessageDecrypter) -> Self {
        Self(Decrypter::Tls13(cipher))
    }
}

#[cfg(all(feature = "ring", feature = "tls12"))]
impl From<crate::crypto::ring::tls12::GcmMessageEncrypter> for RecordEncrypter {
    fn from(cipher: crate::crypto::ring::tls12::GcmMessageEncrypter) -> Self {
        Self(Encrypter::Tls12Gcm(cipher))
    }
}

#[cfg(all(feature = "ring", feature = "tls12"))]
impl From<crate::crypto::ring::tls12::GcmMessageDecrypter> for RecordDecrypter {
    fn from(cipher: crate::crypto::ring::tls12::GcmMessageDecrypter) -> Self {
        Self(Decrypter::Tls12Gcm(cipher))
    }
}

#[cfg(all(feature = "ring", feature = "tls12"))]
impl From<crate::crypto::ring::tls12::ChaCha20Poly1305MessageEncrypter> for RecordEncrypter {
    fn from(cipher: crate::crypto::ring::tls12::ChaCha20Poly1305MessageEncrypter) -> Self {
        Self(Encrypter::Tls12ChaCha(cipher))
    }
}

#[cfg(all(feature = "ring", feature = "tls12"))]
impl From<crate::crypto::ring::tls12::ChaCha20Poly1305MessageDecrypter> for RecordDecrypter {
    fn from(cipher: crate::crypto::ring::tls12::ChaCha20Poly1305MessageDecrypter) -> Self {
        Self(Decrypter::Tls12ChaCha(cipher))
    }
}

#[cfg(all(test, feature = "std"))]
pub(crate) mod fakes {
    //! Record ciphers for tests of how the record layer copes with a
    //! cipher's output: one whose allocation is larger than the record,
    //! one that writes its key and sequence number in place of a
    //! ciphertext, one that hands records through unopened.

    use alloc::vec::Vec;
    use core::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Mutex;

    use fictionet_buf::Fork;

    use super::*;
    use crate::enums::ContentType;
    use crate::msgs::message::PrefixedPayload;
    use crate::sync::Arc;

    /// What a tagged record's payload holds: its key's number, its
    /// sequence number and its inner content type.
    pub(crate) const TAGGED: usize = 4 + 8 + 1;

    /// Every (key, sequence number) handed to a tagging encrypter, in order.
    pub(crate) type Used = Arc<Mutex<Vec<(u32, u64)>>>;

    pub(crate) enum FakeEncrypter {
        /// Encrypts nothing, into an allocation 4096 bytes larger than the
        /// record it makes.
        Roomy,
        /// Encrypts nothing; records of type `typ` come in allocations 64
        /// bytes larger than the length it reports.
        Overallocating { typ: ContentType },
        /// Encrypts under key number `epoch`: writes the key's number, the
        /// sequence number and the content type in place of a ciphertext,
        /// in an allocation `extra` bytes larger than it says, and logs
        /// what it was given in `used`.
        Tagging {
            epoch: u32,
            used: Used,
            extra: Arc<AtomicUsize>,
        },
    }

    impl From<FakeEncrypter> for RecordEncrypter {
        fn from(cipher: FakeEncrypter) -> Self {
            Self(Encrypter::Test(cipher))
        }
    }

    /// A tagging encrypter's fork logs to the same place as the original,
    /// which is what a test that forks one wants to see.
    impl Fork for FakeEncrypter {
        fn fork(&self) -> Self {
            match self {
                Self::Roomy => Self::Roomy,
                Self::Overallocating { typ } => Self::Overallocating { typ: *typ },
                Self::Tagging { epoch, used, extra } => Self::Tagging {
                    epoch: *epoch,
                    used: used.clone(),
                    extra: extra.clone(),
                },
            }
        }
    }

    impl MessageEncrypter for FakeEncrypter {
        fn encrypt(
            &mut self,
            msg: OutboundPlainMessage<'_>,
            seq: u64,
        ) -> Result<OutboundOpaqueMessage, Error> {
            let payload = match self {
                Self::Roomy => {
                    let mut payload = PrefixedPayload::with_capacity(msg.payload.len() + 4096);
                    payload.extend_from_chunks(&msg.payload);
                    payload
                }
                Self::Overallocating { typ } => {
                    let extra = if msg.typ == *typ { 64 } else { 0 };
                    let mut payload = PrefixedPayload::with_capacity(msg.payload.len() + extra);
                    payload.extend_from_chunks(&msg.payload);
                    payload
                }
                Self::Tagging { epoch, used, extra } => {
                    used.lock().unwrap().push((*epoch, seq));
                    let extra = extra.load(Ordering::SeqCst);
                    let mut payload = PrefixedPayload::with_capacity(TAGGED + extra);
                    payload.extend_from_slice(&epoch.to_be_bytes());
                    payload.extend_from_slice(&seq.to_be_bytes());
                    payload.extend_from_slice(&[u8::from(msg.typ)]);
                    payload
                }
            };
            Ok(OutboundOpaqueMessage::new(msg.typ, msg.version, payload))
        }

        fn encrypted_payload_len(&self, payload_len: usize) -> usize {
            match self {
                Self::Roomy | Self::Overallocating { .. } => payload_len,
                Self::Tagging { .. } => TAGGED,
            }
        }
    }

    /// Hands each record through as its plaintext.
    #[derive(Fork)]
    pub(crate) struct PassThrough;

    pub(crate) type FakeDecrypter = PassThrough;

    impl From<PassThrough> for RecordDecrypter {
        fn from(cipher: PassThrough) -> Self {
            Self(Decrypter::Test(cipher))
        }
    }

    impl MessageDecrypter for PassThrough {
        fn decrypt<'a>(
            &mut self,
            msg: InboundOpaqueMessage<'a>,
            _seq: u64,
        ) -> Result<InboundPlainMessage<'a>, Error> {
            Ok(msg.into_plain_message())
        }
    }

    /// `cipher` as a record layer holds it, paid from nothing.
    pub(crate) fn boxed_encrypter(
        cipher: FakeEncrypter,
    ) -> crate::budget::crypto::CryptoBox<RecordEncrypter> {
        let mut room = crate::budget::crypto::CryptoRoom::new(None);
        assert!(room.reserve(size_of::<RecordEncrypter>()));
        room.boxed::<RecordEncrypter>()
            .unwrap()
            .build(cipher.into())
    }

    /// `cipher` as a record layer holds it, paid from nothing.
    pub(crate) fn boxed_decrypter(
        cipher: PassThrough,
    ) -> crate::budget::crypto::CryptoBox<RecordDecrypter> {
        let mut room = crate::budget::crypto::CryptoRoom::new(None);
        assert!(room.reserve(size_of::<RecordDecrypter>()));
        room.boxed::<RecordDecrypter>()
            .unwrap()
            .build(cipher.into())
    }
}
