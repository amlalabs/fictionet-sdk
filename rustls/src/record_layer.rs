use core::cmp::min;

use crate::budget::crypto::CryptoBox;
use crate::crypto::cipher::{
    InboundOpaqueMessage, MessageDecrypter, MessageEncrypter, RecordDecrypter, RecordEncrypter,
};
use crate::error::Error;
use crate::log::trace;
use crate::msgs::fragmenter::MAX_FRAGMENT_LEN;
use crate::msgs::message::{InboundPlainMessage, OutboundOpaqueMessage, OutboundPlainMessage};

#[derive(PartialEq, fictionet_buf::Fork)]
#[cfg_attr(feature = "explore", derive(Clone, Copy, Debug, Eq, Hash))]
pub(crate) enum DirectionState {
    /// No keying material.
    Invalid,

    /// Keying material present, but not yet in use.
    Prepared,

    /// Keying material in use.
    Active,
}

/// Record layer that tracks decryption and encryption keys.
#[derive(fictionet_buf::Fork)]
pub(crate) struct RecordLayer {
    message_encrypter: Option<CryptoBox<RecordEncrypter>>,
    message_decrypter: Option<CryptoBox<RecordDecrypter>>,
    write_seq_max: u64,
    write_seq: u64,
    read_seq: u64,
    has_decrypted: bool,
    encrypt_state: DirectionState,
    decrypt_state: DirectionState,

    // Message encrypted with other keys may be encountered, so failures
    // should be swallowed by the caller.  This struct tracks the amount
    // of message size this is allowed for.
    trial_decryption_len: Option<usize>,

    /// How many keys each direction has had, for explorations: the keys
    /// themselves are not compared, and a key update starts the sequence
    /// numbers again.
    #[cfg(feature = "explore")]
    write_keys: u64,
    #[cfg(feature = "explore")]
    read_keys: u64,
}

impl RecordLayer {
    /// Create new record layer with no keys.
    pub(crate) fn new() -> Self {
        Self {
            message_encrypter: None,
            message_decrypter: None,
            write_seq_max: 0,
            write_seq: 0,
            read_seq: 0,
            has_decrypted: false,
            encrypt_state: DirectionState::Invalid,
            decrypt_state: DirectionState::Invalid,
            trial_decryption_len: None,
            #[cfg(feature = "explore")]
            write_keys: 0,
            #[cfg(feature = "explore")]
            read_keys: 0,
        }
    }

    /// What the record layer holds, for explorations.
    #[cfg(feature = "explore")]
    pub(crate) fn snapshot(&self) -> crate::explore::Record {
        crate::explore::Record {
            write_seq: self.write_seq,
            write_seq_max: self.write_seq_max,
            read_seq: self.read_seq,
            write_keys: self.write_keys,
            read_keys: self.read_keys,
            encrypting: self.encrypt_state,
            decrypting: self.decrypt_state,
            has_decrypted: self.has_decrypted,
            trial_decryption: self.trial_decryption_len,
        }
    }

    #[cfg(test)]
    pub(crate) fn cipher_bytes(&self) -> usize {
        self.message_encrypter
            .as_ref()
            .map_or(0, |cipher| size_of_val(&**cipher))
            + self
                .message_decrypter
                .as_ref()
                .map_or(0, |cipher| size_of_val(&**cipher))
    }

    /// Decrypt a TLS message.
    ///
    /// `encr` is a decoded message allegedly received from the peer.
    /// If it can be decrypted, its decryption is returned.  Otherwise,
    /// an error is returned.
    pub(crate) fn decrypt_incoming<'a>(
        &mut self,
        encr: InboundOpaqueMessage<'a>,
    ) -> Result<Option<Decrypted<'a>>, Error> {
        if self.decrypt_state != DirectionState::Active {
            // An unprotected record carries at most 2^14 bytes (RFC 8446
            // section 5.1, RFC 5246 section 6.2.1).
            if encr.payload.len() > MAX_FRAGMENT_LEN {
                return Err(Error::PeerSentOversizedRecord);
            }
            return Ok(Some(Decrypted {
                want_close_before_decrypt: false,
                plaintext: encr.into_plain_message(),
            }));
        }

        // Set to `true` if the peer appears to getting close to encrypting
        // too many messages with this key.
        //
        // Perhaps if we send an alert well before their counter wraps, a
        // buggy peer won't make a terrible mistake here?
        //
        // Note that there's no reason to refuse to decrypt: the security
        // failure has already happened.
        let want_close_before_decrypt = self.read_seq == SEQ_SOFT_LIMIT;

        let encrypted_len = encr.payload.len();
        match self
            .message_decrypter
            .as_mut()
            .expect("active decrypter")
            .decrypt(encr, self.read_seq)
        {
            Ok(plaintext) => {
                self.read_seq += 1;
                if !self.has_decrypted {
                    self.has_decrypted = true;
                }
                Ok(Some(Decrypted {
                    want_close_before_decrypt,
                    plaintext,
                }))
            }
            Err(Error::DecryptError) if self.doing_trial_decryption(encrypted_len) => {
                trace!("Dropping undecryptable message after aborted early_data");
                Ok(None)
            }
            Err(err) => Err(err),
        }
    }

    /// Encrypt a TLS message.
    ///
    /// `plain` is a TLS message we'd like to send.  This function
    /// panics if the requisite keying material hasn't been established yet.
    pub(crate) fn encrypt_outgoing(
        &mut self,
        plain: OutboundPlainMessage<'_>,
    ) -> OutboundOpaqueMessage {
        debug_assert!(self.encrypt_state == DirectionState::Active);
        assert!(self.next_pre_encrypt_action() != PreEncryptAction::Refuse);
        let seq = self.write_seq;
        self.write_seq += 1;
        self.message_encrypter
            .as_mut()
            .expect("active encrypter")
            .encrypt(plain, seq)
            .unwrap()
    }

    /// Encrypts `plain` as [`Self::encrypt_outgoing`] does, into `record`,
    /// which is exactly the encoded length of the record it makes.
    pub(crate) fn encrypt_outgoing_into(
        &mut self,
        plain: OutboundPlainMessage<'_>,
        record: &mut [u8],
    ) {
        debug_assert!(self.encrypt_state == DirectionState::Active);
        assert!(self.next_pre_encrypt_action() != PreEncryptAction::Refuse);
        let seq = self.write_seq;
        self.write_seq += 1;
        self.message_encrypter
            .as_mut()
            .expect("active encrypter")
            .encrypt_into(plain, seq, record)
            .unwrap()
    }

    /// Prepare to use the given `MessageEncrypter` for future message encryption.
    /// It is not used until you call `start_encrypting`.
    pub(crate) fn prepare_message_encrypter(
        &mut self,
        cipher: CryptoBox<RecordEncrypter>,
        max_messages: u64,
    ) {
        self.message_encrypter = Some(cipher);
        #[cfg(feature = "explore")]
        {
            self.write_keys += 1;
        }
        self.write_seq = 0;
        self.write_seq_max = min(SEQ_SOFT_LIMIT, max_messages);
        self.encrypt_state = DirectionState::Prepared;
    }

    /// Prepare to use the given `MessageDecrypter` for future message decryption.
    /// It is not used until you call `start_decrypting`.
    pub(crate) fn prepare_message_decrypter(&mut self, cipher: CryptoBox<RecordDecrypter>) {
        self.message_decrypter = Some(cipher);
        #[cfg(feature = "explore")]
        {
            self.read_keys += 1;
        }
        self.read_seq = 0;
        self.decrypt_state = DirectionState::Prepared;
    }

    /// Start using the `MessageEncrypter` previously provided to the previous
    /// call to `prepare_message_encrypter`.
    pub(crate) fn start_encrypting(&mut self) {
        debug_assert!(self.encrypt_state == DirectionState::Prepared);
        self.encrypt_state = DirectionState::Active;
    }

    /// Start using the `MessageDecrypter` previously provided to the previous
    /// call to `prepare_message_decrypter`.
    pub(crate) fn start_decrypting(&mut self) {
        debug_assert!(self.decrypt_state == DirectionState::Prepared);
        self.decrypt_state = DirectionState::Active;
    }

    /// Set and start using the given `MessageEncrypter` for future outgoing
    /// message encryption.
    pub(crate) fn set_message_encrypter(
        &mut self,
        cipher: CryptoBox<RecordEncrypter>,
        max_messages: u64,
    ) {
        self.prepare_message_encrypter(cipher, max_messages);
        self.start_encrypting();
    }

    /// Set and start using the given `MessageDecrypter` for future incoming
    /// message decryption.
    pub(crate) fn set_message_decrypter(&mut self, cipher: CryptoBox<RecordDecrypter>) {
        self.prepare_message_decrypter(cipher);
        self.start_decrypting();
        self.trial_decryption_len = None;
    }

    /// Set and start using the given `MessageDecrypter` for future incoming
    /// message decryption, and enable "trial decryption" mode for when TLS1.3
    /// 0-RTT is attempted but rejected by the server.
    pub(crate) fn set_message_decrypter_with_trial_decryption(
        &mut self,
        cipher: CryptoBox<RecordDecrypter>,
        max_length: usize,
    ) {
        self.prepare_message_decrypter(cipher);
        self.start_decrypting();
        self.trial_decryption_len = Some(max_length);
    }

    pub(crate) fn finish_trial_decryption(&mut self) {
        self.trial_decryption_len = None;
    }

    pub(crate) fn next_pre_encrypt_action(&self) -> PreEncryptAction {
        self.pre_encrypt_action(0)
    }

    /// Return a remedial action when we are near to encrypting too many messages.
    ///
    /// `add` is added to the current sequence number.  `add` as `0` means
    /// "the next message processed by `encrypt_outgoing`"
    pub(crate) fn pre_encrypt_action(&self, add: u64) -> PreEncryptAction {
        match self.write_seq.saturating_add(add) {
            SEQ_HARD_LIMIT.. => PreEncryptAction::Refuse,
            v if v >= self.write_seq_max => PreEncryptAction::RefreshOrClose,
            _ => PreEncryptAction::Nothing,
        }
    }

    pub(crate) fn is_encrypting(&self) -> bool {
        self.encrypt_state == DirectionState::Active
    }

    pub(crate) fn is_decrypting(&self) -> bool {
        self.decrypt_state == DirectionState::Active
    }

    /// Return true if we have ever decrypted a message. This is used in place
    /// of checking the read_seq since that will be reset on key updates.
    pub(crate) fn has_decrypted(&self) -> bool {
        self.has_decrypted
    }

    pub(crate) fn write_seq(&self) -> u64 {
        self.write_seq
    }

    pub(crate) fn read_seq(&self) -> u64 {
        self.read_seq
    }

    pub(crate) fn encrypted_len(&self, payload_len: usize) -> usize {
        self.message_encrypter
            .as_ref()
            .map_or(payload_len, |cipher| {
                cipher.encrypted_payload_len(payload_len)
            })
    }

    fn doing_trial_decryption(&mut self, requested: usize) -> bool {
        match self
            .trial_decryption_len
            .and_then(|value| value.checked_sub(requested))
        {
            Some(remaining) => {
                self.trial_decryption_len = Some(remaining);
                true
            }
            _ => false,
        }
    }
}

/// Result of decryption.
#[derive(Debug)]
pub(crate) struct Decrypted<'a> {
    /// Whether the peer appears to be getting close to encrypting too many messages with this key.
    pub(crate) want_close_before_decrypt: bool,
    /// The decrypted message.
    pub(crate) plaintext: InboundPlainMessage<'a>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum PreEncryptAction {
    /// No action is needed before calling `encrypt_outgoing`
    Nothing,

    /// A `key_update` request should be sent ASAP.
    ///
    /// If that is not possible (for example, the connection is TLS1.2), a `close_notify`
    /// alert should be sent instead.
    RefreshOrClose,

    /// Do not call `encrypt_outgoing` further, it will panic rather than
    /// over-use the key.
    Refuse,
}

const SEQ_SOFT_LIMIT: u64 = 0xffff_ffff_ffff_0000u64;
const SEQ_HARD_LIMIT: u64 = 0xffff_ffff_ffff_fffeu64;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pre_encrypt_action_checks_limits() {
        let action = |write_seq_max, write_seq, add| {
            let mut record_layer = RecordLayer::new();
            record_layer.write_seq_max = write_seq_max;
            record_layer.write_seq = write_seq;
            record_layer.pre_encrypt_action(add)
        };

        assert_eq!(action(10, 8, 1), PreEncryptAction::Nothing);
        assert_eq!(action(10, 8, 2), PreEncryptAction::RefreshOrClose);
        assert_eq!(action(10, 11, 0), PreEncryptAction::RefreshOrClose);
        assert_eq!(
            action(SEQ_SOFT_LIMIT, SEQ_HARD_LIMIT - 1, 0),
            PreEncryptAction::RefreshOrClose
        );
        assert_eq!(
            action(SEQ_SOFT_LIMIT, SEQ_HARD_LIMIT - 1, 1),
            PreEncryptAction::Refuse
        );
    }

    #[test]
    fn test_has_decrypted() {
        use crate::{ContentType, ProtocolVersion};

        let cipher = || {
            crate::crypto::cipher::fakes::boxed_decrypter(crate::crypto::cipher::fakes::PassThrough)
        };

        // A record layer starts out invalid, having never decrypted.
        let mut record_layer = RecordLayer::new();
        assert!(matches!(
            record_layer.decrypt_state,
            DirectionState::Invalid
        ));
        assert_eq!(record_layer.read_seq, 0);
        assert!(!record_layer.has_decrypted());

        // Preparing the record layer should update the decrypt state, but shouldn't affect whether it
        // has decrypted.
        record_layer.prepare_message_decrypter(cipher());
        assert!(matches!(
            record_layer.decrypt_state,
            DirectionState::Prepared
        ));
        assert_eq!(record_layer.read_seq, 0);
        assert!(!record_layer.has_decrypted());

        // Starting decryption should update the decrypt state, but not affect whether it has decrypted.
        record_layer.start_decrypting();
        assert!(matches!(record_layer.decrypt_state, DirectionState::Active));
        assert_eq!(record_layer.read_seq, 0);
        assert!(!record_layer.has_decrypted());

        // Decrypting a message should update the read_seq and track that we have now performed
        // a decryption.
        record_layer
            .decrypt_incoming(InboundOpaqueMessage::new(
                ContentType::Handshake,
                ProtocolVersion::TLSv1_2,
                &mut [0xC0, 0xFF, 0xEE],
            ))
            .unwrap();
        assert!(matches!(record_layer.decrypt_state, DirectionState::Active));
        assert_eq!(record_layer.read_seq, 1);
        assert!(record_layer.has_decrypted());

        // Resetting the record layer message decrypter (as if a key update occurred) should reset
        // the read_seq number, but not our knowledge of whether we have decrypted previously.
        record_layer.set_message_decrypter(cipher());
        assert!(matches!(record_layer.decrypt_state, DirectionState::Active));
        assert_eq!(record_layer.read_seq, 0);
        assert!(record_layer.has_decrypted());
    }
}

#[cfg(all(test, feature = "std", feature = "ring"))]
mod costs {
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::testing::Limit;
    use crate::budget::{crypto::CryptoRoom, BudgetHandle};
    use crate::crypto::cipher::{AeadKey, Iv, OutboundChunks};
    use crate::{ContentType, ProtocolVersion, SupportedCipherSuite};

    type Pair = (CryptoBox<RecordEncrypter>, CryptoBox<RecordDecrypter>);
    const NO_REQUESTS: Linear = Linear {
        num: 0,
        den: 1,
        fixed: 0,
    };

    fn size(suite: SupportedCipherSuite) -> usize {
        match suite {
            SupportedCipherSuite::Tls13(suite) => {
                suite.aead_alg.encrypter_size() + suite.aead_alg.decrypter_size()
            }
            #[cfg(feature = "tls12")]
            SupportedCipherSuite::Tls12(suite) => {
                suite.aead_alg.encrypter_size() + suite.aead_alg.decrypter_size()
            }
        }
    }

    fn pair(suite: SupportedCipherSuite, room: &mut CryptoRoom) -> Result<Pair, Error> {
        match suite {
            SupportedCipherSuite::Tls13(suite) => {
                let key = || AeadKey::from([7; 32]).with_length(suite.aead_alg.key_len());
                let encrypter = suite.aead_alg.encrypter(key(), Iv::default(), room)?;
                let decrypter = suite.aead_alg.decrypter(key(), Iv::default(), room)?;
                Ok((encrypter, decrypter))
            }
            #[cfg(feature = "tls12")]
            SupportedCipherSuite::Tls12(suite) => {
                let shape = suite.aead_alg.key_block_shape();
                let key = || AeadKey::from([7; 32]).with_length(shape.enc_key_len);
                let iv = [0; 12];
                let explicit = [0; 8];
                let encrypter = suite.aead_alg.encrypter(
                    key(),
                    &iv[..shape.fixed_iv_len],
                    &explicit[..shape.explicit_nonce_len],
                    room,
                )?;
                let decrypter = suite
                    .aead_alg
                    .decrypter(key(), &iv[..shape.fixed_iv_len], room)?;
                Ok((encrypter, decrypter))
            }
        }
    }

    #[test]
    fn cipher_replacement_keeps_old_and_new_keys_paid() {
        let payload = [3; MAX_FRAGMENT_LEN];
        let mut record = [0; MAX_FRAGMENT_LEN + 64];
        for suite in crate::crypto::ring::default_provider().cipher_suites {
            let bytes = size(suite);
            for limit in [0, bytes - 1, bytes, 2 * bytes - 1, 2 * bytes] {
                let budget = Limit::new(limit);
                let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
                let mut costs = Costs::new("record cipher ownership");
                let first = costs.step(0, 0, NO_REQUESTS, || {
                    let admitted = room.reserve(bytes);
                    assert_eq!(admitted, limit >= bytes);
                    if !admitted {
                        assert!(matches!(
                            pair(suite, &mut room),
                            Err(Error::InvalidCryptoBudget)
                        ));
                        return Charged::new(None, 0);
                    }
                    Charged::new(Some(pair(suite, &mut room).unwrap()), bytes)
                });
                if let Some((enc, dec)) = first {
                    let mut layer = RecordLayer::new();
                    layer.set_message_encrypter(enc, u64::MAX);
                    layer.set_message_decrypter(dec);
                    costs.step(0, budget.used(), NO_REQUESTS, || {
                        let admitted = room.reserve(bytes);
                        assert_eq!(admitted, limit == 2 * bytes);
                        if admitted {
                            let (enc, dec) = pair(suite, &mut room).unwrap();
                            assert_eq!(budget.used(), 2 * bytes);
                            layer.set_message_encrypter(enc, u64::MAX);
                            layer.set_message_decrypter(dec);
                        } else {
                            assert!(matches!(
                                pair(suite, &mut room),
                                Err(Error::InvalidCryptoBudget)
                            ));
                        }
                        assert_eq!(budget.used(), bytes);
                        Charged::new((), if admitted { bytes } else { 0 })
                    });
                    costs.step(payload.len(), budget.used(), NO_REQUESTS, || {
                        let len = 5 + layer.encrypted_len(payload.len());
                        layer.encrypt_outgoing_into(
                            OutboundPlainMessage {
                                typ: ContentType::ApplicationData,
                                version: ProtocolVersion::TLSv1_2,
                                payload: OutboundChunks::Single(&payload),
                            },
                            &mut record[..len],
                        );
                        let plain = layer
                            .decrypt_incoming(InboundOpaqueMessage::new(
                                ContentType::ApplicationData,
                                ProtocolVersion::TLSv1_2,
                                &mut record[5..len],
                            ))
                            .unwrap()
                            .unwrap();
                        assert_eq!(plain.plaintext.payload, payload);
                        drop(layer);
                        assert_eq!(budget.used(), 0);
                        Charged::new((), 0)
                    });
                }
                assert_eq!(costs.live(), 0);
                costs.print();
            }
        }
    }
}
