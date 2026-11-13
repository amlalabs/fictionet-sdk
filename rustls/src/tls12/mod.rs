use alloc::vec::Vec;
use core::fmt;

use zeroize::Zeroize;

use crate::budget::crypto::{BytePayment, CryptoBox, CryptoBytes, CryptoRoom};
use crate::common_state::{CommonState, Side};
use crate::conn::ConnectionRandoms;
use crate::crypto;
use crate::crypto::cipher::{
    AeadKey, RecordDecrypter, RecordEncrypter, Tls12AeadAlgorithm, NONCE_LEN,
};
use crate::crypto::hash;
use crate::enums::{AlertDescription, SignatureScheme};
use crate::error::{Error, InvalidMessage};
use crate::msgs::codec::Reader;
use crate::msgs::handshake::{KeyExchangeAlgorithm, KxDecode};
use crate::suites::{CipherSuiteCommon, PartiallyExtractedSecrets, SupportedCipherSuite};

/// A TLS 1.2 cipher suite supported by rustls.
pub struct Tls12CipherSuite {
    /// Common cipher suite fields.
    pub common: CipherSuiteCommon,

    /// How to compute the TLS1.2 PRF for the suite's hash function.
    ///
    /// If you have a TLS1.2 PRF implementation, you should directly implement the [`crypto::tls12::Prf`] trait.
    ///
    /// If not, you can implement the [`crypto::hmac::Hmac`] trait (and associated), and then use
    /// [`crypto::tls12::PrfUsingHmac`].
    pub prf_provider: &'static dyn crypto::tls12::Prf,

    /// How to exchange/agree keys.
    ///
    /// In TLS1.2, the key exchange method (eg, Elliptic Curve Diffie-Hellman with Ephemeral keys -- ECDHE)
    /// is baked into the cipher suite, but the details to achieve it are negotiated separately.
    ///
    /// This controls how protocol messages (like the `ClientKeyExchange` message) are interpreted
    /// once this cipher suite has been negotiated.
    pub kx: KeyExchangeAlgorithm,

    /// How to sign messages for authentication.
    ///
    /// This is a set of [`SignatureScheme`]s that are usable once this cipher suite has been
    /// negotiated.
    ///
    /// The precise scheme used is then chosen from this set by the selected authentication key.
    pub sign: &'static [SignatureScheme],

    /// How to produce a [`MessageDecrypter`] or [`MessageEncrypter`]
    /// from raw key material.
    pub aead_alg: &'static dyn Tls12AeadAlgorithm,
}

impl Tls12CipherSuite {
    pub(crate) fn cipher_room(&self) -> Option<usize> {
        self.key_block_len()?;
        self.aead_alg
            .encrypter_size()
            .checked_add(self.aead_alg.decrypter_size())
    }

    fn key_block_len(&self) -> Option<usize> {
        let shape = self.aead_alg.key_block_shape();
        if shape.enc_key_len > AeadKey::MAX_LEN
            || shape.fixed_iv_len.checked_add(shape.explicit_nonce_len)? > NONCE_LEN
        {
            return None;
        }
        shape
            .enc_key_len
            .checked_add(shape.fixed_iv_len)?
            .checked_mul(2)?
            .checked_add(shape.explicit_nonce_len)
    }

    /// Resolve the set of supported [`SignatureScheme`]s from the
    /// offered signature schemes.  If we return an empty
    /// set, the handshake terminates.
    pub fn resolve_sig_schemes(&self, offered: &[SignatureScheme]) -> Vec<SignatureScheme> {
        self.sign
            .iter()
            .filter(|pref| offered.contains(pref))
            .cloned()
            .collect()
    }

    /// Return `true` if this is backed by a FIPS-approved implementation.
    ///
    /// This means all the constituent parts that do cryptography return `true` for `fips()`.
    pub fn fips(&self) -> bool {
        self.common.fips() && self.prf_provider.fips() && self.aead_alg.fips()
    }
}

impl From<&'static Tls12CipherSuite> for SupportedCipherSuite {
    fn from(s: &'static Tls12CipherSuite) -> Self {
        Self::Tls12(s)
    }
}

impl PartialEq for Tls12CipherSuite {
    fn eq(&self, other: &Self) -> bool {
        self.common.suite == other.common.suite
    }
}

impl fmt::Debug for Tls12CipherSuite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tls12CipherSuite")
            .field("suite", &self.common.suite)
            .finish()
    }
}

pub(crate) fn client_kx_len(group: crate::NamedGroup, public: usize) -> Result<usize, Error> {
    let prefix = match group.key_exchange_algorithm() {
        KeyExchangeAlgorithm::ECDHE if (1..=usize::from(u8::MAX)).contains(&public) => 1,
        KeyExchangeAlgorithm::DHE if (1..=usize::from(u16::MAX)).contains(&public) => 2,
        _ => return Err(Error::InvalidCryptoBudget),
    };
    public.checked_add(prefix).ok_or(Error::InvalidCryptoBudget)
}

pub(crate) fn server_kx_sizes(
    group: crate::NamedGroup,
    public: usize,
    ffdhe: Option<crate::ffdhe_groups::FfdheGroup<'_>>,
) -> Result<(usize, usize), Error> {
    client_kx_len(group, public)?;
    match group.key_exchange_algorithm() {
        KeyExchangeAlgorithm::ECDHE => Ok((public, public + 4)),
        KeyExchangeAlgorithm::DHE => {
            let params = ffdhe.ok_or(Error::InvalidCryptoBudget)?;
            if !(1..=usize::from(u16::MAX)).contains(&params.p.len())
                || !(1..=usize::from(u16::MAX)).contains(&params.g.len())
            {
                return Err(Error::InvalidCryptoBudget);
            }
            let storage = params
                .p
                .len()
                .checked_add(params.g.len())
                .and_then(|bytes| bytes.checked_add(public))
                .ok_or(Error::InvalidCryptoBudget)?;
            Ok((
                storage,
                storage.checked_add(6).ok_or(Error::InvalidCryptoBudget)?,
            ))
        }
    }
}

pub(crate) fn client_kx_payload(
    group: crate::NamedGroup,
    public: &[u8],
    room: &mut CryptoRoom,
) -> Result<CryptoBytes, Error> {
    let length = client_kx_len(group, public.len())?;
    let mut encoded = room.bytes(length)?.zeroed();
    let prefix = length - public.len();
    match group.key_exchange_algorithm() {
        KeyExchangeAlgorithm::ECDHE => encoded[0] = public.len() as u8,
        KeyExchangeAlgorithm::DHE => {
            encoded[..2].copy_from_slice(&(public.len() as u16).to_be_bytes())
        }
    }
    encoded[prefix..].copy_from_slice(public);
    Ok(encoded)
}

pub(crate) struct ServerKxInput {
    params: crate::msgs::handshake::ServerKeyExchangeParams,
    message: CryptoBytes,
    payment: BytePayment,
}

impl ServerKxInput {
    pub(crate) fn new(
        kx: &dyn crypto::ActiveKeyExchange,
        declared: (usize, usize),
        randoms: &ConnectionRandoms,
        room: &mut CryptoRoom,
    ) -> Result<Self, Error> {
        let actual = server_kx_sizes(kx.group(), kx.pub_key().len(), kx.ffdhe_group())?;
        if actual.0 > declared.0 || actual.1 > declared.1 {
            return Err(Error::InvalidCryptoBudget);
        }
        let payment = room.bytes(actual.0)?;
        let message_len = actual.1.checked_add(64).ok_or(Error::InvalidCryptoBudget)?;
        let message_payment = room.bytes(message_len)?;
        let params = crate::msgs::handshake::ServerKeyExchangeParams::new(kx);
        let mut message = Vec::with_capacity(message_len);
        message.extend_from_slice(&randoms.client);
        message.extend_from_slice(&randoms.server);
        params.encode(&mut message);
        assert_eq!(message.len(), message_len);
        Ok(Self {
            params,
            message: message_payment.adopt(message)?,
            payment,
        })
    }

    pub(crate) fn message(&self) -> &[u8] {
        &self.message
    }

    pub(crate) fn emit(
        self,
        signature: crate::verify::DigitallySignedStruct,
        flight: &mut crate::common_state::HandshakeFlightTls12<'_>,
    ) {
        use crate::msgs::handshake::{
            HandshakeMessagePayload, HandshakePayload, ServerKeyExchange, ServerKeyExchangePayload,
        };
        let Self {
            params,
            message,
            payment,
        } = self;
        drop(message);
        let payload = ServerKeyExchangePayload::from(ServerKeyExchange {
            params,
            dss: signature,
        });
        flight.add(HandshakeMessagePayload(
            HandshakePayload::ServerKeyExchange(payload),
        ));
        drop(payment);
    }
}

/// TLS1.2 per-connection keying material
#[derive(fictionet_buf::Fork)]
pub(crate) struct ConnectionSecrets {
    pub(crate) randoms: ConnectionRandoms,
    suite: &'static Tls12CipherSuite,
    pub(crate) master_secret: [u8; 48],
}

impl ConnectionSecrets {
    pub(crate) fn from_key_exchange(
        kx: crypto::ActiveExchange,
        peer_pub_key: &[u8],
        ems_seed: Option<hash::Output>,
        randoms: ConnectionRandoms,
        suite: &'static Tls12CipherSuite,
    ) -> Result<Self, Error> {
        let mut ret = Self {
            randoms,
            suite,
            master_secret: [0u8; 48],
        };

        let (label, seed) = match ems_seed {
            Some(seed) => ("extended master secret", Seed::Ems(seed)),
            None => (
                "master secret",
                Seed::Randoms(join_randoms(&ret.randoms.client, &ret.randoms.server)),
            ),
        };

        // The API contract for for_key_exchange is that the caller guarantees `label` and `seed`
        // slice parameters are non-empty.
        // `label` is guaranteed non-empty because it's assigned from a `&str` above.
        // `seed.as_ref()` is guaranteed non-empty by documentation on the AsRef impl.
        ret.suite.prf_provider.for_key_exchange(
            &mut ret.master_secret,
            kx,
            peer_pub_key,
            label.as_bytes(),
            seed.as_ref(),
        )?;

        Ok(ret)
    }

    pub(crate) fn new_resume(
        randoms: ConnectionRandoms,
        suite: &'static Tls12CipherSuite,
        master_secret: &[u8],
    ) -> Self {
        let mut ret = Self {
            randoms,
            suite,
            master_secret: [0u8; 48],
        };
        ret.master_secret.copy_from_slice(master_secret);
        ret
    }

    /// Make a `MessageCipherPair` based on the given supported ciphersuite `self.suite`,
    /// and the session's `secrets`.
    pub(crate) fn make_cipher_pair(
        &self,
        side: Side,
        room: &mut CryptoRoom,
    ) -> Result<MessageCipherPair, Error> {
        // Make a key block, and chop it up.
        // Note: we don't implement any ciphersuites with nonzero mac_key_len.
        let key_block = self.make_key_block()?;
        let key_block = &key_block[..self
            .suite
            .key_block_len()
            .ok_or(Error::InvalidCryptoBudget)?];
        let shape = self.suite.aead_alg.key_block_shape();

        let (client_write_key, key_block) = key_block.split_at(shape.enc_key_len);
        let (server_write_key, key_block) = key_block.split_at(shape.enc_key_len);
        let (client_write_iv, key_block) = key_block.split_at(shape.fixed_iv_len);
        let (server_write_iv, extra) = key_block.split_at(shape.fixed_iv_len);

        let (write_key, write_iv, read_key, read_iv) = match side {
            Side::Client => (
                client_write_key,
                client_write_iv,
                server_write_key,
                server_write_iv,
            ),
            Side::Server => (
                server_write_key,
                server_write_iv,
                client_write_key,
                client_write_iv,
            ),
        };

        Ok((
            self.suite
                .aead_alg
                .decrypter(AeadKey::new(read_key), read_iv, room)?,
            self.suite
                .aead_alg
                .encrypter(AeadKey::new(write_key), write_iv, extra, room)?,
        ))
    }

    fn make_key_block(&self) -> Result<[u8; 2 * (AeadKey::MAX_LEN + NONCE_LEN)], Error> {
        let len = self
            .suite
            .key_block_len()
            .ok_or(Error::InvalidCryptoBudget)?;
        let mut out = [0; 2 * (AeadKey::MAX_LEN + NONCE_LEN)];

        // NOTE: opposite order to above for no good reason.
        // Don't design security protocols on drugs, kids.
        let randoms = join_randoms(&self.randoms.server, &self.randoms.client);
        self.suite.prf_provider.for_secret(
            &mut out[..len],
            &self.master_secret,
            &[b"key expansion", &randoms],
        );

        Ok(out)
    }

    pub(crate) fn suite(&self) -> &'static Tls12CipherSuite {
        self.suite
    }

    pub(crate) fn master_secret(&self) -> &[u8] {
        &self.master_secret[..]
    }

    fn make_verify_data(&self, handshake_hash: &hash::Output, label: &[u8]) -> [u8; 12] {
        let mut out = [0u8; 12];

        self.suite.prf_provider.for_secret(
            &mut out,
            &self.master_secret,
            &[label, handshake_hash.as_ref()],
        );

        out
    }

    pub(crate) fn client_verify_data(&self, handshake_hash: &hash::Output) -> [u8; 12] {
        self.make_verify_data(handshake_hash, b"client finished")
    }

    pub(crate) fn server_verify_data(&self, handshake_hash: &hash::Output) -> [u8; 12] {
        self.make_verify_data(handshake_hash, b"server finished")
    }

    pub(crate) fn export_keying_material(
        &self,
        output: &mut [u8],
        label: &[u8],
        context: Option<&[u8]>,
    ) {
        let (length, context) = match context {
            Some(context) => {
                assert!(context.len() <= 0xffff);
                (Some((context.len() as u16).to_be_bytes()), context)
            }
            None => (None, &[][..]),
        };
        self.suite.prf_provider.for_secret(
            output,
            &self.master_secret,
            &[
                label,
                &self.randoms.client,
                &self.randoms.server,
                length.as_ref().map_or(&[][..], |length| length.as_slice()),
                context,
            ],
        );
    }

    pub(crate) fn extract_secrets(&self, side: Side) -> Result<PartiallyExtractedSecrets, Error> {
        // Make a key block, and chop it up
        let key_block = self.make_key_block()?;
        let key_block = &key_block[..self
            .suite
            .key_block_len()
            .ok_or(Error::InvalidCryptoBudget)?];
        let shape = self.suite.aead_alg.key_block_shape();

        let (client_key, key_block) = key_block.split_at(shape.enc_key_len);
        let (server_key, key_block) = key_block.split_at(shape.enc_key_len);
        let (client_iv, key_block) = key_block.split_at(shape.fixed_iv_len);
        let (server_iv, explicit_nonce) = key_block.split_at(shape.fixed_iv_len);

        let client_secrets = self.suite.aead_alg.extract_keys(
            AeadKey::new(client_key),
            client_iv,
            explicit_nonce,
        )?;
        let server_secrets = self.suite.aead_alg.extract_keys(
            AeadKey::new(server_key),
            server_iv,
            explicit_nonce,
        )?;

        let (tx, rx) = match side {
            Side::Client => (client_secrets, server_secrets),
            Side::Server => (server_secrets, client_secrets),
        };
        Ok(PartiallyExtractedSecrets { tx, rx })
    }
}

impl Drop for ConnectionSecrets {
    fn drop(&mut self) {
        self.master_secret.zeroize();
    }
}

enum Seed {
    Ems(hash::Output),
    Randoms([u8; 64]),
}

impl AsRef<[u8]> for Seed {
    /// This is guaranteed to return a non-empty slice.
    fn as_ref(&self) -> &[u8] {
        match self {
            // seed is a hash::Output, which is a fixed, non-zero length array.
            Self::Ems(seed) => seed.as_ref(),
            // randoms is a fixed, non-zero length array.
            Self::Randoms(randoms) => randoms.as_ref(),
        }
    }
}

fn join_randoms(first: &[u8; 32], second: &[u8; 32]) -> [u8; 64] {
    let mut randoms = [0u8; 64];
    randoms[..32].copy_from_slice(first);
    randoms[32..].copy_from_slice(second);
    randoms
}

type MessageCipherPair = (CryptoBox<RecordDecrypter>, CryptoBox<RecordEncrypter>);

pub(crate) fn decode_kx_params<'a, T: KxDecode<'a>>(
    kx_algorithm: KeyExchangeAlgorithm,
    common: &mut CommonState,
    kx_params: &'a [u8],
) -> Result<T, Error> {
    let mut rd = Reader::init(kx_params);
    let kx_params = T::decode(&mut rd, kx_algorithm)?;
    match rd.any_left() {
        false => Ok(kx_params),
        true => Err(common.send_fatal_alert(
            AlertDescription::DecodeError,
            InvalidMessage::InvalidDhParams,
        )),
    }
}

pub(crate) const DOWNGRADE_SENTINEL: [u8; 8] = [0x44, 0x4f, 0x57, 0x4e, 0x47, 0x52, 0x44, 0x01];

#[cfg(test)]
#[macro_rules_attribute::apply(test_for_each_provider)]
mod tests {
    use super::provider::kx_group::X25519;
    use super::*;
    use crate::common_state::{CommonState, Side};
    use crate::crypto::SupportedKxGroup;
    use crate::msgs::codec::Codec;
    use crate::msgs::handshake::{ServerEcdhParams, ServerKeyExchangeParams};

    #[test]
    fn server_ecdhe_remaining_bytes() {
        let mut room = CryptoRoom::new(None);
        assert!(room.reserve(X25519.start_room()));
        let key = X25519
            .start(&mut room, &*provider::default_provider().secure_random)
            .unwrap();
        let server_params = ServerEcdhParams::new(&*key);
        let mut server_buf = Vec::new();
        server_params.encode(&mut server_buf);
        server_buf.push(34);

        let mut common = CommonState::new(Side::Client);
        assert!(decode_kx_params::<ServerKeyExchangeParams>(
            KeyExchangeAlgorithm::ECDHE,
            &mut common,
            &server_buf
        )
        .is_err());
    }

    #[test]
    fn client_ecdhe_invalid() {
        let mut common = CommonState::new(Side::Server);
        assert!(decode_kx_params::<ServerKeyExchangeParams>(
            KeyExchangeAlgorithm::ECDHE,
            &mut common,
            &[34],
        )
        .is_err());
    }
}

#[cfg(all(test, feature = "std", feature = "ring"))]
mod costs {
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::msgs::handshake::Random;

    #[test]
    fn key_blocks_finished_and_exporters_use_no_heap_storage() {
        let context = [9; 65535];
        let mut largest_block = 0;
        for supported in crypto::ring::ALL_CIPHER_SUITES {
            let SupportedCipherSuite::Tls12(suite) = supported else {
                continue;
            };
            let secrets = ConnectionSecrets::new_resume(
                ConnectionRandoms::new(Random([1; 32]), Random([2; 32])),
                suite,
                &[3; 48],
            );
            let len = suite.key_block_len().unwrap();
            largest_block = largest_block.max(len);
            let mut costs = Costs::new("TLS12 stack key schedule");
            for output_len in [0, 12, 65536] {
                let mut output = [0; 65536];
                costs.step(
                    context.len(),
                    0,
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        let key_block = secrets.make_key_block().unwrap();
                        assert_eq!(key_block.len(), 2 * (AeadKey::MAX_LEN + NONCE_LEN));
                        assert!(len <= key_block.len());
                        secrets.export_keying_material(
                            &mut output[..output_len],
                            b"export test",
                            Some(&context),
                        );
                        let hash = suite.common.hash_provider.hash(b"handshake transcript");
                        assert_ne!(
                            secrets.client_verify_data(&hash),
                            secrets.server_verify_data(&hash)
                        );
                        let mut absent = [0; 32];
                        let mut empty = [0; 32];
                        secrets.export_keying_material(&mut absent, b"export test", None);
                        secrets.export_keying_material(&mut empty, b"export test", Some(&[]));
                        assert_ne!(absent, empty);
                        assert!(secrets.extract_secrets(Side::Client).is_ok());
                        Charged::new((), 0)
                    },
                );
            }
            assert_eq!(costs.live(), 0);
            costs.print();
        }
        assert_eq!(largest_block, 2 * (AeadKey::MAX_LEN + NONCE_LEN));
    }
}

#[cfg(kani)]
#[path = "../../../verification/tls/kani/key_exchange_messages.rs"]
mod message_proofs;

#[cfg(all(test, feature = "std", feature = "ring"))]
mod message_costs {
    use super::*;
    use crate::budget::costs::alloc;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::testing::Limit;
    use crate::budget::{BudgetHandle, BufferBudget};
    use crate::msgs::handshake::Random;
    use crate::sync::Arc;
    use core::sync::atomic::{AtomicUsize, Ordering};

    struct Checked {
        limit: Arc<Limit>,
        previous_live: AtomicUsize,
    }
    impl BufferBudget for Checked {
        fn take(&self, bytes: usize) -> bool {
            self.limit.take(bytes)
        }
        fn give_back(&self, bytes: usize) {
            self.limit.give_back(bytes);
            let live = self.previous_live.load(Ordering::Relaxed) as i128 + alloc::live_now();
            assert!(
                live <= self.limit.used() as i128,
                "key exchange message refunded live storage"
            );
        }
    }

    #[test]
    fn real_key_shares_reach_both_message_storage_bounds() {
        let provider = crypto::ring::default_provider();
        let randoms = ConnectionRandoms::new(Random([11; 32]), Random([17; 32]));
        let no_requests = Linear {
            num: 0,
            den: 1,
            fixed: 0,
        };
        for group in provider.kx_groups {
            let mut fixture_room = CryptoRoom::new(None);
            assert!(fixture_room.reserve(group.start_room()));
            let exchange = group
                .start(&mut fixture_room, &*provider.secure_random)
                .unwrap();
            let declared =
                server_kx_sizes(group.name(), group.public_key_len(), group.ffdhe_group()).unwrap();
            let bytes = declared.0 + 64 + declared.1;
            for fits in [false, true] {
                let limit = Limit::new(bytes);
                let checked = Arc::new(Checked {
                    limit: limit.clone(),
                    previous_live: AtomicUsize::new(0),
                });
                let mut costs = Costs::new("TLS12 signed key exchange input");
                let input = costs.step(exchange.pub_key().len(), 0, no_requests, || {
                    let mut room =
                        CryptoRoom::new(Some(BudgetHandle::from_shared(checked.clone())));
                    assert!(room.reserve(bytes - usize::from(!fits)));
                    let input = ServerKxInput::new(&*exchange, declared, &randoms, &mut room);
                    assert_eq!(input.is_ok(), fits);
                    drop(room);
                    if let Ok(input) = &input {
                        assert_eq!(&input.message()[..32], &randoms.client);
                        assert_eq!(&input.message()[32..64], &randoms.server);
                        assert_eq!(
                            &input.message()[input.message().len() - exchange.pub_key().len()..],
                            exchange.pub_key()
                        );
                    }
                    assert_eq!(limit.used(), if fits { bytes } else { 0 });
                    Charged::new(input.ok(), if fits { bytes } else { 0 })
                });
                assert_eq!(costs.live(), if fits { bytes } else { 0 });
                checked.previous_live.store(costs.live(), Ordering::Relaxed);
                costs.step(0, limit.used(), no_requests, || {
                    drop(input);
                    assert_eq!(limit.used(), 0);
                    Charged::new((), 0)
                });
                costs.print();
            }
            let bytes = client_kx_len(group.name(), exchange.pub_key().len()).unwrap();
            for fits in [false, true] {
                let limit = Limit::new(bytes);
                let checked = Arc::new(Checked {
                    limit: limit.clone(),
                    previous_live: AtomicUsize::new(0),
                });
                let mut costs = Costs::new("TLS12 encoded client key share");
                let payload = costs.step(exchange.pub_key().len(), 0, no_requests, || {
                    let mut room =
                        CryptoRoom::new(Some(BudgetHandle::from_shared(checked.clone())));
                    assert!(room.reserve(bytes - usize::from(!fits)));
                    let payload = client_kx_payload(group.name(), exchange.pub_key(), &mut room);
                    assert_eq!(payload.is_ok(), fits);
                    drop(room);
                    if let Ok(payload) = &payload {
                        assert_eq!(&payload[1..], exchange.pub_key());
                    }
                    assert_eq!(limit.used(), if fits { bytes } else { 0 });
                    Charged::new(payload.ok(), if fits { bytes } else { 0 })
                });
                assert_eq!(costs.live(), if fits { bytes } else { 0 });
                checked.previous_live.store(costs.live(), Ordering::Relaxed);
                costs.step(0, limit.used(), no_requests, || {
                    drop(payload);
                    assert_eq!(limit.used(), 0);
                    Charged::new((), 0)
                });
                costs.print();
            }
        }
    }
}
