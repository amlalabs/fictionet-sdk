//! Exact observation of fatal TLS alert bytes emitted by `rustls`, both
//! plaintext (before encryption starts) and encrypted (TLS 1.3 and TLS 1.2).

use std::collections::VecDeque;
use std::fmt;
use std::sync::{Arc, Mutex};

use fictionet_crypto::{Aead, Aes128Gcm, Aes256Gcm, ChaCha20Poly1305};
use rustls::crypto::tls13::{Hkdf, OkmBlock};
use rustls::{CipherSuite, KeyLog, SupportedCipherSuite, Tls12CipherSuite, Tls13CipherSuite};

const TAG_LEN: usize = 16;

#[derive(Default)]
struct LoggedKeys {
    tls13_secrets: VecDeque<Vec<u8>>,
    tls12_master: Option<([u8; 32], Vec<u8>)>,
}

struct AlertKeyLog {
    inner: Arc<dyn KeyLog>,
    keys: Arc<Mutex<LoggedKeys>>,
    handshake_label: &'static str,
    traffic_label: &'static str,
}

impl AlertKeyLog {
    fn logs_tls13(&self, label: &str) -> bool {
        label == self.handshake_label || label == self.traffic_label
    }
}

impl fmt::Debug for AlertKeyLog {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AlertKeyLog").finish_non_exhaustive()
    }
}

impl KeyLog for AlertKeyLog {
    fn log(&self, label: &str, client_random: &[u8], secret: &[u8]) {
        if self.inner.will_log(label) {
            self.inner.log(label, client_random, secret);
        }
        let Ok(mut state) = self.keys.lock() else {
            return;
        };
        if self.logs_tls13(label) {
            state.tls13_secrets.push_back(secret.to_vec());
        } else if label == "CLIENT_RANDOM"
            && let Ok(cr) = <[u8; 32]>::try_from(client_random)
        {
            state.tls12_master = Some((cr, secret.to_vec()));
        }
    }

    fn will_log(&self, label: &str) -> bool {
        self.logs_tls13(label) || label == "CLIENT_RANDOM" || self.inner.will_log(label)
    }
}

enum AeadCipher {
    Aes128Gcm(Box<Aes128Gcm>),
    Aes256Gcm(Box<Aes256Gcm>),
    ChaCha20Poly1305(ChaCha20Poly1305),
}

impl AeadCipher {
    fn for_suite(suite: CipherSuite, key: &[u8]) -> Option<Self> {
        match suite {
            CipherSuite::TLS13_AES_128_GCM_SHA256
            | CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256
            | CipherSuite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 => Aes128Gcm::new_from_slice(key)
                .ok()
                .map(|c| Self::Aes128Gcm(Box::new(c))),
            CipherSuite::TLS13_AES_256_GCM_SHA384
            | CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384
            | CipherSuite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384 => Aes256Gcm::new_from_slice(key)
                .ok()
                .map(|c| Self::Aes256Gcm(Box::new(c))),
            CipherSuite::TLS13_CHACHA20_POLY1305_SHA256
            | CipherSuite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256
            | CipherSuite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256 => {
                ChaCha20Poly1305::new_from_slice(key)
                    .ok()
                    .map(Self::ChaCha20Poly1305)
            }
            _ => None,
        }
    }

    fn decrypt_in_place_detached(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; TAG_LEN],
    ) -> bool {
        match self {
            Self::Aes128Gcm(c) => c.decrypt_in_place_detached(nonce, aad, buf, tag).is_ok(),
            Self::Aes256Gcm(c) => c.decrypt_in_place_detached(nonce, aad, buf, tag).is_ok(),
            Self::ChaCha20Poly1305(c) => c.decrypt_in_place_detached(nonce, aad, buf, tag).is_ok(),
        }
    }
}

struct Tls13Key {
    aead: AeadCipher,
    iv: [u8; 12],
    secret: Vec<u8>,
    seq: u64,
}

impl Tls13Key {
    fn from_secret(suite: &Tls13CipherSuite, secret: Vec<u8>) -> Option<Self> {
        let key_len = suite.aead_alg.key_len();
        let mut key = vec![0u8; key_len];
        let mut iv = [0u8; 12];
        if !hkdf_expand_label(suite.hkdf_provider, &secret, b"key", &mut key) {
            return None;
        }
        if !hkdf_expand_label(suite.hkdf_provider, &secret, b"iv", &mut iv) {
            return None;
        }
        let aead = AeadCipher::for_suite(suite.common.suite, &key)?;
        Some(Self {
            aead,
            iv,
            secret,
            seq: 0,
        })
    }

    fn try_decrypt(&self, header: [u8; 5], payload: &[u8], seq: u64) -> Option<Vec<u8>> {
        if payload.len() < TAG_LEN {
            return None;
        }
        let split = payload.len() - TAG_LEN;
        let tag: [u8; TAG_LEN] = payload.get(split..)?.try_into().ok()?;
        let mut buf = payload.get(..split)?.to_vec();
        let nonce = xor_seq_nonce(&self.iv, seq);
        if self
            .aead
            .decrypt_in_place_detached(&nonce, &header, &mut buf, &tag)
        {
            Some(buf)
        } else {
            None
        }
    }
}

struct Tls12Key {
    aead: AeadCipher,
    iv: Vec<u8>,
    explicit_nonce_len: usize,
    seq: u64,
}

impl Tls12Key {
    fn derive(
        suite: &Tls12CipherSuite,
        server: bool,
        client_random: &[u8; 32],
        server_random: &[u8; 32],
        master: &[u8],
    ) -> Option<Self> {
        let shape = suite.aead_alg.key_block_shape();
        let total = (shape.enc_key_len + shape.fixed_iv_len) * 2 + shape.explicit_nonce_len;
        let mut block = vec![0u8; total];
        let mut seed = [0u8; 64];
        seed[..32].copy_from_slice(server_random);
        seed[32..].copy_from_slice(client_random);
        suite
            .prf_provider
            .for_secret(&mut block, master, b"key expansion", &seed);
        let side = usize::from(server);
        let key_start = side * shape.enc_key_len;
        let key_end = key_start + shape.enc_key_len;
        let iv_start = 2 * shape.enc_key_len + side * shape.fixed_iv_len;
        let iv_end = iv_start + shape.fixed_iv_len;
        let key = block.get(key_start..key_end)?;
        let iv = block.get(iv_start..iv_end)?.to_vec();
        let aead = AeadCipher::for_suite(suite.common.suite, key)?;
        Some(Self {
            aead,
            iv,
            explicit_nonce_len: shape.explicit_nonce_len,
            seq: 0,
        })
    }

    fn decrypt(&mut self, content_type: u8, ver: [u8; 2], payload: &[u8]) -> Option<Vec<u8>> {
        let seq = self.seq;
        self.seq = self.seq.saturating_add(1);
        let overhead = self.explicit_nonce_len.checked_add(TAG_LEN)?;
        if payload.len() < overhead {
            return None;
        }
        let plain_len = payload.len() - overhead;
        let nonce = if self.explicit_nonce_len == 8 {
            if self.iv.len() != 4 {
                return None;
            }
            let mut n = [0u8; 12];
            n[..4].copy_from_slice(&self.iv);
            n[4..].copy_from_slice(payload.get(..8)?);
            n
        } else {
            let iv: [u8; 12] = self.iv.as_slice().try_into().ok()?;
            xor_seq_nonce(&iv, seq)
        };
        let ct_start = self.explicit_nonce_len;
        let ct_end = ct_start + plain_len;
        let mut buf = payload.get(ct_start..ct_end)?.to_vec();
        let tag: [u8; TAG_LEN] = payload.get(ct_end..)?.try_into().ok()?;
        let mut aad = [0u8; 13];
        aad[..8].copy_from_slice(&seq.to_be_bytes());
        aad[8] = content_type;
        aad[9] = ver[0];
        aad[10] = ver[1];
        let len_u16 = u16::try_from(plain_len).ok()?;
        aad[11..13].copy_from_slice(&len_u16.to_be_bytes());
        if self
            .aead
            .decrypt_in_place_detached(&nonce, &aad, &mut buf, &tag)
        {
            Some(buf)
        } else {
            None
        }
    }
}

#[derive(Default)]
struct Records(Vec<u8>);

impl Records {
    fn take(&mut self) -> Option<([u8; 5], Vec<u8>)> {
        let header: [u8; 5] = self.0.get(..5)?.try_into().ok()?;
        let total = 5 + usize::from(u16::from_be_bytes([header[3], header[4]]));
        let payload = self.0.get(5..total)?.to_vec();
        self.0.drain(..total);
        Some((header, payload))
    }
}

const SERVER_HELLO_RANDOM_END: usize = 38;

pub struct OutboundAlertTracker {
    server: bool,
    records: Records,
    peer: Records,
    server_hello: Vec<u8>,
    keys: Arc<Mutex<LoggedKeys>>,
    pending_tls13: VecDeque<Vec<u8>>,
    tls13_active: Option<Tls13Key>,
    tls12_encrypted: bool,
    tls12_active: Option<Tls12Key>,
    last_fatal_alert: Option<u8>,
}

impl OutboundAlertTracker {
    pub fn install(key_log: &mut Arc<dyn KeyLog>, server: bool) -> Self {
        let keys = Arc::new(Mutex::new(LoggedKeys::default()));
        let (handshake_label, traffic_label) = if server {
            ("SERVER_HANDSHAKE_TRAFFIC_SECRET", "SERVER_TRAFFIC_SECRET_0")
        } else {
            ("CLIENT_HANDSHAKE_TRAFFIC_SECRET", "CLIENT_TRAFFIC_SECRET_0")
        };
        *key_log = Arc::new(AlertKeyLog {
            inner: Arc::clone(key_log),
            keys: Arc::clone(&keys),
            handshake_label,
            traffic_label,
        });
        Self {
            server,
            records: Records::default(),
            peer: Records::default(),
            server_hello: Vec::new(),
            keys,
            pending_tls13: VecDeque::new(),
            tls13_active: None,
            tls12_encrypted: false,
            tls12_active: None,
            last_fatal_alert: None,
        }
    }

    pub fn feed(&mut self, bytes: &[u8], suite: Option<SupportedCipherSuite>) {
        self.records.0.extend_from_slice(bytes);
        while let Some((header, payload)) = self.records.take() {
            self.inspect_record(header[0], [header[1], header[2]], header, &payload, suite);
        }
    }

    /// The client receives `ServerHello` before it can observe its own TLS 1.2
    /// alerts. Keep only the prefix through the random, across record cuts.
    pub fn feed_peer(&mut self, bytes: &[u8]) {
        if self.server_hello.len() == SERVER_HELLO_RANDOM_END {
            return;
        }
        self.peer.0.extend_from_slice(bytes);
        while let Some((header, payload)) = self.peer.take() {
            if header[0] == 0x16 {
                self.read_server_hello(&payload);
                if self.server_hello.len() == SERVER_HELLO_RANDOM_END {
                    self.peer = Records::default();
                    break;
                }
            }
        }
    }

    fn read_server_hello(&mut self, payload: &[u8]) {
        if self.server_hello.is_empty() && payload.first() != Some(&0x02) {
            return;
        }
        let count = payload
            .len()
            .min(SERVER_HELLO_RANDOM_END - self.server_hello.len());
        self.server_hello.extend_from_slice(&payload[..count]);
    }

    pub const fn take_fatal_alert(&mut self) -> Option<u8> {
        self.last_fatal_alert.take()
    }

    fn inspect_record(
        &mut self,
        content_type: u8,
        ver: [u8; 2],
        header: [u8; 5],
        payload: &[u8],
        suite: Option<SupportedCipherSuite>,
    ) {
        if !self.tls12_encrypted {
            if content_type == 0x15 {
                self.record_alert_payload(payload);
                return;
            }
            if content_type == 0x16 && self.server {
                self.read_server_hello(payload);
                return;
            }
            if content_type == 0x14 {
                if matches!(suite, Some(SupportedCipherSuite::Tls12(_))) {
                    self.tls12_encrypted = true;
                }
                return;
            }
        }
        match suite {
            Some(SupportedCipherSuite::Tls13(s13)) if content_type == 0x17 => {
                if let Some(inner) = self.decrypt_tls13(s13, header, payload) {
                    self.inspect_tls13_inner(&inner);
                }
            }
            Some(SupportedCipherSuite::Tls12(s12)) if self.tls12_encrypted => {
                if let Some(plain) = self.decrypt_tls12(s12, content_type, ver, payload)
                    && content_type == 0x15
                {
                    self.record_alert_payload(&plain);
                }
            }
            _ => {}
        }
    }

    fn drain_logged_tls13_secrets(&mut self) {
        if let Ok(mut guard) = self.keys.lock() {
            while let Some(secret) = guard.tls13_secrets.pop_front() {
                self.pending_tls13.push_back(secret);
            }
        }
    }

    fn decrypt_tls13(
        &mut self,
        suite: &Tls13CipherSuite,
        header: [u8; 5],
        payload: &[u8],
    ) -> Option<Vec<u8>> {
        self.drain_logged_tls13_secrets();
        if let Some(active) = self.tls13_active.as_mut()
            && let Some(plain) = active.try_decrypt(header, payload, active.seq)
        {
            active.seq = active.seq.saturating_add(1);
            return Some(plain);
        }
        while let Some(secret) = self.pending_tls13.pop_front() {
            let Some(mut candidate) = Tls13Key::from_secret(suite, secret) else {
                continue;
            };
            if let Some(plain) = candidate.try_decrypt(header, payload, 0) {
                candidate.seq = 1;
                self.tls13_active = Some(candidate);
                return Some(plain);
            }
        }
        if let Some(active) = self.tls13_active.as_ref() {
            let mut updated = vec![0u8; active.secret.len()];
            if hkdf_expand_label(
                suite.hkdf_provider,
                &active.secret,
                b"traffic upd",
                &mut updated,
            ) && let Some(mut candidate) = Tls13Key::from_secret(suite, updated)
                && let Some(plain) = candidate.try_decrypt(header, payload, 0)
            {
                candidate.seq = 1;
                self.tls13_active = Some(candidate);
                return Some(plain);
            }
        }
        None
    }

    fn decrypt_tls12(
        &mut self,
        suite: &Tls12CipherSuite,
        content_type: u8,
        ver: [u8; 2],
        payload: &[u8],
    ) -> Option<Vec<u8>> {
        if self.tls12_active.is_none() {
            let server_random = self
                .server_hello
                .get(6..SERVER_HELLO_RANDOM_END)?
                .try_into()
                .ok()?;
            let (client_random, master) = {
                let guard = self.keys.lock().ok()?;
                guard.tls12_master.clone()?
            };
            self.tls12_active =
                Tls12Key::derive(suite, self.server, &client_random, server_random, &master);
        }
        self.tls12_active
            .as_mut()?
            .decrypt(content_type, ver, payload)
    }

    fn inspect_tls13_inner(&mut self, inner: &[u8]) {
        let Some(pos) = inner.iter().rposition(|&b| b != 0) else {
            return;
        };
        if inner[pos] == 0x15 {
            self.record_alert_payload(&inner[..pos]);
        }
    }

    const fn record_alert_payload(&mut self, payload: &[u8]) {
        if payload.len() == 2 && payload[0] == 0x02 {
            self.last_fatal_alert = Some(payload[1]);
        }
    }
}

fn hkdf_expand_label(hkdf: &dyn Hkdf, secret: &[u8], label: &[u8], output: &mut [u8]) -> bool {
    if secret.len() > OkmBlock::MAX_LEN {
        return false;
    }
    let Ok(out_len) = u16::try_from(output.len()) else {
        return false;
    };
    let Ok(label_len) = u8::try_from(6 + label.len()) else {
        return false;
    };
    let len_bytes = out_len.to_be_bytes();
    let label_len_byte = [label_len];
    let expander = hkdf.expander_for_okm(&OkmBlock::new(secret));
    let info: [&[u8]; 5] = [&len_bytes, &label_len_byte, b"tls13 ", label, &[0u8]];
    expander.expand_slice(&info, output).is_ok()
}

fn xor_seq_nonce(iv: &[u8; 12], seq: u64) -> [u8; 12] {
    let mut nonce = *iv;
    let seq_bytes = seq.to_be_bytes();
    for (dst, src) in nonce[4..].iter_mut().zip(seq_bytes) {
        *dst ^= src;
    }
    nonce
}
