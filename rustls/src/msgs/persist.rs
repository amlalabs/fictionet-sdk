use alloc::vec::Vec;
use core::{cmp, fmt};

use pki_types::{CertificateDer, DnsName, UnixTime};
use zeroize::Zeroizing;

use crate::budget::crypto::PaidShared;
use crate::budget::keep::{share_paid, PeerChain};
use crate::budget::Account;
use crate::client::ResolvesClientCert;
use crate::enums::{CipherSuite, ProtocolVersion};
use crate::error::InvalidMessage;
use crate::msgs::base::{MaybeEmpty, PayloadU8};
use crate::msgs::codec::{self, Codec, Reader};
#[cfg(feature = "tls12")]
use crate::msgs::handshake::SessionId;
use crate::msgs::handshake::CERTIFICATE_MAX_SIZE_LIMIT;
use crate::quic::Version as QuicVersion;
use crate::sync::{Arc, Weak};
#[cfg(feature = "tls12")]
use crate::tls12::Tls12CipherSuite;
use crate::tls13::Tls13CipherSuite;
use crate::verify::ServerCertVerifier;

pub(crate) struct Retrieved<T> {
    pub(crate) value: T,
    retrieved_at: UnixTime,
}

/// A fork of a retrieved session is a fork of the session, retrieved at the
/// same time.
impl<T: fictionet_buf::Fork> fictionet_buf::Fork for Retrieved<T> {
    fn fork(&self) -> Self {
        Self {
            value: self.value.fork(),
            retrieved_at: self.retrieved_at,
        }
    }
}

impl<T> Retrieved<T> {
    pub(crate) fn new(value: T, retrieved_at: UnixTime) -> Self {
        Self {
            value,
            retrieved_at,
        }
    }

    pub(crate) fn map<M>(&self, f: impl FnOnce(&T) -> Option<&M>) -> Option<Retrieved<&M>> {
        Some(Retrieved {
            value: f(&self.value)?,
            retrieved_at: self.retrieved_at,
        })
    }
}

impl Retrieved<&Tls13ClientSessionValue> {
    pub(crate) fn obfuscated_ticket_age(&self) -> u32 {
        let age_secs = self
            .retrieved_at
            .as_secs()
            .saturating_sub(self.value.common.epoch);
        // nb. tickets have an upper age limit of ~7 days, well short of the 49 days here
        let age_millis = u32::try_from(age_secs)
            .unwrap_or(u32::MAX)
            .saturating_mul(1000);
        age_millis.wrapping_add(self.value.age_add)
    }
}

impl<T: core::ops::Deref<Target = ClientSessionCommon>> Retrieved<T> {
    pub(crate) fn has_expired(&self) -> bool {
        let common = &*self.value;
        common.lifetime_secs != 0
            && common.epoch.saturating_add(u64::from(common.lifetime_secs))
                < self.retrieved_at.as_secs()
    }
}

impl<T> core::ops::Deref for Retrieved<T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        &self.value
    }
}
#[derive(fictionet_buf::Fork)]
pub struct Tls13ClientSessionValue {
    suite: &'static Tls13CipherSuite,
    age_add: u32,
    max_early_data_size: u32,
    pub(crate) common: ClientSessionCommon,
    quic_version: Option<QuicVersion>,
}

impl Tls13ClientSessionValue {
    /// A ticket and what resuming with it needs, built in storage charged
    /// to `account`, the session store's budget, before it is made: the
    /// ticket, the secret and, over QUIC, the server's transport
    /// parameters, of the QUIC version given. `None`, making nothing, if
    /// the budget refuses.
    pub(crate) fn new(
        account: &Account,
        suite: &'static Tls13CipherSuite,
        ticket: &[u8],
        secret: &[u8],
        server_cert_chain: Option<PeerChain>,
        server_cert_verifier: &Arc<dyn ServerCertVerifier>,
        client_creds: &Arc<dyn ResolvesClientCert>,
        time_now: UnixTime,
        lifetime_secs: u32,
        age_add: u32,
        max_early_data_size: u32,
        quic: Option<(QuicVersion, &[u8])>,
    ) -> Option<Self> {
        Some(Self {
            suite,
            age_add,
            max_early_data_size,
            common: ClientSessionCommon::new(
                account,
                SessionParts {
                    ticket,
                    secret,
                    quic_params: quic.map_or(&[], |(_, params)| params),
                },
                time_now,
                lifetime_secs,
                server_cert_chain,
                server_cert_verifier,
                client_creds,
            )?,
            quic_version: quic.map(|(version, _)| version),
        })
    }

    pub fn max_early_data_size(&self) -> u32 {
        self.max_early_data_size
    }

    pub fn suite(&self) -> &'static Tls13CipherSuite {
        self.suite
    }

    #[doc(hidden)]
    /// Test only: rewind epoch by `delta` seconds.
    pub fn rewind_epoch(&mut self, delta: u32) {
        self.common.epoch -= delta as u64;
    }

    #[doc(hidden)]
    /// Test only: replace `max_early_data_size` with `new`
    pub fn _private_set_max_early_data_size(&mut self, new: u32) {
        self.max_early_data_size = new;
    }

    /// The server's QUIC transport parameters, if the ticket came over QUIC.
    pub fn quic_params(&self) -> &[u8] {
        &self.common.bytes.quic_params
    }

    /// The QUIC version the ticket belongs to, if it came over QUIC
    pub fn quic_version(&self) -> Option<QuicVersion> {
        self.quic_version
    }

    #[doc(hidden)]
    /// Test only: rebind the ticket to another QUIC version.
    pub fn set_quic_version(&mut self, version: QuicVersion) {
        self.quic_version = Some(version);
    }

    #[doc(hidden)]
    /// Test only: replace the server's transport parameters, in storage
    /// paid from the ticket's budget. `false`, changing nothing, if it
    /// refuses.
    pub fn set_quic_params(&mut self, quic_params: &[u8]) -> bool {
        let bytes = &self.common.bytes;
        let replaced = ClientSessionCommon::share(
            &bytes.account(),
            SessionParts {
                ticket: &bytes.ticket,
                secret: &bytes.secret,
                quic_params,
            },
        );
        match replaced {
            Some(replaced) => {
                self.common.bytes = replaced;
                true
            }
            None => false,
        }
    }
}

impl core::ops::Deref for Tls13ClientSessionValue {
    type Target = ClientSessionCommon;

    fn deref(&self) -> &Self::Target {
        &self.common
    }
}

impl fmt::Debug for Tls13ClientSessionValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            suite,
            age_add,
            max_early_data_size,
            common,
            quic_version,
        } = self;

        f.debug_struct("Tls13ClientSessionValue")
            .field("suite", suite)
            .field("age_add", age_add)
            .field("max_early_data_size", max_early_data_size)
            .field("common", common)
            .field("quic_params", &Hex(self.quic_params()))
            .field("quic_version", quic_version)
            .finish()
    }
}

#[derive(Debug, Clone)]
pub struct Tls12ClientSessionValue {
    #[cfg(feature = "tls12")]
    suite: &'static Tls12CipherSuite,
    #[cfg(feature = "tls12")]
    pub(crate) session_id: SessionId,
    #[cfg(feature = "tls12")]
    extended_ms: bool,
    #[doc(hidden)]
    #[cfg(feature = "tls12")]
    pub(crate) common: ClientSessionCommon,
}

#[cfg(feature = "tls12")]
impl Tls12ClientSessionValue {
    /// A session and what resuming it needs, built in storage charged to
    /// `account`, the session store's budget, before it is made. `None`,
    /// making nothing, if the budget refuses.
    pub(crate) fn new(
        account: &Account,
        suite: &'static Tls12CipherSuite,
        session_id: SessionId,
        ticket: &[u8],
        master_secret: &[u8],
        server_cert_chain: Option<PeerChain>,
        server_cert_verifier: &Arc<dyn ServerCertVerifier>,
        client_creds: &Arc<dyn ResolvesClientCert>,
        time_now: UnixTime,
        lifetime_secs: u32,
        extended_ms: bool,
    ) -> Option<Self> {
        Some(Self {
            suite,
            session_id,
            extended_ms,
            common: ClientSessionCommon::new(
                account,
                SessionParts {
                    ticket,
                    secret: master_secret,
                    quic_params: &[],
                },
                time_now,
                lifetime_secs,
                server_cert_chain,
                server_cert_verifier,
                client_creds,
            )?,
        })
    }

    pub(crate) fn extended_ms(&self) -> bool {
        self.extended_ms
    }

    pub(crate) fn suite(&self) -> &'static Tls12CipherSuite {
        self.suite
    }

    #[doc(hidden)]
    /// Test only: rewind epoch by `delta` seconds.
    pub fn rewind_epoch(&mut self, delta: u32) {
        self.common.epoch -= delta as u64;
    }
}

#[cfg(feature = "tls12")]
impl core::ops::Deref for Tls12ClientSessionValue {
    type Target = ClientSessionCommon;

    fn deref(&self) -> &Self::Target {
        &self.common
    }
}

/// What a client keeps of a session besides the server's chain, borrowed
/// from the connection while the session is built.
struct SessionParts<'a> {
    ticket: &'a [u8],
    secret: &'a [u8],
    quic_params: &'a [u8],
}

/// [`SessionParts`], kept: each allocated at its length, in one shared
/// allocation, all paid from the session store's budget.
struct SessionBytes {
    ticket: Vec<u8>,
    secret: Zeroizing<Vec<u8>>,
    quic_params: Vec<u8>,
}

#[derive(Clone)]
pub struct ClientSessionCommon {
    bytes: PaidShared<SessionBytes>,
    epoch: u64,
    lifetime_secs: u32,
    server_cert_chain: Option<PeerChain>,
    server_cert_verifier: Weak<dyn ServerCertVerifier>,
    client_creds: Weak<dyn ResolvesClientCert>,
}

impl ClientSessionCommon {
    fn new(
        account: &Account,
        parts: SessionParts<'_>,
        time_now: UnixTime,
        lifetime_secs: u32,
        server_cert_chain: Option<PeerChain>,
        server_cert_verifier: &Arc<dyn ServerCertVerifier>,
        client_creds: &Arc<dyn ResolvesClientCert>,
    ) -> Option<Self> {
        Some(Self {
            bytes: Self::share(account, parts)?,
            epoch: time_now.as_secs(),
            lifetime_secs: cmp::min(lifetime_secs, MAX_TICKET_LIFETIME),
            server_cert_chain,
            server_cert_verifier: Arc::downgrade(server_cert_verifier),
            client_creds: Arc::downgrade(client_creds),
        })
    }

    /// `parts`, kept in storage charged to `account` before it is made.
    fn share(account: &Account, parts: SessionParts<'_>) -> Option<PaidShared<SessionBytes>> {
        let nested = parts
            .ticket
            .len()
            .checked_add(parts.secret.len())?
            .checked_add(parts.quic_params.len())?;
        share_paid(account, nested, || SessionBytes {
            ticket: parts.ticket.to_vec(),
            secret: Zeroizing::new(parts.secret.to_vec()),
            quic_params: parts.quic_params.to_vec(),
        })
    }

    pub(crate) fn compatible_config(
        &self,
        server_cert_verifier: &Arc<dyn ServerCertVerifier>,
        client_creds: &Arc<dyn ResolvesClientCert>,
    ) -> bool {
        let same_verifier = Weak::ptr_eq(
            &Arc::downgrade(server_cert_verifier),
            &self.server_cert_verifier,
        );
        let same_creds = Weak::ptr_eq(&Arc::downgrade(client_creds), &self.client_creds);

        match (same_verifier, same_creds) {
            (true, true) => true,
            (false, _) => {
                crate::log::trace!("resumption not allowed between different ServerCertVerifiers");
                false
            }
            (_, _) => {
                crate::log::trace!(
                    "resumption not allowed between different ResolvesClientCert values"
                );
                false
            }
        }
    }

    /// The server's chain, paid from the session store's budget.
    pub(crate) fn server_cert_chain(&self) -> Option<&PeerChain> {
        self.server_cert_chain.as_ref()
    }

    pub(crate) fn secret(&self) -> &[u8] {
        &self.bytes.secret
    }

    pub(crate) fn ticket(&self) -> &[u8] {
        &self.bytes.ticket
    }
}

impl fmt::Debug for ClientSessionCommon {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            bytes,
            epoch,
            lifetime_secs,
            server_cert_chain,
            server_cert_verifier,
            client_creds,
        } = self;
        f.debug_struct("ClientSessionCommon")
            .field("ticket", &Hex(&bytes.ticket))
            .field("epoch", epoch)
            .field("lifetime_secs", lifetime_secs)
            .field("server_cert_chain", server_cert_chain)
            .field("server_cert_verifier", server_cert_verifier)
            .field("client_creds", client_creds)
            .finish_non_exhaustive()
    }
}

static MAX_TICKET_LIFETIME: u32 = 7 * 24 * 60 * 60;

/// This is the maximum allowed skew between server and client clocks, over
/// the maximum ticket lifetime period.  This encompasses TCP retransmission
/// times in case packet loss occurs when the client sends the ClientHello
/// or receives the NewSessionTicket, _and_ actual clock skew over this period.
static MAX_FRESHNESS_SKEW_MS: u32 = 60 * 1000;

/// Bytes shown as hex.
struct Hex<'a>(&'a [u8]);

impl fmt::Debug for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

// --- Server types ---

/// The client's chain in a session the server keeps: borrowed from the
/// connection when the session is made; the encoded list, walked where it
/// lies, when a ticket is opened.
#[derive(Clone, Copy)]
pub(crate) enum SessionChain<'a> {
    Held(&'a [CertificateDer<'a>]),
    Encoded { list: &'a [u8], len: usize },
}

impl<'a> SessionChain<'a> {
    /// Each certificate's bytes.
    pub(crate) fn certs(&self) -> SessionCerts<'a> {
        match *self {
            Self::Held(certs) => SessionCerts::Held(certs.iter()),
            Self::Encoded { list, len } => SessionCerts::Encoded {
                rest: list,
                left: len,
            },
        }
    }

    /// The encoding's length: the list's 24-bit length, then each
    /// certificate after its own.
    fn encoded_len(&self) -> usize {
        3 + self.certs().map(|cert| 3 + cert.len()).sum::<usize>()
    }

    fn encode(&self, bytes: &mut Vec<u8>) {
        let list = self.encoded_len() - 3;
        codec::u24(list as u32).encode(bytes);
        for cert in self.certs() {
            codec::u24(cert.len() as u32).encode(bytes);
            bytes.extend_from_slice(cert);
        }
    }

    /// Reads the list without copying it, checking every entry.
    fn read(r: &mut Reader<'a>) -> Result<Self, InvalidMessage> {
        let total = codec::u24::read(r)?.0 as usize;
        if total > CERTIFICATE_MAX_SIZE_LIMIT {
            return Err(InvalidMessage::CertificatePayloadTooLarge);
        }
        let mut sub = r.sub(total)?;
        let list = sub.rest();
        let mut walk = Reader::init(list);
        let mut len = 0;
        while walk.any_left() {
            CertificateDer::read(&mut walk)?;
            len += 1;
        }
        Ok(Self::Encoded { list, len })
    }
}

impl fmt::Debug for SessionChain<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.certs().map(Hex)).finish()
    }
}

/// The certificates of a [`SessionChain`].
#[derive(Clone)]
pub(crate) enum SessionCerts<'a> {
    Held(core::slice::Iter<'a, CertificateDer<'a>>),
    Encoded { rest: &'a [u8], left: usize },
}

impl<'a> Iterator for SessionCerts<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<&'a [u8]> {
        match self {
            Self::Held(certs) => certs.next().map(|cert| cert.as_ref()),
            Self::Encoded { rest, left } => {
                // Every entry was checked when the list was read.
                let len = match rest.get(..3)? {
                    &[a, b, c] => u32::from_be_bytes([0, a, b, c]) as usize,
                    _ => return None,
                };
                let cert = rest.get(3..3 + len)?;
                *rest = &rest[3 + len..];
                *left -= 1;
                Some(cert)
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = match self {
            Self::Held(certs) => certs.len(),
            Self::Encoded { left, .. } => *left,
        };
        (left, Some(left))
    }
}

impl ExactSizeIterator for SessionCerts<'_> {}

/// A session as a server keeps it: in a ticket, or in its session store.
/// Made from what the connection holds, and read from a ticket's
/// plaintext, borrowing either: encoding and reading allocate nothing.
pub struct ServerSessionValue<'a> {
    pub(crate) sni: Option<DnsName<'a>>,
    pub(crate) version: ProtocolVersion,
    pub(crate) cipher_suite: CipherSuite,
    pub(crate) master_secret: &'a [u8],
    pub(crate) extended_ms: bool,
    pub(crate) client_cert_chain: Option<SessionChain<'a>>,
    pub(crate) alpn: Option<&'a [u8]>,
    pub(crate) application_data: &'a [u8],
    pub creation_time_sec: u64,
    pub(crate) age_obfuscation_offset: u32,
    /// The QUIC version of the connection that issued the ticket
    pub(crate) quic_version: Option<QuicVersion>,
    freshness: Option<bool>,
}

impl fmt::Debug for ServerSessionValue<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            sni,
            version,
            cipher_suite,
            master_secret: _,
            extended_ms,
            client_cert_chain,
            alpn,
            application_data,
            creation_time_sec,
            age_obfuscation_offset,
            quic_version,
            freshness,
        } = self;
        f.debug_struct("ServerSessionValue")
            .field("sni", sni)
            .field("version", version)
            .field("cipher_suite", cipher_suite)
            .field("extended_ms", extended_ms)
            .field("client_cert_chain", client_cert_chain)
            .field("alpn", &alpn.map(Hex))
            .field("application_data", &Hex(application_data))
            .field("creation_time_sec", creation_time_sec)
            .field("age_obfuscation_offset", age_obfuscation_offset)
            .field("quic_version", quic_version)
            .field("freshness", freshness)
            .finish_non_exhaustive()
    }
}

/// Bytes after an 8-bit length.
fn read_u8_prefixed<'a>(r: &mut Reader<'a>) -> Result<&'a [u8], InvalidMessage> {
    let len = usize::from(u8::read(r)?);
    Ok(r.sub(len)?.rest())
}

/// Bytes after a 16-bit length.
fn read_u16_prefixed<'a>(r: &mut Reader<'a>) -> Result<&'a [u8], InvalidMessage> {
    let len = usize::from(u16::read(r)?);
    Ok(r.sub(len)?.rest())
}

impl<'a> Codec<'a> for ServerSessionValue<'a> {
    fn encode(&self, bytes: &mut Vec<u8>) {
        if let Some(sni) = &self.sni {
            1u8.encode(bytes);
            let sni_bytes: &str = sni.as_ref();
            PayloadU8::<MaybeEmpty>::encode_slice(sni_bytes.as_bytes(), bytes);
        } else {
            0u8.encode(bytes);
        }
        self.version.encode(bytes);
        self.cipher_suite.encode(bytes);
        PayloadU8::<MaybeEmpty>::encode_slice(self.master_secret, bytes);
        (u8::from(self.extended_ms)).encode(bytes);
        if let Some(chain) = &self.client_cert_chain {
            1u8.encode(bytes);
            chain.encode(bytes);
        } else {
            0u8.encode(bytes);
        }
        if let Some(alpn) = self.alpn {
            1u8.encode(bytes);
            PayloadU8::<MaybeEmpty>::encode_slice(alpn, bytes);
        } else {
            0u8.encode(bytes);
        }
        (self.application_data.len() as u16).encode(bytes);
        bytes.extend_from_slice(self.application_data);
        self.creation_time_sec.encode(bytes);
        self.age_obfuscation_offset.encode(bytes);
        let quic_version: u8 = match self.quic_version {
            None => 0,
            Some(QuicVersion::V1Draft) => 1,
            Some(QuicVersion::V1) => 2,
            Some(QuicVersion::V2) => 3,
        };
        quic_version.encode(bytes);
    }

    fn read(r: &mut Reader<'a>) -> Result<Self, InvalidMessage> {
        let has_sni = u8::read(r)?;
        let sni = if has_sni == 1 {
            match DnsName::try_from(read_u8_prefixed(r)?) {
                Ok(dns_name) => Some(dns_name),
                Err(_) => return Err(InvalidMessage::InvalidServerName),
            }
        } else {
            None
        };

        let v = ProtocolVersion::read(r)?;
        let cs = CipherSuite::read(r)?;
        let ms = read_u8_prefixed(r)?;
        let ems = u8::read(r)?;
        let has_ccert = u8::read(r)? == 1;
        let ccert = if has_ccert {
            Some(SessionChain::read(r)?)
        } else {
            None
        };
        let has_alpn = u8::read(r)? == 1;
        let alpn = if has_alpn {
            Some(read_u8_prefixed(r)?)
        } else {
            None
        };
        let application_data = read_u16_prefixed(r)?;
        let creation_time_sec = u64::read(r)?;
        let age_obfuscation_offset = u32::read(r)?;
        let quic_version = match u8::read(r)? {
            0 => None,
            1 => Some(QuicVersion::V1Draft),
            2 => Some(QuicVersion::V1),
            3 => Some(QuicVersion::V2),
            _ => return Err(InvalidMessage::UnknownProtocolVersion),
        };

        Ok(Self {
            sni,
            version: v,
            cipher_suite: cs,
            master_secret: ms,
            extended_ms: ems == 1u8,
            client_cert_chain: ccert,
            alpn,
            application_data,
            creation_time_sec,
            age_obfuscation_offset,
            quic_version,
            freshness: None,
        })
    }
}

impl<'a> ServerSessionValue<'a> {
    pub(crate) fn new(
        sni: Option<DnsName<'a>>,
        v: ProtocolVersion,
        cs: CipherSuite,
        ms: &'a [u8],
        client_cert_chain: Option<&'a [CertificateDer<'a>]>,
        alpn: Option<&'a [u8]>,
        application_data: &'a [u8],
        creation_time: UnixTime,
        age_obfuscation_offset: u32,
    ) -> Self {
        Self {
            sni,
            version: v,
            cipher_suite: cs,
            master_secret: ms,
            extended_ms: false,
            client_cert_chain: client_cert_chain.map(SessionChain::Held),
            alpn,
            application_data,
            creation_time_sec: creation_time.as_secs(),
            age_obfuscation_offset,
            quic_version: None,
            freshness: None,
        }
    }

    /// The length of [`Codec::encode`]'s output, so the encoding is made
    /// at exactly its length.
    pub(crate) fn encoded_len(&self) -> usize {
        let sni = self
            .sni
            .as_ref()
            .map_or(0, |sni| 1 + AsRef::<str>::as_ref(sni).len());
        let chain = self
            .client_cert_chain
            .as_ref()
            .map_or(0, SessionChain::encoded_len);
        let alpn = self.alpn.map_or(0, |alpn| 1 + alpn.len());
        // Presence, version, suite, secret's length, extended_ms, chain's
        // presence, ALPN's presence, application data's length, time, age
        // offset, QUIC version.
        1 + 2
            + 2
            + 1
            + 1
            + 1
            + 1
            + 2
            + 8
            + 4
            + 1
            + sni
            + self.master_secret.len()
            + chain
            + alpn
            + self.application_data.len()
    }

    /// Bind the ticket to the QUIC version of the connection issuing it
    pub(crate) fn set_quic_version(&mut self, version: QuicVersion) {
        self.quic_version = Some(version);
    }

    #[cfg(feature = "tls12")]
    pub(crate) fn set_extended_ms_used(&mut self) {
        self.extended_ms = true;
    }

    pub(crate) fn set_freshness(
        mut self,
        obfuscated_client_age_ms: u32,
        time_now: UnixTime,
    ) -> Self {
        let client_age_ms = obfuscated_client_age_ms.wrapping_sub(self.age_obfuscation_offset);
        let server_age_ms =
            (time_now.as_secs().saturating_sub(self.creation_time_sec) as u32).saturating_mul(1000);

        let age_difference = server_age_ms.abs_diff(client_age_ms);

        self.freshness = Some(age_difference <= MAX_FRESHNESS_SKEW_MS);
        self
    }

    pub(crate) fn is_fresh(&self) -> bool {
        self.freshness.unwrap_or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "std")] // for UnixTime::now
    #[test]
    fn serversessionvalue_is_debug() {
        use std::{format, println};
        let ssv = ServerSessionValue::new(
            None,
            ProtocolVersion::TLSv1_3,
            CipherSuite::TLS13_AES_128_GCM_SHA256,
            &[0xa5; 48],
            None,
            None,
            &[4, 5, 6],
            UnixTime::now(),
            0x12345678,
        );
        let debug = format!("{ssv:?}");
        println!("{debug}");
        assert!(debug.contains("application_data: 040506"));
        assert!(!debug.contains("a5a5"), "{debug}");
    }

    #[test]
    fn serversessionvalue_no_sni() {
        let bytes = [
            0x00, 0x03, 0x03, 0xc0, 0x23, 0x03, 0x01, 0x02, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x12, 0x23, 0x34, 0x45, 0x56, 0x67, 0x78, 0x89, 0xfe, 0xed, 0xf0, 0x0d, 0x00,
        ];
        let mut rd = Reader::init(&bytes);
        let ssv = ServerSessionValue::read(&mut rd).unwrap();
        assert_eq!(ssv.get_encoding(), bytes);
    }

    #[test]
    fn serversessionvalue_with_cert() {
        let bytes = [
            0x00, 0x03, 0x03, 0xc0, 0x23, 0x03, 0x01, 0x02, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x12, 0x23, 0x34, 0x45, 0x56, 0x67, 0x78, 0x89, 0xfe, 0xed, 0xf0, 0x0d, 0x00,
        ];
        let mut rd = Reader::init(&bytes);
        let ssv = ServerSessionValue::read(&mut rd).unwrap();
        assert_eq!(ssv.get_encoding(), bytes);
    }

    #[cfg(feature = "std")] // for UnixTime::now
    #[test]
    fn serversessionvalue_keeps_its_quic_version() {
        let versions = [
            None,
            Some(QuicVersion::V1Draft),
            Some(QuicVersion::V1),
            Some(QuicVersion::V2),
        ];
        for version in versions {
            let mut ssv = ServerSessionValue::new(
                None,
                ProtocolVersion::TLSv1_3,
                CipherSuite::TLS13_AES_128_GCM_SHA256,
                &[0xa5; 48],
                None,
                None,
                &[],
                UnixTime::now(),
                0,
            );
            if let Some(version) = version {
                ssv.set_quic_version(version);
            }
            let encoding = ssv.get_encoding();
            let read = ServerSessionValue::read(&mut Reader::init(&encoding)).unwrap();
            assert_eq!(read.quic_version, version);
        }
    }

    /// A session of every shape encodes at exactly the length it states,
    /// and reads back as it was: name, secret, chain, protocol and data.
    #[test]
    fn serversessionvalue_encodes_at_its_stated_length_and_reads_back() {
        use std::vec;
        let name = DnsName::try_from("a.example.com").unwrap();
        let certs = [
            CertificateDer::from(vec![1; 300]),
            CertificateDer::from(vec![]),
            CertificateDer::from(vec![2; 70_000 - 300]),
        ];
        for sni in [None, Some(name.clone())] {
            for chain in [None, Some(&certs[..0]), Some(&certs[..2]), Some(&certs[..])] {
                for alpn in [None, Some(&b""[..]), Some(&[b'h'; 255][..])] {
                    for data in [&b""[..], &[7; 300][..]] {
                        let ssv = ServerSessionValue::new(
                            sni.clone(),
                            ProtocolVersion::TLSv1_3,
                            CipherSuite::TLS13_AES_128_GCM_SHA256,
                            &[0xa5; 48],
                            chain,
                            alpn,
                            data,
                            UnixTime::since_unix_epoch(core::time::Duration::from_secs(9)),
                            3,
                        );
                        let mut encoding = Vec::with_capacity(ssv.encoded_len());
                        ssv.encode(&mut encoding);
                        assert_eq!(encoding.len(), ssv.encoded_len());
                        let Ok(read) = ServerSessionValue::read_bytes(&encoding) else {
                            // Past the certificate limit: refused whole.
                            assert_eq!(chain.map(<[_]>::len), Some(3));
                            continue;
                        };
                        assert_eq!(read.sni, sni);
                        assert_eq!(read.master_secret, &[0xa5; 48]);
                        let read_chain = read
                            .client_cert_chain
                            .map(|chain| chain.certs().collect::<Vec<_>>());
                        let chain = chain.map(|certs| {
                            certs.iter().map(|cert| cert.as_ref()).collect::<Vec<_>>()
                        });
                        assert_eq!(read_chain, chain);
                        assert_eq!(read.alpn, alpn);
                        assert_eq!(read.application_data, data);
                        assert_eq!(read.creation_time_sec, 9);
                        assert_eq!(read.age_obfuscation_offset, 3);
                    }
                }
            }
        }
    }
}
