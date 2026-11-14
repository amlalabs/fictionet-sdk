use fictionet_buf::Fork;
use pki_types::ServerName;

use crate::budget::BudgetHandle;
use crate::enums::SignatureScheme;
use crate::msgs::persist;
use crate::sync::Arc;
use crate::{client, sign, NamedGroup};

/// An implementer of `ClientSessionStore` which does nothing.
#[derive(Debug, Fork)]
pub(crate) struct NoClientSessionStorage;

impl client::ClientSessionStore for NoClientSessionStorage {
    fn fork(&self) -> alloc::boxed::Box<dyn client::ClientSessionStore> {
        alloc::boxed::Box::new(Fork::fork(self))
    }
    fn budget(&self) -> Option<BudgetHandle> {
        None
    }

    fn set_kx_hint(&mut self, _: &ServerName<'_>, _: NamedGroup) {}

    fn kx_hint(&self, _: &ServerName<'_>) -> Option<NamedGroup> {
        None
    }

    fn set_tls12_session(&mut self, _: &ServerName<'_>, _: persist::Tls12ClientSessionValue) {}

    fn tls12_session(&self, _: &ServerName<'_>) -> Option<persist::Tls12ClientSessionValue> {
        None
    }

    fn remove_tls12_session(&mut self, _: &ServerName<'_>) {}

    fn insert_tls13_ticket(&mut self, _: &ServerName<'_>, _: persist::Tls13ClientSessionValue) {}

    fn take_tls13_ticket(
        &mut self,
        _: &ServerName<'_>,
    ) -> Option<persist::Tls13ClientSessionValue> {
        None
    }
}

#[cfg(any(feature = "std", feature = "hashbrown"))]
mod cache {
    use alloc::vec::Vec;
    use core::fmt;

    use pki_types::ServerName;

    use crate::budget::{Account, BudgetHandle, Paid};
    use crate::msgs::persist;
    use crate::NamedGroup;
    use fictionet_buf::Fork;

    const MAX_TLS13_TICKETS_PER_SERVER: usize = 8;

    /// What the cache keeps for one server.
    struct ServerData {
        name: ServerName<'static>,

        kx_hint: Option<NamedGroup>,

        // Zero or one TLS1.2 sessions.
        #[cfg(feature = "tls12")]
        tls12: Option<persist::Tls12ClientSessionValue>,

        // Up to MAX_TLS13_TICKETS_PER_SERVER TLS1.3 tickets, oldest first.
        tls13: Vec<persist::Tls13ClientSessionValue>,

        /// The name's copy and the tickets' array; freed before it is
        /// given back. Each session pays for itself.
        _paid: Paid,
    }

    impl Fork for ServerData {
        fn fork(&self) -> Self {
            Self {
                name: self.name.clone(),
                kx_hint: self.kx_hint,
                #[cfg(feature = "tls12")]
                tls12: self.tls12.fork(),
                tls13: self.tls13.fork(),
                _paid: self._paid.fork(),
            }
        }
    }

    impl ServerData {
        /// A server's entry, its copy of `name` and its array of tickets
        /// charged to `account` before they are made. `None`, making
        /// nothing, if the budget refuses.
        fn new(name: &ServerName<'_>, account: &Account) -> Option<Self> {
            let name_bytes = match name {
                ServerName::DnsName(name) => name.as_ref().len(),
                _ => 0,
            };
            let tickets =
                MAX_TLS13_TICKETS_PER_SERVER * size_of::<persist::Tls13ClientSessionValue>();
            let mut paid = Paid::open(account);
            if !paid.grow_by(name_bytes + tickets) {
                return None;
            }
            Some(Self {
                name: name.to_owned(),
                kx_hint: None,
                #[cfg(feature = "tls12")]
                tls12: None,
                tls13: Vec::with_capacity(MAX_TLS13_TICKETS_PER_SERVER),
                _paid: paid,
            })
        }
    }

    /// The servers, oldest first, in an array made once at its most.
    struct Servers {
        list: Vec<ServerData>,
        max: usize,
        account: Account,
        /// The array; freed before it is given back.
        _paid: Paid,
    }

    impl Fork for Servers {
        fn fork(&self) -> Self {
            Self {
                list: self.list.fork(),
                max: self.max,
                account: None,
                _paid: self._paid.fork(),
            }
        }
    }

    impl Servers {
        fn new(max: usize, account: Account) -> Option<Self> {
            let mut paid = Paid::open(&account);
            if !paid.grow_by(max.checked_mul(size_of::<ServerData>())?) {
                return None;
            }
            Some(Self {
                list: Vec::with_capacity(max),
                max,
                account,
                _paid: paid,
            })
        }

        fn get(&self, name: &ServerName<'_>) -> Option<&ServerData> {
            self.list.iter().find(|data| data.name == *name)
        }

        fn get_mut(&mut self, name: &ServerName<'_>) -> Option<&mut ServerData> {
            self.list.iter_mut().find(|data| data.name == *name)
        }

        /// Edits `name`'s entry, adding one if there is none: the oldest
        /// server goes first if the array is full. Nothing happens if the
        /// budget has no room for a new entry.
        fn edit(&mut self, name: &ServerName<'_>, edit: impl FnOnce(&mut ServerData)) {
            if let Some(data) = self.get_mut(name) {
                return edit(data);
            }
            if self.max == 0 {
                return;
            }
            if self.list.len() == self.max {
                self.list.remove(0);
            }
            if let Some(mut data) = ServerData::new(name, &self.account) {
                edit(&mut data);
                self.list.push(data);
            }
        }
    }

    /// An implementer of `ClientSessionStore` that stores everything
    /// in memory.
    ///
    /// It enforces a limit on the number of entries to bound memory usage.
    #[derive(Fork)]
    pub struct ClientSessionMemoryCache {
        servers: Servers,
    }

    impl ClientSessionMemoryCache {
        /// Make a new `ClientSessionMemoryCache`.
        ///
        /// `size` determines the maximum number of servers to remember:
        /// `size` divided by `MAX_TLS13_TICKETS_PER_SERVER` (8), rounded
        /// up. Each server keeps up to 8 TLS 1.3 tickets. When the maximum
        /// is reached, the server that was added first is evicted.
        ///
        /// For example, `new(100)` remembers up to 13 servers. Any `size`
        /// from 1 to 8 remembers one server, and a `size` of 0 remembers
        /// none.
        pub fn new(size: usize) -> Self {
            Self {
                servers: Servers::new(Self::max_servers(size), None)
                    .expect("an unbudgeted cache is made"),
            }
        }

        /// A `ClientSessionMemoryCache` for `size` as in [`Self::new`], whose
        /// sessions and servers are paid from `budget`, its own, and never
        /// from the connections that store them: the array of servers now,
        /// for the cache's life, and each server and session as it is kept,
        /// until it is freed. A session the budget has no room for is not
        /// kept. `None`, making nothing, if the budget has no room for the
        /// array.
        #[cfg(feature = "std")]
        pub fn with_budget(size: usize, budget: BudgetHandle) -> Option<Self> {
            Some(Self {
                servers: Servers::new(Self::max_servers(size), Some(budget))?,
            })
        }

        /// Make a new `ClientSessionMemoryCache`.
        ///
        /// `size` determines the maximum number of servers to remember:
        /// `size` divided by `MAX_TLS13_TICKETS_PER_SERVER` (8), rounded
        /// up. Each server keeps up to 8 TLS 1.3 tickets. When the maximum
        /// is reached, the server that was added first is evicted.
        ///
        /// For example, `new(100)` remembers up to 13 servers. Any `size`
        /// from 1 to 8 remembers one server, and a `size` of 0 remembers
        /// none.
        fn max_servers(size: usize) -> usize {
            // Round up so that any non-zero size holds at least one server.
            size.saturating_add(MAX_TLS13_TICKETS_PER_SERVER - 1) / MAX_TLS13_TICKETS_PER_SERVER
        }
    }

    impl super::client::ClientSessionStore for ClientSessionMemoryCache {
        fn fork(&self) -> alloc::boxed::Box<dyn super::client::ClientSessionStore> {
            alloc::boxed::Box::new(Fork::fork(self))
        }
        fn budget(&self) -> Option<BudgetHandle> {
            self.servers.account.clone()
        }

        fn set_kx_hint(&mut self, server_name: &ServerName<'_>, group: NamedGroup) {
            self.servers
                .edit(server_name, |data| data.kx_hint = Some(group));
        }

        fn kx_hint(&self, server_name: &ServerName<'_>) -> Option<NamedGroup> {
            self.servers.get(server_name).and_then(|sd| sd.kx_hint)
        }

        fn set_tls12_session(
            &mut self,
            _server_name: &ServerName<'_>,
            _value: persist::Tls12ClientSessionValue,
        ) {
            #[cfg(feature = "tls12")]
            self.servers
                .edit(_server_name, |data| data.tls12 = Some(_value));
        }

        fn tls12_session(
            &self,
            _server_name: &ServerName<'_>,
        ) -> Option<persist::Tls12ClientSessionValue> {
            #[cfg(not(feature = "tls12"))]
            return None;

            #[cfg(feature = "tls12")]
            self.servers
                .get(_server_name)
                .and_then(|sd| sd.tls12.clone())
        }

        fn remove_tls12_session(&mut self, _server_name: &ServerName<'_>) {
            #[cfg(feature = "tls12")]
            if let Some(data) = self.servers.get_mut(_server_name) {
                data.tls12 = None;
            }
        }

        fn insert_tls13_ticket(
            &mut self,
            server_name: &ServerName<'_>,
            value: persist::Tls13ClientSessionValue,
        ) {
            self.servers.edit(server_name, |data| {
                if data.tls13.len() == MAX_TLS13_TICKETS_PER_SERVER {
                    data.tls13.remove(0);
                }
                data.tls13.push(value);
            });
        }

        fn take_tls13_ticket(
            &mut self,
            server_name: &ServerName<'_>,
        ) -> Option<persist::Tls13ClientSessionValue> {
            self.servers
                .get_mut(server_name)
                .and_then(|data| data.tls13.pop())
        }
    }

    impl fmt::Debug for ClientSessionMemoryCache {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            // Note: we omit self.servers as it may contain sensitive data.
            f.debug_struct("ClientSessionMemoryCache").finish()
        }
    }
}

#[cfg(any(feature = "std", feature = "hashbrown"))]
pub use cache::ClientSessionMemoryCache;

#[derive(Debug)]
pub(super) struct FailResolveClientCert {}

impl client::ResolvesClientCert for FailResolveClientCert {
    fn signing_size(&self) -> Result<usize, crate::Error> {
        Ok(0)
    }

    fn resolve(
        &self,
        _root_hint_subjects: &[crate::DistinguishedName],
        _sigschemes: &[SignatureScheme],
    ) -> Option<Arc<sign::CertifiedKey>> {
        None
    }

    fn has_certs(&self) -> bool {
        false
    }
}

/// An exemplar `ResolvesClientCert` implementation that always resolves to a single
/// [RFC 7250] raw public key.
///
/// [RFC 7250]: https://tools.ietf.org/html/rfc7250
#[derive(Clone, Debug)]
pub struct AlwaysResolvesClientRawPublicKeys(Arc<sign::CertifiedKey>);
impl AlwaysResolvesClientRawPublicKeys {
    /// Create a new `AlwaysResolvesClientRawPublicKeys` instance.
    pub fn new(certified_key: Arc<sign::CertifiedKey>) -> Self {
        Self(certified_key)
    }
}

impl client::ResolvesClientCert for AlwaysResolvesClientRawPublicKeys {
    fn signing_size(&self) -> Result<usize, crate::Error> {
        self.0.key.signing_size()
    }

    fn resolve(
        &self,
        _root_hint_subjects: &[crate::DistinguishedName],
        _sigschemes: &[SignatureScheme],
    ) -> Option<Arc<sign::CertifiedKey>> {
        Some(self.0.clone())
    }

    fn only_raw_public_keys(&self) -> bool {
        true
    }

    /// Returns true if the resolver is ready to present an identity.
    ///
    /// Even though the function is called `has_certs`, it returns true
    /// although only an RPK (Raw Public Key) is available, not an actual certificate.
    fn has_certs(&self) -> bool {
        true
    }
}

#[cfg(test)]
#[macro_rules_attribute::apply(test_for_each_provider)]
mod tests {
    use core::time::Duration;
    use std::format;
    use std::prelude::v1::*;

    use pki_types::{ServerName, UnixTime};

    use super::provider::cipher_suite;
    #[cfg(feature = "std")]
    use super::ClientSessionMemoryCache;
    use super::NoClientSessionStorage;
    use crate::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
    use crate::client::{ClientSessionStore, ResolvesClientCert};
    use crate::msgs::enums::NamedGroup;
    #[cfg(feature = "tls12")]
    use crate::msgs::handshake::SessionId;
    use crate::msgs::persist::Tls13ClientSessionValue;
    use crate::pki_types::CertificateDer;
    use crate::suites::SupportedCipherSuite;
    use crate::sync::Arc;
    use crate::{sign, DigitallySignedStruct, Error, SignatureScheme};

    #[test]
    fn test_noclientsessionstorage_does_nothing() {
        let mut c = NoClientSessionStorage {};
        let name = ServerName::try_from("example.com").unwrap();
        let now = UnixTime::now();
        let server_cert_verifier: Arc<dyn ServerCertVerifier> = Arc::new(DummyServerCertVerifier);
        let resolves_client_cert: Arc<dyn ResolvesClientCert> = Arc::new(DummyResolvesClientCert);

        c.set_kx_hint(&name, NamedGroup::X25519);
        assert_eq!(None, c.kx_hint(&name));

        #[cfg(feature = "tls12")]
        {
            use crate::msgs::persist::Tls12ClientSessionValue;
            let SupportedCipherSuite::Tls12(tls12_suite) =
                cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384
            else {
                unreachable!()
            };

            c.set_tls12_session(
                &name,
                Tls12ClientSessionValue::new(
                    &None,
                    tls12_suite,
                    SessionId::empty(),
                    &[],
                    &[],
                    None,
                    &server_cert_verifier,
                    &resolves_client_cert,
                    now,
                    0,
                    true,
                )
                .unwrap(),
            );
            assert!(c.tls12_session(&name).is_none());
            c.remove_tls12_session(&name);
        }

        let SupportedCipherSuite::Tls13(tls13_suite) = cipher_suite::TLS13_AES_256_GCM_SHA384
        else {
            unreachable!();
        };
        c.insert_tls13_ticket(
            &name,
            Tls13ClientSessionValue::new(
                &None,
                tls13_suite,
                &[],
                &[],
                None,
                &server_cert_verifier,
                &resolves_client_cert,
                now,
                0,
                0,
                0,
                None,
            )
            .unwrap(),
        );
        assert!(c.take_tls13_ticket(&name).is_none());
    }

    #[test]
    fn debug_of_session_types() {
        let server_cert_verifier: Arc<dyn ServerCertVerifier> = Arc::new(DummyServerCertVerifier);
        let resolves_client_cert: Arc<dyn ResolvesClientCert> = Arc::new(DummyResolvesClientCert);

        #[cfg(feature = "tls12")]
        {
            use crate::msgs::persist::Tls12ClientSessionValue;
            let SupportedCipherSuite::Tls12(tls12_suite) =
                cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384
            else {
                unreachable!()
            };

            let tls12 = Tls12ClientSessionValue::new(
                &None,
                tls12_suite,
                SessionId::empty(),
                &[5],
                &[0xa5; 48],
                None,
                &server_cert_verifier,
                &resolves_client_cert,
                UnixTime::since_unix_epoch(Duration::from_secs(1)),
                2,
                true,
            )
            .unwrap();
            let debug = format!("{tls12:?}");
            assert!(debug.contains("ClientSessionCommon { ticket: 05, epoch: 1, lifetime_secs: 2,"));
            assert!(!debug.contains("a5a5"), "{debug}");
        }

        let SupportedCipherSuite::Tls13(tls13_suite) = cipher_suite::TLS13_AES_256_GCM_SHA384
        else {
            unreachable!();
        };
        let tls13 = Tls13ClientSessionValue::new(
            &None,
            tls13_suite,
            &[5],
            &[0xa5; 32],
            None,
            &server_cert_verifier,
            &resolves_client_cert,
            UnixTime::since_unix_epoch(Duration::from_secs(1)),
            2,
            3,
            0,
            None,
        )
        .unwrap();
        let debug = format!("{tls13:?}");
        assert!(debug.contains("ClientSessionCommon { ticket: 05, epoch: 1, lifetime_secs: 2,"));
        assert!(!debug.contains("a5a5"), "{debug}");
    }

    /// For each `size` from 1 to 8, the cache keeps one server's key
    /// exchange hint and TLS 1.3 ticket.
    #[cfg(feature = "std")]
    #[test]
    fn test_clientsessionmemorycache_small_sizes_retain_server() {
        for size in 1..=8 {
            let mut c = ClientSessionMemoryCache::new(size);
            let name = ServerName::try_from("example.com").unwrap();

            c.set_kx_hint(&name, NamedGroup::X25519);
            assert_eq!(c.kx_hint(&name), Some(NamedGroup::X25519), "size {size}");

            c.insert_tls13_ticket(&name, tls13_session(UnixTime::now()));
            assert!(c.take_tls13_ticket(&name).is_some(), "size {size}");
        }
    }

    /// A cache of size 9 remembers two servers: after three servers are
    /// added, the first is evicted and the other two remain.
    #[cfg(feature = "std")]
    #[test]
    fn test_clientsessionmemorycache_evicts_oldest_server() {
        let mut c = ClientSessionMemoryCache::new(9);
        let first = ServerName::try_from("first.example.com").unwrap();
        let second = ServerName::try_from("second.example.com").unwrap();
        let third = ServerName::try_from("third.example.com").unwrap();

        c.set_kx_hint(&first, NamedGroup::X25519);
        c.set_kx_hint(&second, NamedGroup::X25519);
        c.set_kx_hint(&third, NamedGroup::X25519);

        assert_eq!(c.kx_hint(&first), None);
        assert_eq!(c.kx_hint(&second), Some(NamedGroup::X25519));
        assert_eq!(c.kx_hint(&third), Some(NamedGroup::X25519));
    }

    /// Test helper: builds a placeholder TLS 1.3 ticket. Its contents are
    /// empty or dummy values; the tests only check whether the cache
    /// keeps it.
    #[cfg(feature = "std")]
    fn tls13_session(now: UnixTime) -> Tls13ClientSessionValue {
        let SupportedCipherSuite::Tls13(tls13_suite) = cipher_suite::TLS13_AES_256_GCM_SHA384
        else {
            unreachable!();
        };
        let server_cert_verifier: Arc<dyn ServerCertVerifier> = Arc::new(DummyServerCertVerifier);
        let resolves_client_cert: Arc<dyn ResolvesClientCert> = Arc::new(DummyResolvesClientCert);
        Tls13ClientSessionValue::new(
            &None,
            tls13_suite,
            &[],
            &[],
            None,
            &server_cert_verifier,
            &resolves_client_cert,
            now,
            0,
            0,
            0,
            None,
        )
        .unwrap()
    }

    #[derive(Debug)]
    struct DummyServerCertVerifier;

    impl ServerCertVerifier for DummyServerCertVerifier {
        #[cfg_attr(coverage_nightly, coverage(off))]
        fn verify_server_cert(
            &self,
            _end_entity: &CertificateDer<'_>,
            _intermediates: &[CertificateDer<'_>],
            _server_name: &ServerName<'_>,
            _ocsp_response: &[u8],
            _now: UnixTime,
        ) -> Result<ServerCertVerified, Error> {
            unreachable!()
        }

        #[cfg_attr(coverage_nightly, coverage(off))]
        fn verify_tls12_signature(
            &self,
            _message: &[u8],
            _cert: &CertificateDer<'_>,
            _dss: &DigitallySignedStruct,
        ) -> Result<HandshakeSignatureValid, Error> {
            unreachable!()
        }

        #[cfg_attr(coverage_nightly, coverage(off))]
        fn verify_tls13_signature(
            &self,
            _message: &[u8],
            _cert: &CertificateDer<'_>,
            _dss: &DigitallySignedStruct,
        ) -> Result<HandshakeSignatureValid, Error> {
            unreachable!()
        }

        #[cfg_attr(coverage_nightly, coverage(off))]
        fn supported_verify_schemes(&self) -> &[SignatureScheme] {
            unreachable!()
        }
    }

    #[derive(Debug)]
    struct DummyResolvesClientCert;

    impl ResolvesClientCert for DummyResolvesClientCert {
        fn signing_size(&self) -> Result<usize, Error> {
            Ok(0)
        }

        #[cfg_attr(coverage_nightly, coverage(off))]
        fn resolve(
            &self,
            _root_hint_subjects: &[crate::DistinguishedName],
            _sigschemes: &[SignatureScheme],
        ) -> Option<Arc<sign::CertifiedKey>> {
            unreachable!()
        }

        #[cfg_attr(coverage_nightly, coverage(off))]
        fn has_certs(&self) -> bool {
            unreachable!()
        }
    }
}
