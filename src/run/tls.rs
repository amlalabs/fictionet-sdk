//! Runtime TLS factories and their per-run resumption cache.
use crate::stdlib::services::tls::{self, CertifiedKey, Selected, SelectedConfig, TlsLayer};
use crate::sync::Mutex;
use crate::{Budget, Cx};
use std::collections::VecDeque;
use std::sync::{Arc, Weak};
use std::time::{SystemTime, UNIX_EPOCH};

/// A TLS factory for the async run's proc family.
pub type TlsFactory = tls::Factory<super::AsyncState, super::RunProc, Cx>;
/// An accepted connection offered to a runtime TLS factory.
pub type TlsOpening = tls::Opening<super::AsyncState, super::RunProc, Cx>;

/// One connection's run state: the time, randomness and session storage
/// rustls reads and changes as the connection goes on.
///
/// - **Time** is `start` plus the time since the run started, from `fcx`.
///   `start` is the world's date and time when the run started, which the
///   world takes from its arguments (see [No dates](fictionet::time#no-dates)).
///   So a world set in 2019 checks certificates against 2019. A layer that
///   holds the run state moves this time on with the world's clock.
/// - **Random values**, such as the server random, session IDs, ephemeral
///   keys and RSA-PSS salts, come from a stream of the connection's own,
///   derived by [`Cx::connection_stream`](fictionet::Cx::connection_stream).
///   ECDSA uses deterministic RFC 6979 nonces, and Ed25519 signatures are
///   deterministic.
///
/// It keeps no sessions and issues no tickets. A server's connections share
/// sessions through a [`tls::session_store`] put in `server_sessions`, and a
/// client keeps its own in a [`tls::client_session_store`] put in
/// `client_sessions`.
///
/// With fixed certificates and world date, a closed lab repeats its TLS
/// records for the same seed and ordered inputs. A real run uses the same
/// random streams, but real peers determine handshake timing and the order
/// in which their inputs arrive.
pub fn tls_state(fcx: &Cx, start: SystemTime) -> rustls::RunState {
    tls::run_state_from(
        &mut fcx.connection_stream(&crate::stdlib::network::ConnInfo::default()),
        fcx.now(),
        start,
    )
}

// Engine configurations retain resumption state only for the same run,
// certificate object and protocol list. Expired material leaves the cache.
const CONFIG_CACHE_LIMIT: usize = 64;

struct CachedConfig {
    cx: Cx,
    certificate: Weak<CertifiedKey>,
    alpn: Vec<Vec<u8>>,
    selected: SelectedConfig,
}

struct Configs {
    entries: VecDeque<CachedConfig>,
    /// What the configurations' session stores are paid from.
    sessions: Budget,
}

impl Configs {
    fn new(sessions: Budget) -> Self {
        Self {
            entries: VecDeque::new(),
            sessions,
        }
    }

    fn get(
        &mut self,
        cx: &Cx,
        selected: &Selected,
        configure: &dyn Fn(&mut tls::ServerConfig),
    ) -> Result<SelectedConfig, rustls::Error> {
        self.entries
            .retain(|entry| !entry.cx.is_cancelled() && entry.certificate.strong_count() != 0);
        let certificate = Arc::downgrade(&selected.certificate);
        if let Some(index) = self.entries.iter().position(|entry| {
            Arc::ptr_eq(&entry.cx.run, &cx.run)
                && Weak::ptr_eq(&entry.certificate, &certificate)
                && entry.alpn == selected.alpn
        }) {
            let entry = self.entries.remove(index).expect("cache entry exists");
            let config = entry.selected.clone();
            self.entries.push_back(entry);
            return Ok(config);
        }
        if self.entries.len() == CONFIG_CACHE_LIMIT {
            // Before the new one is paid for, so its store can use what
            // the oldest gives back.
            self.entries.pop_front();
        }
        let mut config = selected.rustls_config()?;
        configure(&mut config);
        let configured = SelectedConfig {
            config: Arc::new(config),
            sessions: Some(tls::session_store(&self.sessions)?),
        };
        self.entries.push_back(CachedConfig {
            cx: cx.clone(),
            certificate,
            alpn: selected.alpn.clone(),
            selected: configured.clone(),
        });
        Ok(configured)
    }
}

impl TlsFactory {
    /// Uses the stdlib TLS layer with rustls settings chosen by `configure`.
    /// Certificates and ALPN still come from the listener's neutral selection.
    /// `start` is the world's date at the start of the run. Up to 64 recent
    /// configurations retain session resumption state, isolated by run,
    /// certificate identity and ALPN. Reuse the certificate's `Arc` to resume;
    /// changing material or protocols starts fresh session state. `configure`
    /// runs only when a configuration is built, not on cache hits. Eviction
    /// may cause a later connection to perform a full handshake. Each
    /// configuration's session store is paid for from `sessions` once, when
    /// it is built, so the sessions connections leave hold nothing they
    /// allocated; a configuration `sessions` has no room for is not built,
    /// and the name is refused.
    pub fn rustls(
        start: SystemTime,
        sessions: Budget,
        configure: impl Fn(&mut tls::ServerConfig) + Send + Sync + 'static,
    ) -> Self {
        let configure = Arc::new(configure);
        let cache = Arc::new(Mutex::new(Configs::new(sessions)));
        Self::new(move |opening| {
            let (configure, cache) = (configure.clone(), cache.clone());
            let shared = tls::run_state_from(
                &mut opening.context.connection_stream(&opening.info),
                opening.context.now(),
                start,
            );
            TlsLayer::selecting(
                move |hello| {
                    let (configure, cache, cx) =
                        (configure.clone(), cache.clone(), opening.context.clone());
                    (opening.select)(hello.server_name())
                        .map(move |selected| cache.lock().get(&cx, &selected?, &*configure).ok())
                },
                shared,
            )
            .handshake_by(opening.deadline)
        })
    }
}

impl Default for TlsFactory {
    /// Uses the run's clock relative to the Unix epoch, without client
    /// authentication. Resumption ticket lifetimes follow elapsed run time.
    /// Use [`TlsFactory::rustls`] to set a world date for certificate validation.
    fn default() -> Self {
        Self::rustls(UNIX_EPOCH, Budget::unlimited(), |_| {})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::codec::Wire;

    fn certificate(cx: &Cx) -> Arc<CertifiedKey> {
        use fictionet::stdlib::{protocols::x509, services::ca::Ca};
        Ca::new(cx, "Cache CA")
            .unwrap()
            .issue(
                cx,
                &["cache.example"],
                x509::Validity {
                    not_before: x509::Time::from_unix(1_700_000_000).unwrap(),
                    not_after: x509::Time::from_unix(2_000_000_000).unwrap(),
                },
            )
            .unwrap()
            .certified_key()
    }

    #[test]
    fn configurations_resume_only_with_the_same_material_and_protocols() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(92),
            |cx| async move {
                let mut cache = Configs::new(Budget::unlimited());
                let mut selected = Selected {
                    certificate: certificate(&cx),
                    alpn: vec![b"first".to_vec()],
                };
                let first = cache.get(&cx, &selected, &|_| {})?;
                let reused = cache.get(&cx, &selected, &|_| panic!("cached config rebuilt"))?;
                assert!(Arc::ptr_eq(&first.config, &reused.config));
                assert!(Arc::ptr_eq(
                    &first.sessions.as_ref().unwrap().0,
                    &reused.sessions.as_ref().unwrap().0
                ));
                selected.alpn = vec![b"second".to_vec()];
                let changed = cache.get(&cx, &selected, &|_| {})?;
                assert!(!Arc::ptr_eq(
                    &first.sessions.as_ref().unwrap().0,
                    &changed.sessions.as_ref().unwrap().0
                ));
                selected.alpn = vec![b"first".to_vec()];
                selected.certificate = Arc::new(CertifiedKey {
                    chain: selected.certificate.chain.clone(),
                    key: selected.certificate.key.clone_key(),
                });
                let rotated = cache.get(&cx, &selected, &|_| {})?;
                assert!(!Arc::ptr_eq(
                    &first.sessions.as_ref().unwrap().0,
                    &rotated.sessions.as_ref().unwrap().0
                ));
                assert_eq!(
                    cache.entries.len(),
                    1,
                    "expired certificate entries leave the cache"
                );
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn configuration_cache_evicts_the_least_recently_used_entry() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(93),
            |cx| async move {
                let mut cache = Configs::new(Budget::unlimited());
                let mut selected = Selected {
                    certificate: certificate(&cx),
                    alpn: vec![vec![0]],
                };
                let oldest = cache.get(&cx, &selected, &|_| {})?;
                selected.alpn = vec![vec![1]];
                let touched = cache.get(&cx, &selected, &|_| {})?;
                for protocol in 2..=CONFIG_CACHE_LIMIT {
                    selected.alpn = vec![vec![protocol as u8]];
                    cache.get(&cx, &selected, &|_| {})?;
                }
                assert_eq!(cache.entries.len(), CONFIG_CACHE_LIMIT);
                selected.alpn = vec![vec![1]];
                assert!(Arc::ptr_eq(
                    &touched.config,
                    &cache.get(&cx, &selected, &|_| {})?.config
                ));
                selected.alpn = vec![vec![0]];
                assert!(!Arc::ptr_eq(
                    &oldest.config,
                    &cache.get(&cx, &selected, &|_| {})?.config
                ));
                selected.alpn = vec![vec![1]];
                assert!(Arc::ptr_eq(
                    &touched.config,
                    &cache.get(&cx, &selected, &|_| {})?.config
                ));
                assert_eq!(cache.entries.len(), CONFIG_CACHE_LIMIT);
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A configuration's session store is charged to the cache's budget
    /// once, when the configuration is built, and given back when the last
    /// holder drops it; a budget without room for it builds nothing. The
    /// configuration bounds its handshake output.
    #[test]
    fn a_configurations_sessions_are_paid_once_by_its_keeper() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(96),
            |cx| async move {
                let store = tls::SESSIONS * (rustls::server::SLOT_KEY + rustls::server::SLOT_VALUE);
                let selected = Selected {
                    certificate: certificate(&cx),
                    alpn: vec![b"first".to_vec()],
                };

                let tight = Budget::new(store / 2);
                let mut cache = Configs::new(tight.clone());
                assert!(cache.get(&cx, &selected, &|_| {}).is_err());
                assert_eq!(tight.used(), 0);

                let budget = Budget::new(4 * store);
                let mut cache = Configs::new(budget.clone());
                let config = cache.get(&cx, &selected, &|_| {})?;
                let paid = budget.used();
                assert!(paid >= store);
                {
                    let mut shared = fictionet::run::tls_state(&cx, UNIX_EPOCH);
                    shared.server_sessions = Box::new(config.sessions.clone().unwrap());
                    assert!(config.config.most_connection(&shared).is_some());
                }
                cache.get(&cx, &selected, &|_| panic!("cached config rebuilt"))?;
                assert_eq!(budget.used(), paid, "a hit pays again");
                drop(cache);
                assert_eq!(budget.used(), paid, "the config's holder still has it");
                drop(config);
                assert_eq!(budget.used(), 0);
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn cached_configurations_do_not_cross_runs() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(94),
            |cx| async move {
                let mut cache = Configs::new(Budget::unlimited());
                let selected = Selected {
                    certificate: certificate(&cx),
                    alpn: Vec::new(),
                };
                let first = cache.get(&cx, &selected, &|_| {})?;
                fictionet::lab(fictionet::Seed::from_u64(95), move |other| async move {
                    assert!(!cx.is_cancelled());
                    let second = cache.get(&other, &selected, &|_| {})?;
                    assert!(!Arc::ptr_eq(&first.config, &second.config));
                    assert!(!Arc::ptr_eq(
                        &first.sessions.as_ref().unwrap().0,
                        &second.sessions.as_ref().unwrap().0
                    ));
                    Ok(())
                })
                .await
            },
        ))
        .unwrap();
    }

    #[test]
    fn selected_material_is_available_without_a_tls_engine_and_stays_immutable() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(91),
            |cx| async move {
                use fictionet::stdlib::protocols::x509;
                use fictionet::stdlib::services::ca::Ca;
                let ca = Ca::new(&cx, "Selection CA")?;
                let certificate = ca
                    .issue(
                        &cx,
                        &["selected.example"],
                        x509::Validity {
                            not_before: x509::Time::from_unix(1_700_000_000)?,
                            not_after: x509::Time::from_unix(2_000_000_000)?,
                        },
                    )?
                    .certified_key();
                let chain = certificate.chain.clone();
                let key = certificate.key.secret_der().to_vec();
                let selected = Selected {
                    certificate: certificate.clone(),
                    alpn: vec![b"example".to_vec()],
                };
                let parsed = x509::Certificate::parse(&selected.certificate.chain[0])?;
                assert_eq!(
                    parsed.tbs.issuer,
                    x509::Certificate::parse(&ca.cert_der())?.tbs.subject
                );
                let mut configured = selected.rustls_config()?;
                assert_eq!(configured.alpn_protocols, selected.alpn);
                configured.alpn_protocols.clear();
                assert_eq!(certificate.chain, chain);
                assert_eq!(certificate.key.secret_der(), key);
                assert!(!selected.alpn.is_empty());
                Ok(())
            },
        ))
        .unwrap();
    }
}
