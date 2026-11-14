//! Tickets on both ends of real connections. A server makes and opens
//! them in storage its connection pays for. A client's session store
//! keeps them paid from its own budget, never from the connection that
//! received them.

use ::alloc::boxed::Box;
use ::alloc::vec;
use ::alloc::vec::Vec;
use core::sync::atomic::{AtomicBool, AtomicI64, Ordering};

use pki_types::{CertificateDer, DnsName, ServerName, UnixTime};

use super::alloc::{self, Owner};
use super::cost::{Costs, Linear};
use super::keep::{key, AnyClient, Checked, STEP};
use crate::budget::testing::Limit;
use crate::budget::tests::{server_chain, TrustAnything};
use crate::budget::ticket::{self, Issue, Lookup};
use crate::budget::{BudgetHandle, BufferBudget};
use crate::client::{ClientSessionMemoryCache, ClientSessionStore};
use crate::crypto::ring::{default_provider, Ticketer};
use crate::enums::{CipherSuite, ProtocolVersion};
use crate::msgs::codec::Codec;
use crate::msgs::enums::NamedGroup;
use crate::msgs::persist::ServerSessionValue;
use crate::server::{NoServerSessionStorage, ServerSessionSlots};
use crate::sync::Arc;
use crate::{
    ClientConfig, ClientConnection, HandshakeKind, ServerConfig, ServerConnection,
    SupportedProtocolVersion,
};

fn name() -> ServerName<'static> {
    ServerName::try_from("testserver.com").unwrap()
}

/// Runs a handshake between a new client on `client_budget` and a new
/// server, each endpoint's calls through its own `step`, and returns both.
fn connect(
    client_config: &Arc<ClientConfig>,
    client_budget: Option<BudgetHandle>,
    client_step: &mut dyn FnMut(&mut dyn FnMut()),
    server_config: &Arc<ServerConfig>,
    server_budget: BudgetHandle,
    resumption_data: &[u8],
    server_step: &mut dyn FnMut(usize, &mut dyn FnMut()),
    shared: &mut crate::RunState,
) -> (ClientConnection, ServerConnection) {
    let mut client = None;
    client_step(&mut || {
        client = Some(match client_budget.clone() {
            Some(budget) => {
                ClientConnection::with_budget(client_config.clone(), name(), budget, shared)
            }
            None => ClientConnection::new(client_config.clone(), name(), shared),
        });
    });
    let mut client = client.unwrap().unwrap();
    let mut server = None;
    server_step(0, &mut || {
        let mut made =
            ServerConnection::with_budget(server_config.clone(), server_budget.clone(), shared)
                .unwrap();
        // The application's own data, as large as it sets it.
        alloc::unmeasured(|| made.set_resumption_data(resumption_data));
        server = Some(made);
    });
    let mut server = server.unwrap();
    // Made here, with room for every flight, so no step grows it.
    let mut wire = alloc::unmeasured(|| Vec::with_capacity(1 << 20));
    for _ in 0..16 {
        wire.clear();
        client_step(&mut || {
            while client.wants_write() {
                client.write_tls(&mut wire).unwrap();
            }
        });
        server_step(wire.len(), &mut || {
            let mut rest = &wire[..];
            while !rest.is_empty() {
                assert!(server.read_tls(&mut rest).unwrap() > 0);
                server.process_new_packets(shared).unwrap();
            }
        });
        wire.clear();
        server_step(0, &mut || {
            while server.wants_write() {
                server.write_tls(&mut wire).unwrap();
            }
        });
        client_step(&mut || {
            let mut rest = &wire[..];
            while !rest.is_empty() {
                assert!(client.read_tls(&mut rest).unwrap() > 0);
                client.process_new_packets(shared).unwrap();
            }
        });
        if !client.is_handshaking()
            && !server.is_handshaking()
            && !client.wants_write()
            && !server.wants_write()
        {
            break;
        }
    }
    assert!(!client.is_handshaking() && !server.is_handshaking());
    alloc::unmeasured(|| drop(wire));
    (client, server)
}

// --- A client's store owns what it keeps ---

/// A budget for a server these replays do not count.
fn unmeasured_server() -> BudgetHandle {
    alloc::unmeasured(|| BudgetHandle::from_shared(Limit::new(usize::MAX)))
}

/// A client's two payers: its connection's budget and its session store's.
/// At every charge and refund, what the client's steps hold is paid by the
/// two together; once the connection is gone, by the store alone, and the
/// connection's budget is back to nothing.
struct Payers {
    connection: Arc<Limit>,
    store: Arc<Limit>,
    /// What the client's steps held when the running one began.
    before: AtomicI64,
    measuring: AtomicBool,
    connection_gone: AtomicBool,
}

impl Payers {
    fn new(store_limit: usize) -> Arc<Self> {
        Arc::new(Self {
            connection: Limit::new(1 << 30),
            store: Limit::new(store_limit),
            before: AtomicI64::new(0),
            measuring: AtomicBool::new(false),
            connection_gone: AtomicBool::new(false),
        })
    }

    /// What the client's steps hold now.
    fn live(&self) -> i64 {
        let now = match self.measuring.load(Ordering::Relaxed) {
            true => alloc::live_now() as i64,
            false => 0,
        };
        self.before.load(Ordering::Relaxed) + now
    }

    fn check(&self, when: &str) {
        let gone = self.connection_gone.load(Ordering::Relaxed);
        if gone {
            assert_eq!(
                self.connection.used(),
                0,
                "the connection is charged {when}"
            );
        }
        let paid = self.store.used() + if gone { 0 } else { self.connection.used() };
        let live = self.live();
        assert!(live <= paid as i64, "{live} bytes live {when}, {paid} paid");
    }

    /// Runs one of the client's calls, counting what it allocates as the
    /// client's.
    fn step<T>(&self, owner: Owner, f: impl FnOnce() -> T) -> T {
        let (value, _, live) = alloc::measuring_as(owner, || {
            self.measuring.store(true, Ordering::Relaxed);
            let value = f();
            self.check("at the end of a step");
            self.measuring.store(false, Ordering::Relaxed);
            value
        });
        self.before
            .fetch_add(i64::try_from(live).unwrap(), Ordering::Relaxed);
        value
    }

    /// The connection is gone: from now on the store alone pays for what
    /// the client holds, exactly.
    fn connection_gone(&self) {
        self.connection_gone.store(true, Ordering::Relaxed);
        self.check("once the connection is gone");
        assert_eq!(
            self.live(),
            self.store.used() as i64,
            "the store holds what it paid for"
        );
    }

    /// A handle on one of the payers, made outside the client's steps.
    fn handle(self: &Arc<Self>, store: bool) -> BudgetHandle {
        alloc::unmeasured(|| {
            BudgetHandle::from_shared(Arc::new(Payer {
                payers: self.clone(),
                store,
            }))
        })
    }
}

/// One of [`Payers`].
struct Payer {
    payers: Arc<Payers>,
    store: bool,
}

impl Payer {
    fn limit(&self) -> &Limit {
        match self.store {
            true => &self.payers.store,
            false => &self.payers.connection,
        }
    }
}

impl BufferBudget for Payer {
    fn take(&self, bytes: usize) -> bool {
        self.payers.check("before a charge");
        self.limit().take(bytes)
    }

    fn give_back(&self, bytes: usize) {
        self.limit().give_back(bytes);
        self.payers.check("after a refund");
    }
}

/// A client storing sessions in `store` and a server that sends tickets,
/// one in TLS 1.3, both trusting one another.
fn client_and_server(
    version: &'static SupportedProtocolVersion,
    store: Box<dyn ClientSessionStore>,
) -> (Arc<ClientConfig>, Arc<ServerConfig>, crate::RunState) {
    alloc::unmeasured(|| {
        let mut shared = crate::run_state::test_state();
        let mut server = ServerConfig::builder_with_provider(Arc::new(default_provider()))
            .with_protocol_versions(&[version])
            .unwrap()
            .with_no_client_auth()
            .with_single_cert(server_chain(), key())
            .unwrap();
        shared.ticketer = Ticketer::new(shared.random.as_mut(), shared.now).unwrap();
        server.send_tls13_tickets = 1;
        let client = ClientConfig::builder_with_provider(Arc::new(default_provider()))
            .with_protocol_versions(&[version])
            .unwrap()
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(TrustAnything::default()))
            .with_no_client_auth();
        shared.client_sessions = store;
        (Arc::new(client), Arc::new(server), shared)
    })
}

/// A client connects, then resumes, each connection on its own budget and
/// its session store on a third. Once each connection is gone its budget
/// is back to nothing, and what the client still holds, the store's
/// tickets and their copies of the server's chain, is exactly what the
/// store paid for. A resumed connection's chain is the store's, shared
/// with the tickets it receives.
#[test]
fn a_kept_ticket_never_holds_its_connection_charged() {
    for version in [&crate::version::TLS12, &crate::version::TLS13] {
        let payers = Payers::new(1 << 30);
        let owner = Owner::new();
        let store = payers.step(owner, || {
            ClientSessionMemoryCache::with_budget(16, payers.handle(true)).unwrap()
        });
        let store = alloc::unmeasured(|| Box::new(store));
        let (client_config, server_config, mut shared) = client_and_server(version, store);
        for kind in [HandshakeKind::Full, HandshakeKind::Resumed] {
            payers.connection_gone.store(false, Ordering::Relaxed);
            let (client, server) = connect(
                &client_config,
                Some(payers.handle(false)),
                &mut |f| payers.step(owner, f),
                &server_config,
                unmeasured_server(),
                &[],
                &mut |_, f| alloc::unmeasured(f),
                &mut shared,
            );
            assert_eq!(client.handshake_kind(), Some(kind), "{version:?}");
            alloc::unmeasured(|| drop(server));
            payers.step(owner, || drop(client));
            payers.connection_gone();
            assert!(
                payers.store.used() > 0,
                "{version:?}: the store keeps a session"
            );
        }
        payers.step(owner, || {
            drop(client_config);
            drop(shared);
            drop(server_config);
        });
        assert_eq!(payers.store.used(), 0);
        assert_eq!(payers.live(), 0);
    }
}

/// The session a store keeps is charged to it, at exactly what it takes:
/// with a byte less room than one full handshake leaves charged, the store
/// keeps no session and the connection goes on; with that room, it keeps
/// it.
#[test]
fn a_store_keeps_a_session_only_with_room_for_it() {
    for version in [&crate::version::TLS12, &crate::version::TLS13] {
        let kept = |limit: usize| {
            let payers = Payers::new(limit);
            let owner = Owner::new();
            let store = payers.step(owner, || {
                ClientSessionMemoryCache::with_budget(1, payers.handle(true)).unwrap()
            });
            let store = alloc::unmeasured(|| Box::new(store));
            let (client_config, server_config, mut shared) = client_and_server(version, store);
            let (client, server) = connect(
                &client_config,
                Some(payers.handle(false)),
                &mut |f| payers.step(owner, f),
                &server_config,
                unmeasured_server(),
                &[],
                &mut |_, f| alloc::unmeasured(f),
                &mut shared,
            );
            alloc::unmeasured(|| drop(server));
            payers.step(owner, || drop(client));
            payers.connection_gone();
            let used = payers.store.used();
            let found = payers.step(owner, || match version.version {
                ProtocolVersion::TLSv1_3 => {
                    shared.client_sessions.take_tls13_ticket(&name()).is_some()
                }
                _ => shared.client_sessions.tls12_session(&name()).is_some(),
            });
            payers.step(owner, || drop((client_config, shared, server_config)));
            assert_eq!(payers.live(), 0);
            (found, used)
        };
        let (found, used) = kept(1 << 30);
        assert!(found, "{version:?}");
        assert_eq!(kept(used), (true, used), "{version:?}");
        let (found, _) = kept(used - 1);
        assert!(!found, "{version:?}: a byte short, the session is not kept");
    }
}

// --- A server's tickets are paid by its connection ---

/// A client's certificate larger than a handshake message's own room, so
/// a session carrying the client's chain encodes into a large ticket.
fn client_chain() -> Vec<CertificateDer<'static>> {
    let mut chain = server_chain();
    chain.push(CertificateDer::from(vec![0; 20_000]));
    chain
}

/// A server that makes tickets with `issue` ("seal": a ticketer, the
/// client's chain inside each; "store": a store of slots), and a client
/// that resumes with them.
fn sealing_or_storing(
    version: &'static SupportedProtocolVersion,
    seal: bool,
) -> (Arc<ClientConfig>, Arc<ServerConfig>, crate::RunState) {
    alloc::unmeasured(|| {
        let mut shared = crate::run_state::test_state();
        let schemes = default_provider()
            .signature_verification_algorithms
            .supported_schemes();
        let server = ServerConfig::builder_with_provider(Arc::new(default_provider()))
            .with_protocol_versions(&[version])
            .unwrap();
        let mut server = match seal {
            true => server.with_client_cert_verifier(Arc::new(AnyClient(schemes))),
            false => server.with_no_client_auth(),
        }
        .with_single_cert(server_chain(), key())
        .unwrap();
        match seal {
            true => {
                shared.ticketer = Ticketer::new(shared.random.as_mut(), shared.now).unwrap();
                shared.server_sessions = Box::new(NoServerSessionStorage {});
            }
            false => {
                shared.server_sessions = Box::new(
                    ServerSessionSlots::with_budget(
                        4,
                        BudgetHandle::from_shared(Limit::new(usize::MAX)),
                    )
                    .unwrap(),
                );
            }
        }
        server.send_tls13_tickets = 2;
        let client = ClientConfig::builder_with_provider(Arc::new(default_provider()))
            .with_protocol_versions(&[version])
            .unwrap()
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(TrustAnything::default()));
        let client = match seal {
            true => client.with_client_auth_cert(client_chain(), key()).unwrap(),
            false => client.with_no_client_auth(),
        };
        (Arc::new(client), Arc::new(server), shared)
    })
}

/// A server makes tickets, sealed with the client's chain inside or kept
/// in its store, and resumes with them, every step on a budget that
/// checks, at every charge and refund, that what the server holds is paid:
/// the encoding, the ticket and its nonce as it makes one; the plaintext,
/// the client's chain and the application data as it opens one.
#[test]
fn a_server_makes_and_opens_tickets_in_paid_storage() {
    for version in [&crate::version::TLS12, &crate::version::TLS13] {
        for seal in [true, false] {
            // A slot keeps a session of at most a kilobyte.
            let data = vec![7u8; if seal { 3000 } else { 300 }];
            let (client_config, server_config, mut shared) = sealing_or_storing(version, seal);
            // The step that makes tickets copies the session they hold,
            // kept from earlier steps, four times a ticket: its encoding,
            // the sealed ticket, the message around it and the records it
            // is cut into. A session is at most its chain, its data and a
            // kilobyte of names, secret and fields.
            let session = match seal {
                true => client_chain().iter().map(|cert| cert.as_ref().len()).sum(),
                false => 0,
            } + data.len()
                + 1024;
            let step = Linear {
                fixed: STEP.fixed + 2 * 4 * session,
                ..STEP
            };
            for kind in [HandshakeKind::Full, HandshakeKind::Resumed] {
                let budget = Checked::new(1 << 30);
                let mut costs = Costs::new(::alloc::format!(
                    "{version:?} {} {kind:?}, server",
                    if seal { "sealed" } else { "stored" }
                ));
                let (client, server) = connect(
                    &client_config,
                    None,
                    &mut |f| alloc::unmeasured(f),
                    &server_config,
                    BudgetHandle::from_shared(budget.clone()),
                    &data,
                    &mut |input, f| budget.step(&mut costs, input, step, f),
                    &mut shared,
                );
                assert_eq!(server.handshake_kind(), Some(kind), "{version:?} {seal}");
                if kind == HandshakeKind::Resumed {
                    // TLS 1.2 resumption carries no application data.
                    let data = (version == &crate::version::TLS13).then_some(&data[..]);
                    assert_eq!(server.received_resumption_data(), data);
                    let chain = server.peer_certificates().map(<[_]>::len);
                    assert_eq!(chain, seal.then_some(3), "the resumed client's chain");
                }
                costs.print();
                alloc::unmeasured(|| drop(client));
                budget.step(&mut costs, 0, step, || drop(server));
                assert_eq!(budget.room.used(), 0);
            }
        }
    }
}

/// A session with `chain`, as a server encodes it.
fn session<'a>(
    name: &'a DnsName<'a>,
    chain: Option<&'a [CertificateDer<'a>]>,
    data: &'a [u8],
) -> ServerSessionValue<'a> {
    ServerSessionValue::new(
        Some(name.clone()),
        ProtocolVersion::TLSv1_3,
        CipherSuite::TLS13_AES_128_GCM_SHA256,
        &[0xa5; 48],
        chain,
        Some(b"h2"),
        data,
        UnixTime::since_unix_epoch(core::time::Duration::from_secs(1)),
        5,
    )
}

/// A ticket is made in exactly its room, the nonce, the encoding and the
/// ticket all live at once: a byte short, nothing is made; with the room,
/// the ticket is made and the room is used to its last byte. Opening it
/// takes the ticket's length for a ticketer and the store's largest value
/// for a store: a byte short, nothing is opened and a stored session stays.
#[test]
fn a_ticket_takes_exactly_its_room() {
    let name = DnsName::try_from("testserver.com").unwrap();
    let chain = client_chain();
    let mut shared = crate::run_state::test_state();
    let mut ticketer = Ticketer::new(shared.random.as_mut(), shared.now).unwrap();
    let mut slots =
        ServerSessionSlots::with_budget(4, BudgetHandle::from_shared(Limit::new(1 << 20))).unwrap();
    for seal in [true, false] {
        let chain = seal.then_some(&chain[..]);
        let session = session(&name, chain, b"data");
        let nonce = [9; ticket::TICKET_NONCE];
        let room = ticket::ticket_room(
            &if seal {
                Issue::Seal(ticketer.as_mut())
            } else {
                Issue::Store(&mut slots)
            },
            nonce.len(),
            session.encoded_len(),
        )
        .unwrap();
        let budget = Checked::new(room - 1);
        let mut costs = Costs::new("a ticket in its room");
        let account = Some(BudgetHandle::from_shared(budget.clone()));
        budget.step(&mut costs, 0, STEP, || {
            let made = ticket::make_ticket(
                &account,
                &session,
                if seal {
                    Issue::Seal(ticketer.as_mut())
                } else {
                    Issue::Store(&mut slots)
                },
                &nonce,
                shared.random.as_mut(),
                shared.now,
            )
            .unwrap();
            assert!(made.is_none(), "a byte short, no ticket");
        });
        assert_eq!((budget.room.used(), budget.room.most()), (0, 0));

        budget.room.set_limit(room);
        let made = budget.step(&mut costs, 0, STEP, || {
            ticket::make_ticket(
                &account,
                &session,
                if seal {
                    Issue::Seal(ticketer.as_mut())
                } else {
                    Issue::Store(&mut slots)
                },
                &nonce,
                shared.random.as_mut(),
                shared.now,
            )
            .unwrap()
            .unwrap()
        });
        assert_eq!(
            budget.room.most(),
            room,
            "the room is used to its last byte"
        );
        assert_eq!(&made.nonce[..], &nonce[..]);
        let ticket = alloc::unmeasured(|| made.ticket.to_vec());
        budget.step(&mut costs, 0, STEP, || drop(made));
        assert_eq!(budget.room.used(), 0);

        let most = if seal {
            ticket.len()
        } else {
            crate::server::StoresServerSessions::most_value(&slots)
        };
        budget.room.set_limit(most - 1);
        budget.step(&mut costs, 0, STEP, || {
            assert!(ticket::open_ticket(
                &account,
                &ticket,
                if seal {
                    Lookup::Unseal(ticketer.as_mut())
                } else {
                    Lookup::Take(&mut slots)
                },
                shared.random.as_mut(),
                shared.now
            )
            .is_none());
        });
        assert_eq!(budget.room.used(), 0);
        if !seal {
            let kept =
                alloc::unmeasured(|| crate::server::StoresServerSessions::get(&slots, &ticket));
            assert!(kept.is_some(), "a refused take leaves the session");
        }
        budget.room.set_limit(most);
        budget.step(&mut costs, 0, STEP, || {
            let plain = ticket::open_ticket(
                &account,
                &ticket,
                if seal {
                    Lookup::Unseal(ticketer.as_mut())
                } else {
                    Lookup::Take(&mut slots)
                },
                shared.random.as_mut(),
                shared.now,
            )
            .unwrap();
            let opened = ServerSessionValue::read_bytes(&plain).unwrap();
            assert_eq!(opened.sni.as_ref(), Some(&name));
            // The check's own copies are not the open's.
            alloc::unmeasured(|| {
                let opened_chain = opened
                    .client_cert_chain
                    .map(|chain| chain.certs().map(<[u8]>::len).collect::<Vec<_>>());
                let chain =
                    chain.map(|chain| chain.iter().map(|cert| cert.as_ref().len()).collect());
                assert_eq!(opened_chain, chain);
                assert_eq!(session.get_encoding(), opened.get_encoding());
            });
        });
        assert_eq!(budget.room.used(), 0);
        costs.print();
    }
}

/// A cache with room for one server, on a budget of exactly that room,
/// checked at every charge and refund: a second server replaces the first
/// within it, so the first is freed, and its payment returned, before the
/// second is paid for.
#[test]
fn a_cache_replaces_a_server_within_one_servers_room() {
    let first = ServerName::try_from("first.example.com").unwrap();
    let second = ServerName::try_from("other.example.com").unwrap();
    let kept = |limit: usize| {
        let budget = Checked::new(limit);
        let mut costs = Costs::new("one server's room");
        let mut cache = budget.step(&mut costs, 0, STEP, || {
            ClientSessionMemoryCache::with_budget(1, BudgetHandle::from_shared(budget.clone()))
                .unwrap()
        });
        budget.step(&mut costs, 0, STEP, || {
            cache.set_kx_hint(&first, NamedGroup::X25519);
        });
        let used = budget.room.used();
        budget.step(&mut costs, 0, STEP, || {
            cache.set_kx_hint(&second, NamedGroup::secp256r1);
            assert_eq!(cache.kx_hint(&first), None);
        });
        let found = cache.kx_hint(&second).is_some();
        budget.step(&mut costs, 0, STEP, || drop(cache));
        assert_eq!(budget.room.used(), 0);
        (found, used)
    };
    // Both names are as long: one server's room is what the first took.
    let (found, room) = kept(1 << 20);
    assert!(found);
    assert_eq!(kept(room), (true, room));
    assert!(!kept(room - 1).0, "a byte short, no server is kept");
}
