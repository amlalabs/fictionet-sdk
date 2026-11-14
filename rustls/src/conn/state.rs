//! A protocol's state allocation is made once, before starting it. The
//! state enum moves through stack values during dispatch and is written
//! back into the same box. Its payment follows it into the kernel API.
//!
//! Each side's state is its own enum of the states it can be in,
//! `NextState`, stored as that enum. It is a closed set, so a connection's
//! state forks as a plain value does.

use alloc::boxed::Box;
use core::ops::{Deref, DerefMut};

use fictionet_buf::Fork;

use crate::budget::{Account, Paid};
use crate::common_state::{Context, State};
use crate::conn::sealed::Side;
use crate::msgs::message::Message;
use crate::Error;

pub(crate) struct StateStorage<T: ?Sized> {
    inner: Box<T>,
    paid: Paid,
}

/// A side's state, in the box its connection paid for.
pub(crate) type StateBox<Data> = StateStorage<<Data as Side>::State>;
pub(crate) type KernelBox = StateStorage<dyn super::kernel::KernelState>;

impl<T> StateStorage<T> {
    #[cfg(test)]
    pub(crate) fn held(&self) -> usize {
        size_of::<T>()
    }

    /// Pays for the box before the state is made.
    pub(crate) fn reserve(account: &Account) -> Result<Paid, Error> {
        let mut paid = Paid::open(account);
        if !paid.grow_by(size_of::<T>()) {
            return Err(Error::BudgetExhausted);
        }
        Ok(paid)
    }

    pub(crate) fn new(value: T, paid: Paid) -> Self {
        assert!(paid.covers(size_of::<T>()));
        Self {
            inner: Box::new(value),
            paid,
        }
    }

    pub(crate) fn handle<Data>(
        self,
        cx: &mut Context<'_, Data>,
        msg: Message<'_>,
    ) -> Result<Self, Error>
    where
        T: State<Data>,
    {
        let Self { inner, paid } = self;
        // The payment stays outside the consuming call, including its
        // error path. The old box is freed before this local can drop.
        let inner = inner.handle(cx, msg)?;
        Ok(Self { inner, paid })
    }

    pub(crate) fn into_external_state<Data>(self) -> Result<KernelBox, Error>
    where
        T: State<Data>,
    {
        let Self { inner, paid } = self;
        let inner = inner.into_external_state()?;
        Ok(StateStorage { inner, paid })
    }
}

/// A fork of the state is a box of its own holding a fork of the state.
/// The fork's payment is a fork of the original's (see [`Paid`]).
impl<T: Fork> Fork for StateStorage<T> {
    fn fork(&self) -> Self {
        Self {
            inner: self.inner.fork(),
            paid: self.paid.fork(),
        }
    }
}

impl<T: ?Sized> Deref for StateStorage<T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<T: ?Sized> DerefMut for StateStorage<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

/// Defines the typed alternatives and their dispatch without allocating
/// for a successor or an ownership conversion.
macro_rules! protocol_states {
    ($data:ty; $( $(#[$attr:meta])* $variant:ident($state:ty), )*) => {
        #[derive(fictionet_buf::Fork)]
        pub(crate) enum NextState<'a> {
            Empty(core::marker::PhantomData<&'a ()>),
            $( $(#[$attr])* $variant($state), )*
        }

        pub(crate) const STATE_BYTES: usize = core::mem::size_of::<NextState<'static>>();

        impl Default for NextState<'_> {
            fn default() -> Self { Self::Empty(core::marker::PhantomData) }
        }

        $(
            $(#[$attr])*
            impl<'a> From<$state> for NextState<'a> {
                fn from(state: $state) -> Self { Self::$variant(state) }
            }
        )*

        impl NextState<'_> {
            pub(super) fn handle<'m>(self, cx: &mut crate::common_state::Context<'_, $data>, message: crate::msgs::message::Message<'m>) -> Result<NextState<'m>, crate::Error>
            where Self: 'm {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => Err(crate::Error::HandshakeNotComplete),
                    $( $(#[$attr])* Self::$variant(state) => state.handle(cx, message), )*
                }
            }

            pub(super) fn into_owned(self) -> NextState<'static> {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => NextState::default(),
                    $( $(#[$attr])* Self::$variant(state) => state.into_owned(), )*
                }
            }

            fn admit(&mut self, common: &crate::common_state::CommonState, len: usize) -> bool {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => true,
                    $( $(#[$attr])* Self::$variant(state) => state.admit(common, len), )*
                }
            }

            fn kernel(&mut self) -> Option<&mut dyn crate::conn::kernel::KernelState> {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => None,
                    $( $(#[$attr])* Self::$variant(state) => state.kernel(), )*
                }
            }
        }

        impl crate::common_state::State<$data> for NextState<'static> {
            fn crypto_room(&self) -> Result<crate::common_state::CryptoRequirements, crate::Error> {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => Ok(0.into()),
                    $( $(#[$attr])* Self::$variant(state) => state.crypto_room(), )*
                }
            }

            fn admit(&mut self, common: &crate::common_state::CommonState, len: usize) -> bool {
                NextState::admit(self, common, len)
            }

            fn handle(mut self: alloc::boxed::Box<Self>, cx: &mut crate::common_state::Context<'_, $data>, message: crate::msgs::message::Message<'_>) -> Result<alloc::boxed::Box<Self>, crate::Error> {
                let previous = core::mem::take(&mut *self);
                *self = previous.handle(cx, message)?.into_owned();
                Ok(self)
            }

            fn export_keying_material(&self, output: &mut [u8], label: &[u8], context: Option<&[u8]>) -> Result<(), crate::Error> {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => Err(crate::Error::HandshakeNotComplete),
                    $( $(#[$attr])* Self::$variant(state) => state.export_keying_material(output, label, context), )*
                }
            }

            fn extract_secrets(&self) -> Result<crate::suites::PartiallyExtractedSecrets, crate::Error> {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => Err(crate::Error::HandshakeNotComplete),
                    $( $(#[$attr])* Self::$variant(state) => state.extract_secrets(), )*
                }
            }

            fn send_key_update_request(&mut self, common: &mut crate::CommonState) -> Result<(), crate::Error> {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => Err(crate::Error::HandshakeNotComplete),
                    $( $(#[$attr])* Self::$variant(state) => state.send_key_update_request(common), )*
                }
            }

            fn handle_decrypt_error(&self, shared: &mut crate::RunState) {
                use crate::common_state::Transition;
                match self {
                    Self::Empty(..) => (),
                    $( $(#[$attr])* Self::$variant(state) => state.handle_decrypt_error(shared), )*
                }
            }

            fn into_external_state(mut self: alloc::boxed::Box<Self>) -> Result<alloc::boxed::Box<dyn crate::conn::kernel::KernelState>, crate::Error> {
                if self.kernel().is_none() {
                    return Err(crate::Error::HandshakeNotComplete);
                }
                Ok(self)
            }
        }

        impl crate::conn::kernel::KernelState for NextState<'static> {
            fn update_secrets(&mut self, direction: crate::conn::kernel::Direction) -> Result<crate::ConnectionTrafficSecrets, crate::Error> {
                self.kernel().ok_or(crate::Error::HandshakeNotComplete)?.update_secrets(direction)
            }

            fn handle_new_session_ticket(&mut self, cx: &mut crate::conn::kernel::KernelContext<'_>, message: &crate::msgs::handshake::NewSessionTicketPayloadTls13) -> Result<(), crate::Error> {
                self.kernel().ok_or(crate::Error::HandshakeNotComplete)?.handle_new_session_ticket(cx, message)
            }
        }
    };
}

pub(crate) use protocol_states;

#[cfg(kani)]
#[path = "../../../verification/tls/kani/state.rs"]
mod proofs;

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::testing::Limit;
    use crate::budget::tests::{
        client, from_client, server_config, to_client, to_server, TrustAnything,
    };
    use crate::{ServerConnection, Side};

    const NO_REQUESTS: Linear = Linear {
        num: 0,
        den: 1,
        fixed: 0,
    };

    #[test]
    fn state_construction_reaches_the_exact_bound_and_refuses_one_short() {
        let mut shared = crate::run_state::test_state();
        let config = server_config();
        for limit in [
            0,
            crate::budget::SERVER_STATE_BYTES - 1,
            crate::budget::SERVER_STATE_BYTES,
        ] {
            let room = Limit::new(limit);
            let mut costs = Costs::new("server state admission");
            let server = costs.step(0, 0, NO_REQUESTS, || {
                let server = ServerConnection::with_budget(
                    config.clone(),
                    crate::budget::BudgetHandle::from_shared(room.clone()),
                    &mut shared,
                );
                assert_eq!(server.is_ok(), limit == crate::budget::SERVER_STATE_BYTES);
                if let Ok(server) = &server {
                    assert_eq!(server.state_held(), crate::budget::SERVER_STATE_BYTES);
                    assert_eq!(room.used(), server.state_held());
                } else {
                    assert_eq!(room.used(), 0);
                }
                Charged::new(server, room.used())
            });
            costs.step(0, room.used(), NO_REQUESTS, || {
                drop(server);
                Charged::new((), 0)
            });
            assert_eq!(room.used(), 0);
            assert_eq!(costs.live(), 0);
            costs.print();
        }
    }

    #[test]
    fn unbuffered_server_admission_reaches_the_exact_bound_and_refuses_one_short() {
        let mut shared = crate::run_state::test_state();
        let config = server_config();
        for limit in [
            0,
            crate::budget::SERVER_STATE_BYTES - 1,
            crate::budget::SERVER_STATE_BYTES,
        ] {
            let room = Limit::new(limit);
            let mut costs = Costs::new("unbuffered server state admission");
            let server = costs.step(0, 0, NO_REQUESTS, || {
                let server = crate::server::UnbufferedServerConnection::with_budget(
                    config.clone(),
                    crate::budget::BudgetHandle::from_shared(room.clone()),
                    &mut shared,
                );
                let admitted = limit == crate::budget::SERVER_STATE_BYTES;
                assert_eq!(server.is_ok(), admitted);
                assert_eq!(room.used(), if admitted { limit } else { 0 });
                Charged::new(server, room.used())
            });
            costs.step(0, room.used(), NO_REQUESTS, || {
                drop(server);
                Charged::new((), 0)
            });
            assert_eq!(room.used(), 0);
            assert_eq!(costs.live(), 0);
            costs.print();
        }
    }

    #[test]
    fn client_admission_precedes_extensions_and_crypto() {
        let mut shared = crate::run_state::test_state();
        let mut config = crate::ClientConfig::builder_with_provider(crate::sync::Arc::new(
            crate::crypto::ring::default_provider(),
        ))
        .with_safe_default_protocol_versions()
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(crate::sync::Arc::new(TrustAnything::default()))
        .with_no_client_auth();
        config.alpn_protocols = alloc::vec![alloc::vec![7; 255]; 255];
        let config = crate::sync::Arc::new(config);
        for (limit, unbuffered) in [0, crate::budget::CLIENT_STATE_BYTES - 1]
            .into_iter()
            .flat_map(|limit| [(limit, false), (limit, true)])
        {
            let room = Limit::new(limit);
            let mut costs = Costs::new(if unbuffered {
                "unbuffered client constructor refusal"
            } else {
                "client constructor refusal"
            });
            costs.step(0, 0, NO_REQUESTS, || {
                let name = pki_types::ServerName::try_from("testserver.com").unwrap();
                let budget = crate::budget::BudgetHandle::from_shared(room.clone());
                let client = if unbuffered {
                    crate::client::UnbufferedClientConnection::with_budget(
                        config.clone(),
                        name,
                        budget,
                        &mut shared,
                    )
                    .map(drop)
                } else {
                    crate::ClientConnection::with_budget(config.clone(), name, budget, &mut shared)
                        .map(drop)
                };
                assert!(matches!(client, Err(Error::BudgetExhausted)));
                assert_eq!(room.used(), 0);
                Charged::new((), 0)
            });
            costs.print();
        }
    }

    #[test]
    fn state_dispatch_failure_frees_storage_and_payment() {
        let mut shared = crate::run_state::test_state();
        let room = Limit::new(crate::budget::CLIENT_STATE_BYTES);
        let account: Account = Some(crate::budget::BudgetHandle::from_shared(room.clone()));
        let mut costs = Costs::new("client state dispatch failure");
        let state = costs.step(0, 0, NO_REQUESTS, || {
            let paid = StateBox::<crate::client::ClientConnectionData>::reserve(&account).unwrap();
            let state = StateBox::<crate::client::ClientConnectionData>::new(
                crate::client::state::NextState::default(),
                paid,
            );
            Charged::new(state, room.used())
        });
        let mut common = crate::CommonState::new(Side::Client);
        let mut data = crate::client::ClientConnectionData::new();
        costs.step(1, room.used(), NO_REQUESTS, || {
            let mut cx = Context {
                shared: &mut shared,
                common: &mut common,
                data: &mut data,
                sendable_plaintext: None,
            };
            let message = Message {
                version: crate::ProtocolVersion::TLSv1_3,
                payload: crate::msgs::message::MessagePayload::ApplicationData(
                    crate::msgs::base::Payload::Borrowed(&[7]),
                ),
            };
            assert!(matches!(
                state.handle(&mut cx, message),
                Err(Error::HandshakeNotComplete)
            ));
            Charged::new((), 0)
        });
        assert_eq!(room.used(), 0);
        assert_eq!(costs.live(), 0);
        costs.print();
    }

    #[test]
    fn full_and_resumed_handshakes_keep_both_state_allocations_through_kernel_export() {
        let mut shared = crate::run_state::test_state();
        for version in [&crate::version::TLS12, &crate::version::TLS13] {
            let mut config = (*server_config()).clone();
            config.enable_secret_extraction = true;
            let config = crate::sync::Arc::new(config);
            let mut client_config = crate::ClientConfig::builder_with_provider(
                crate::sync::Arc::new(crate::crypto::ring::default_provider()),
            )
            .with_protocol_versions(&[version])
            .unwrap()
            .dangerous()
            .with_custom_certificate_verifier(crate::sync::Arc::new(TrustAnything::default()))
            .with_no_client_auth();
            client_config.enable_secret_extraction = true;
            let client_config = crate::sync::Arc::new(client_config);
            for kind in [crate::HandshakeKind::Full, crate::HandshakeKind::Resumed] {
                let server_room = Limit::new(1 << 20);
                let client_room = Limit::new(1 << 20);
                let (mut server_kernel, mut client_kernel) = {
                    let mut server = ServerConnection::with_budget(
                        config.clone(),
                        crate::budget::BudgetHandle::from_shared(server_room.clone()),
                        &mut shared,
                    )
                    .unwrap();
                    let mut client = crate::ClientConnection::with_budget(
                        client_config.clone(),
                        pki_types::ServerName::try_from("testserver.com").unwrap(),
                        crate::budget::BudgetHandle::from_shared(client_room.clone()),
                        &mut shared,
                    )
                    .unwrap();
                    let server_address =
                        core::ptr::from_ref(&*server.core.state.as_ref().unwrap().inner)
                            .cast::<()>();
                    let client_address =
                        core::ptr::from_ref(&*client.core.state.as_ref().unwrap().inner)
                            .cast::<()>();
                    for _ in 0..8 {
                        let wire = from_client(&mut client);
                        to_server(&mut server, &wire, 1, &mut shared);
                        to_client(&mut server, &mut client, &mut shared);
                        assert_eq!(
                            core::ptr::from_ref(&*server.core.state.as_ref().unwrap().inner)
                                .cast::<()>(),
                            server_address
                        );
                        assert_eq!(
                            core::ptr::from_ref(&*client.core.state.as_ref().unwrap().inner)
                                .cast::<()>(),
                            client_address
                        );
                        if !server.is_handshaking() && !client.is_handshaking() {
                            break;
                        }
                    }
                    assert_eq!(server.handshake_kind(), Some(kind));
                    assert_eq!(client.handshake_kind(), Some(kind));
                    (
                        server
                            .inner
                            .core
                            .dangerous_into_kernel_connection()
                            .unwrap()
                            .1,
                        client
                            .inner
                            .core
                            .dangerous_into_kernel_connection()
                            .unwrap()
                            .1,
                    )
                };
                // The client keeps the server's chain, paid by the
                // connection that received it. A resumed connection shares
                // the copy its ticket holds, paid by the session store.
                let chain = match kind {
                    crate::HandshakeKind::Full => {
                        crate::budget::keep::paid_for(&crate::budget::tests::server_chain())
                    }
                    _ => 0,
                };
                assert_eq!(server_room.used(), crate::budget::SERVER_STATE_BYTES);
                assert_eq!(
                    client_room.used(),
                    crate::budget::CLIENT_STATE_BYTES + chain
                );
                assert_eq!(
                    server_kernel.update_tx_secret().is_ok(),
                    version == &crate::version::TLS13
                );
                assert_eq!(
                    client_kernel.update_rx_secret().is_ok(),
                    version == &crate::version::TLS13
                );
                drop((server_kernel, client_kernel));
                assert_eq!(server_room.used(), 0);
                // The session cache keeps tickets of its own: nothing
                // stays charged to the connection that received them.
                assert_eq!(client_room.used(), 0);
            }
        }
    }

    #[test]
    fn kernel_conversion_failure_releases_the_state() {
        let mut shared = crate::run_state::test_state();
        for missing_version in [false, true] {
            let room = Limit::new(1 << 20);
            let mut config = (*server_config()).clone();
            config.enable_secret_extraction = true;
            {
                let mut server = ServerConnection::with_budget(
                    crate::sync::Arc::new(config),
                    crate::budget::BudgetHandle::from_shared(room.clone()),
                    &mut shared,
                )
                .unwrap();
                let mut client = client(&crate::version::TLS13, &mut shared);
                for _ in 0..8 {
                    let wire = from_client(&mut client);
                    to_server(&mut server, &wire, 1000, &mut shared);
                    to_client(&mut server, &mut client, &mut shared);
                    if !server.is_handshaking() && !client.is_handshaking() {
                        break;
                    }
                }
                assert!(!server.is_handshaking());
                if missing_version {
                    server.core.common_state.negotiated_version = None;
                } else {
                    server.core.common_state.suite = None;
                }
                assert!(matches!(
                    server.inner.core.dangerous_into_kernel_connection(),
                    Err(Error::HandshakeNotComplete)
                ));
            }
            assert_eq!(room.used(), 0);
        }
    }
}
