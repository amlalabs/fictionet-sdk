//! Small shapes exercise the production storage owner and its refund order.
//! Runtime replays exercise real protocol enum layouts and transitions.
//! Refunding checks live allocation bytes at the refund itself, so an
//! early release cannot hide behind the final balance.

use core::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::budget::BufferBudget;
use crate::counting::{counted_proof, measure, so_far};
use crate::sync::Arc;

/// The run state's random stream. The states these proofs step draw
/// nothing; any draw is a failure.
#[derive(Debug)]
struct NoRandom;

impl crate::crypto::SecureRandom for NoRandom {
    fn fill(&mut self, _: &mut [u8]) -> Result<(), crate::rand::GetRandomFailed> {
        panic!("the state drew from its run state");
    }

    fn fork(&self) -> alloc::boxed::Box<dyn crate::crypto::SecureRandom> {
        alloc::boxed::Box::new(Self)
    }
}

/// A run state that stores no sessions and whose stream never gives.
fn run_state() -> crate::RunState {
    crate::RunState::new(
        alloc::boxed::Box::new(NoRandom),
        pki_types::UnixTime::since_unix_epoch(core::time::Duration::ZERO),
    )
}

struct Room {
    used: AtomicUsize,
    limit: usize,
}

impl BufferBudget for Room {
    fn take(&self, bytes: usize) -> bool {
        let used = self.used.load(Ordering::Relaxed);
        if bytes > self.limit - used {
            return false;
        }
        self.used.store(used + bytes, Ordering::Relaxed);
        true
    }

    fn give_back(&self, bytes: usize) {
        let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= after);
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn state_admission_and_last_release_cover_the_allocation() {
        type States = Failing;
        let bytes = size_of::<States>();
        let fits: bool = kani::any();
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            limit: if fits { bytes } else { bytes - 1 },
        });
        let account: Account = Some(crate::budget::BudgetHandle::from_shared(room.clone()));
        let ((), cost) = measure(|| {
            let paid = super::StateStorage::<States>::reserve(&account);
            assert_eq!(paid.is_ok(), fits);
            if let Ok(paid) = paid {
                let state = super::StateStorage::new(Failing(kani::any()), paid);
                assert!(so_far().live <= room.used.load(Ordering::Relaxed));
                drop(state);
            }
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= if fits { bytes } else { 0 });
        assert!(cost.requested <= if fits { bytes } else { 0 });
        core::mem::forget((account, room));
    }
}

// This small implementation isolates the generic owner's consuming error
// path. It is not a cryptographic provider or a TLS protocol model.
struct Failing([u8; 8]);

impl State<crate::server::ServerConnectionData> for Failing {
    fn handle(
        self: Box<Self>,
        _cx: &mut Context<'_, crate::server::ServerConnectionData>,
        _msg: Message<'_>,
    ) -> Result<Box<Self>, Error> {
        let _input = self.0;
        Err(Error::HandshakeNotComplete)
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn a_failed_state_dispatch_frees_before_refunding() {
        type States = Failing;
        let bytes = size_of::<States>();
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            limit: bytes,
        });
        let account: Account = Some(crate::budget::BudgetHandle::from_shared(room.clone()));
        let mut common = crate::CommonState::new(crate::Side::Server);
        let mut shared = run_state();
        let mut data = crate::server::ServerConnectionData::default();
        let input: [u8; 1] = kani::any();
        let ((), cost) = measure(|| {
            let paid = super::StateStorage::<States>::reserve(&account).unwrap();
            let state = super::StateStorage::new(Failing(kani::any()), paid);
            let mut cx = Context { shared: &mut shared, common: &mut common, data: &mut data, sendable_plaintext: None };
            let message = Message {
                version: crate::ProtocolVersion::TLSv1_3,
                payload: crate::msgs::message::MessagePayload::ApplicationData(crate::msgs::base::Payload::Borrowed(&input)),
            };
            let result = state.handle(&mut cx, message);
            assert!(matches!(result, Err(Error::HandshakeNotComplete)));
            // This variant owns no heap; skipping its drop glue keeps CBMC
            // from unwinding the error's other variants.
            core::mem::forget(result);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= bytes);
        assert!(cost.requested <= bytes);
        core::mem::forget((account, room, common, data));
    }
}

mod transitions {
    use crate::common_state::{Context, Transition};
    use crate::msgs::base::Payload;
    use crate::msgs::message::{Message, MessagePayload};
    use crate::Error;

    #[derive(fictionet_buf::Fork)]
    pub(crate) struct Start;
    pub(crate) struct Borrowing<'a>(&'a [u8]);
    #[derive(fictionet_buf::Fork)]
    pub(crate) struct Done(u8);

    /// A state that borrows the message it was made from: the fork borrows
    /// the same bytes, which neither writes.
    impl<'a> fictionet_buf::Fork for Borrowing<'a> {
        fn fork(&self) -> Self {
            Borrowing(self.0)
        }
    }

    crate::conn::state::protocol_states! {
        u8;
        Start(Start),
        Borrowing(Borrowing<'a>),
        Done(Done),
    }

    impl Transition<u8> for Start {
        type Next<'a> = NextState<'a>;

        fn handle<'m>(
            self,
            _cx: &mut Context<'_, u8>,
            message: Message<'m>,
        ) -> Result<NextState<'m>, Error>
        where
            Self: 'm,
        {
            match message.payload {
                MessagePayload::ApplicationData(Payload::Borrowed(bytes)) => {
                    Ok(Borrowing(bytes).into())
                }
                _ => Err(Error::HandshakeNotComplete),
            }
        }

        fn into_owned(self) -> NextState<'static> {
            self.into()
        }
    }

    impl Transition<u8> for Borrowing<'_> {
        type Next<'a> = NextState<'a>;

        fn handle<'m>(
            self,
            _cx: &mut Context<'_, u8>,
            _message: Message<'m>,
        ) -> Result<NextState<'m>, Error>
        where
            Self: 'm,
        {
            Ok(self.into())
        }

        fn into_owned(self) -> NextState<'static> {
            Done(self.0[0]).into()
        }
    }

    impl Transition<u8> for Done {
        type Next<'a> = NextState<'a>;

        fn handle<'m>(
            self,
            cx: &mut Context<'_, u8>,
            _message: Message<'m>,
        ) -> Result<NextState<'m>, Error>
        where
            Self: 'm,
        {
            *cx.data = self.0;
            Ok(self.into())
        }

        fn into_owned(self) -> NextState<'static> {
            self.into()
        }
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn generated_dispatch_reuses_storage_and_keeps_payment() {
        type States = transitions::NextState<'static>;
        let bytes = transitions::STATE_BYTES;
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: bytes });
        let account = Some(crate::budget::BudgetHandle::from_shared(room.clone()));
        let mut common = crate::CommonState::new(crate::Side::Server);
        let mut shared = run_state();
        let mut data = 0;
        let input: [u8; 1] = kani::any();
        let ((), cost) = measure(|| {
            let paid = super::StateStorage::<States>::reserve(&account).unwrap();
            let state = super::StateStorage::new(States::from(transitions::Start), paid);
            let address = core::ptr::from_ref(&*state.inner).cast::<()>();
            let mut cx = Context { shared: &mut shared, common: &mut common, data: &mut data, sendable_plaintext: None };
            let message = || Message {
                version: crate::ProtocolVersion::TLSv1_3,
                payload: crate::msgs::message::MessagePayload::ApplicationData(crate::msgs::base::Payload::Borrowed(&input)),
            };
            let before = so_far().requested;
            let state = state.handle(&mut cx, message()).unwrap();
            assert_eq!(so_far().requested, before);
            assert_eq!(core::ptr::from_ref(&*state.inner).cast::<()>(), address);
            assert_eq!(room.used.load(Ordering::Relaxed), bytes);
            let state = state.handle(&mut cx, message()).unwrap();
            assert_eq!(so_far().requested, before);
            assert_eq!(data, input[0]);
            assert_eq!(room.used.load(Ordering::Relaxed), bytes);
            drop(state);
            assert_eq!(so_far().live, 0);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= bytes);
        assert!(cost.requested <= bytes);
        core::mem::forget((account, room, common));
    }
}
