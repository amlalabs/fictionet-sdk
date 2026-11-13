//! The shared header must be freed before the adapter refunds its charge.

use super::{alloc, Charged, Costs, Linear};
use crate::budget::{BudgetHandle, BufferBudget};
use crate::sync::Arc;
use core::sync::atomic::{AtomicUsize, Ordering};

struct Room {
    used: AtomicUsize,
    limit: usize,
}
#[repr(align(64))]
struct Relay(Arc<Room>);
struct Refund {
    room: Arc<Room>,
    bytes: usize,
}

impl BufferBudget for Relay {
    fn take(&self, bytes: usize) -> bool {
        let used = self.0.used.load(Ordering::Relaxed);
        if bytes > self.0.limit - used {
            return false;
        }
        self.0.used.store(used + bytes, Ordering::Relaxed);
        true
    }
    fn give_back(&self, bytes: usize) {
        let left = self.0.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(
            alloc::live_now() <= left as i128,
            "payment returned before deallocation"
        );
    }
}
impl Drop for Refund {
    fn drop(&mut self) {
        Relay(self.room.clone()).give_back(self.bytes);
    }
}

#[test]
fn aligned_adapters_refuse_before_allocation_and_refund_after_the_header() {
    let bytes = BudgetHandle::allocation_bytes::<Relay, Refund>().unwrap();
    for limit in [0, bytes - 1, bytes] {
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            limit,
        });
        let mut costs = Costs::new("aligned adapter lifetime");
        costs.step(
            0,
            0,
            Linear {
                num: 0,
                den: 1,
                fixed: 0,
            },
            || {
                let handle = BudgetHandle::new(|bytes| {
                    let relay = Relay(room.clone());
                    if !relay.take(bytes) {
                        return Err(crate::Error::BudgetExhausted);
                    }
                    Ok((
                        relay,
                        Refund {
                            room: room.clone(),
                            bytes,
                        },
                    ))
                });
                assert_eq!(handle.is_ok(), limit == bytes);
                let charged = room.used.load(Ordering::Relaxed);
                if let Ok(handle) = handle {
                    let last = handle.clone();
                    drop(handle);
                    assert_eq!(room.used.load(Ordering::Relaxed), bytes);
                    drop(last);
                }
                assert_eq!(room.used.load(Ordering::Relaxed), 0);
                Charged::new((), charged)
            },
        );
        assert_eq!(costs.live(), 0);
        costs.print();
    }
}

#[test]
fn connection_retirement_keeps_a_retained_adapter_paid() {
    let bytes = BudgetHandle::allocation_bytes::<Relay, Refund>().unwrap();
    let room = Arc::new(Room {
        used: AtomicUsize::new(0),
        limit: bytes + crate::budget::SERVER_STATE_BYTES,
    });
    let config = crate::budget::tests::server_config();
    let mut shared = crate::run_state::test_state();
    let mut costs = Costs::new("connection and retained adapter");
    costs.step(
        0,
        0,
        Linear {
            num: 0,
            den: 1,
            fixed: 0,
        },
        || {
            let handle = BudgetHandle::new(|bytes| {
                let relay = Relay(room.clone());
                assert!(relay.take(bytes));
                Ok((
                    relay,
                    Refund {
                        room: room.clone(),
                        bytes,
                    },
                ))
            })
            .unwrap();
            let server =
                crate::ServerConnection::with_budget(config.clone(), handle.clone(), &mut shared)
                    .unwrap();
            let charged = room.used.load(Ordering::Relaxed);
            drop(server);
            assert_eq!(room.used.load(Ordering::Relaxed), bytes);
            drop(handle);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
            Charged::new((), charged)
        },
    );
    assert_eq!(costs.live(), 0);
    costs.print();
}
