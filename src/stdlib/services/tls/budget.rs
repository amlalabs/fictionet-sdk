//! rustls's buffers paid from a connection's [`Budget`].
//!
//! The vendored rustls charges a [`BufferBudget`] before any of a
//! connection's buffers grows (see [`rustls::budget`]). A [`TlsBudget`] is
//! one: rustls takes and gives back bytes through the same count every
//! [`Charge`](fictionet::stdlib::layer::Charge) uses, so a refusal wakes the
//! runner when memory frees, as every other refusal does.
//!
//! rustls keeps what it took in state of its own. For a connection, the
//! adapter counts it too, and the layer that holds the connection holds
//! that count ([`Lent`]), so an audit of the layer finds what rustls holds.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use rustls::budget::{BudgetHandle, BufferBudget};

use fictionet::stdlib::layer::{Audit, Budget, Charge, Held};

/// A connection's [`Budget`] as rustls charges it.
pub struct TlsBudget {
    budget: Budget,
    /// What rustls holds through this adapter, for a connection's holder.
    lent: Option<Arc<AtomicUsize>>,
}

/// What rustls holds of a budget through one adapter: what it took and has
/// not given back, and the adapter's own allocation. The holder of the
/// connection keeps it, so an audit of the holder finds those bytes.
///
/// The count is rustls's own, reported back through the adapter: it moves
/// with the budget, so while the holder lives, its audit cannot tell a
/// buffer rustls still uses from one it lost track of and never gives
/// back. Such a buffer shows only once the connection is gone, when its
/// bytes are still counted: in a [`lab`](crate::lab), for a budget made
/// with [`Cx::budgets`](crate::Cx::budgets), the lab's end-of-run check
/// names it.
pub struct Lent {
    budget: Budget,
    bytes: Arc<AtomicUsize>,
    /// Pays for the count's own allocation.
    own: Charge,
}

impl Lent {
    /// What the count allocates: its shared header and the count.
    pub const BYTES: usize = 2 * size_of::<usize>() + size_of::<AtomicUsize>();

    /// The bytes rustls holds through the adapter now.
    pub fn bytes(&self) -> usize {
        self.bytes.load(Ordering::Relaxed)
    }
}

impl Audit for Lent {
    fn audit(&self, held: &mut Held) {
        held.taken(&self.budget, self.bytes());
        self.own.audit(held);
    }
}

/// The charge that pays for the adapter's allocation, counted in what is
/// lent, when it is counted, until the allocation goes with it.
struct Admission {
    charge: Charge,
    lent: Option<Arc<AtomicUsize>>,
}

impl Drop for Admission {
    fn drop(&mut self) {
        if let Some(lent) = &self.lent {
            lent.fetch_sub(self.charge.bytes(), Ordering::Relaxed);
        }
    }
}

/// What one admission made: the handle rustls charges through, the extra
/// room asked for, and the count of what rustls holds, when one was asked
/// for.
struct Admitted {
    handle: BudgetHandle,
    room: Charge,
    lent: Option<Lent>,
}

impl TlsBudget {
    /// `budget`, for rustls state that no audit visits: a store its owner
    /// keeps for the store's life, such as a config's session store, or a
    /// connection outside a world.
    pub fn of(budget: &Budget) -> Result<BudgetHandle, rustls::Error> {
        Self::admit(budget, 0, false).map(|admitted| admitted.handle)
    }

    /// `budget`, for a connection to charge, and the count of what the
    /// connection holds of it, for the connection's holder to keep.
    pub fn counted(budget: &Budget) -> Result<(BudgetHandle, Lent), rustls::Error> {
        Self::with_room(budget, 0).map(|(handle, _, lent)| (handle, lent))
    }

    /// As [`counted`](Self::counted), with another initial reservation
    /// admitted together. A refusal reports their whole need, so giving
    /// back one part cannot cause a retry that can never fit both parts.
    pub(super) fn with_room(
        budget: &Budget,
        extra: usize,
    ) -> Result<(BudgetHandle, Charge, Lent), rustls::Error> {
        let admitted = Self::admit(budget, extra, true)?;
        let lent = admitted.lent.expect("a counted admission made its count");
        Ok((admitted.handle, admitted.room, lent))
    }

    /// Admits the adapter, `extra` bytes more and, if `count`, the count
    /// of what rustls holds, in one charge, before anything is allocated.
    fn admit(budget: &Budget, extra: usize, count: bool) -> Result<Admitted, rustls::Error> {
        let counted = if count { Lent::BYTES } else { 0 };
        let mut parts = None;
        let handle = BudgetHandle::new(|bytes| {
            let total = bytes
                .checked_add(extra)
                .and_then(|total| total.checked_add(counted))
                .ok_or(rustls::Error::BudgetExhausted)?;
            let mut paid = budget.charge(total).ok_or(rustls::Error::BudgetExhausted)?;
            let room = paid
                .split(extra)
                .expect("the admitted total holds the room");
            let own = paid
                .split(counted)
                .expect("the admitted total holds the count");
            let lent = count.then(|| Arc::new(AtomicUsize::new(paid.bytes())));
            parts = Some((room, own, lent.clone()));
            let adapter = TlsBudget {
                budget: budget.clone(),
                lent: lent.clone(),
            };
            let admission = Admission { charge: paid, lent };
            Ok((adapter, admission))
        })?;
        let (room, own, lent) = parts.expect("an admitted adapter made its parts");
        Ok(Admitted {
            handle,
            room,
            lent: lent.map(|bytes| Lent {
                budget: budget.clone(),
                bytes,
                own,
            }),
        })
    }
}

impl BufferBudget for TlsBudget {
    fn take(&self, bytes: usize) -> bool {
        let took = self.budget.take(bytes..=bytes).is_some();
        if took && let Some(lent) = &self.lent {
            lent.fetch_add(bytes, Ordering::Relaxed);
        }
        took
    }

    fn give_back(&self, bytes: usize) {
        if let Some(lent) = &self.lent {
            lent.fetch_sub(bytes, Ordering::Relaxed);
        }
        self.budget.release(bytes);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cost::{Charged, Costs, Linear};

    #[test]
    fn adapter_admission_reaches_its_layout_and_refuses_one_short() {
        let bytes = BudgetHandle::allocation_bytes::<TlsBudget, Admission>().unwrap() + Lent::BYTES;
        for limit in [0, bytes - 1, bytes] {
            let budget = Budget::new(limit);
            let mut costs = Costs::new("SDK TLS budget adapter");
            costs.step(
                0,
                0,
                Linear {
                    num: 0,
                    den: 1,
                    fixed: 0,
                },
                || {
                    let made = TlsBudget::counted(&budget);
                    assert_eq!(made.is_ok(), limit == bytes);
                    let charged = budget.used();
                    if let Ok((handle, lent)) = made {
                        let last = handle.clone();
                        drop(handle);
                        assert_eq!(budget.used(), bytes);
                        drop(last);
                        assert_eq!(budget.used(), Lent::BYTES, "the count outlives the adapter");
                        drop(lent);
                    }
                    assert_eq!(budget.used(), 0);
                    Charged::new((), charged)
                },
            );
            assert_eq!(costs.live(), 0);
            costs.print();
        }
    }

    /// The count a connection's holder keeps accounts for every byte the
    /// adapter charged, its own allocation included.
    #[test]
    fn the_count_accounts_for_what_the_adapter_charged() {
        let budget = Budget::new(1 << 16);
        let (handle, lent) = TlsBudget::counted(&budget).unwrap();
        let mut held = Held::new();
        lent.audit(&mut held);
        assert_eq!(held.accounts_for(&budget), Ok(()));
        drop(handle);
        let mut held = Held::new();
        lent.audit(&mut held);
        assert_eq!(
            held.accounts_for(&budget),
            Ok(()),
            "and once the adapter is gone"
        );
    }

    #[test]
    fn combined_admission_refuses_overflow_and_reports_the_whole_need() {
        let bytes = BudgetHandle::allocation_bytes::<TlsBudget, Admission>().unwrap() + Lent::BYTES;
        let budget = Budget::new(bytes + 64 - 1);
        let mark = budget.refusals();
        let mut costs = Costs::new("SDK adapter combined refusal");
        costs.step(
            0,
            0,
            Linear {
                num: 0,
                den: 1,
                fixed: 0,
            },
            || {
                assert!(TlsBudget::with_room(&budget, 64).is_err());
                assert_eq!(budget.starved_since(mark).unwrap().need, bytes + 64);
                assert!(TlsBudget::with_room(&budget, usize::MAX).is_err());
                assert_eq!(budget.used(), 0);
                Charged::new((), 0)
            },
        );
        costs.print();
    }

    #[test]
    fn simultaneous_final_handles_refund_once() {
        let bytes = BudgetHandle::allocation_bytes::<TlsBudget, Admission>().unwrap();
        let budget = Budget::new(bytes);
        let first = TlsBudget::of(&budget).unwrap();
        let second = first.clone();
        let gate = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                gate.wait();
                drop(first);
            });
            scope.spawn(|| {
                gate.wait();
                drop(second);
            });
        });
        assert_eq!(budget.used(), 0);
        assert!(budget.charge(bytes).is_some());
    }
}
