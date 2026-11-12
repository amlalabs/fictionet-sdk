//! rustls's buffers paid from a connection's [`Budget`].
//!
//! The vendored rustls charges a [`BufferBudget`] before any of a
//! connection's buffers grows (see [`rustls::budget`]). A [`TlsBudget`] is
//! one: rustls takes and gives back bytes through the same count every
//! [`Charge`](fictionet::stdlib::layer::Charge) uses, so a refusal wakes the
//! runner when memory frees, as every other refusal does.

use rustls::budget::{BudgetHandle, BufferBudget};

use fictionet::stdlib::layer::{Budget, Charge};

/// A connection's [`Budget`] as rustls charges it.
pub struct TlsBudget(Budget);

impl TlsBudget {
    /// `budget`, for a rustls connection to charge.
    pub fn of(budget: &Budget) -> Result<BudgetHandle, rustls::Error> {
        Self::with_room(budget, 0).map(|(handle, _)| handle)
    }

    /// Admits the adapter and another initial reservation together. A
    /// refusal reports their whole need, so giving back one part cannot
    /// cause a retry that can never fit both parts.
    pub(super) fn with_room(
        budget: &Budget,
        extra: usize,
    ) -> Result<(BudgetHandle, Charge), rustls::Error> {
        let mut room = None;
        let handle = BudgetHandle::new(|bytes| {
            let total = bytes
                .checked_add(extra)
                .ok_or(rustls::Error::BudgetExhausted)?;
            let mut paid = budget.charge(total).ok_or(rustls::Error::BudgetExhausted)?;
            room = paid.split(extra);
            Ok((TlsBudget(budget.clone()), paid))
        })?;
        Ok((
            handle,
            room.expect("the admitted total contains the extra room"),
        ))
    }
}

impl BufferBudget for TlsBudget {
    fn take(&self, bytes: usize) -> bool {
        self.0.take(bytes..=bytes).is_some()
    }

    fn give_back(&self, bytes: usize) {
        self.0.release(bytes);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cost::{Charged, Costs, Linear};

    #[test]
    fn adapter_admission_reaches_its_layout_and_refuses_one_short() {
        let bytes = BudgetHandle::allocation_bytes::<TlsBudget, Charge>().unwrap();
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
                    let handle = TlsBudget::of(&budget);
                    assert_eq!(handle.is_ok(), limit == bytes);
                    let charged = budget.used();
                    if let Ok(handle) = handle {
                        let last = handle.clone();
                        drop(handle);
                        assert_eq!(budget.used(), bytes);
                        drop(last);
                    }
                    assert_eq!(budget.used(), 0);
                    Charged::new((), charged)
                },
            );
            assert_eq!(costs.live(), 0);
            costs.print();
        }
    }

    #[test]
    fn combined_admission_refuses_overflow_and_reports_the_whole_need() {
        let bytes = BudgetHandle::allocation_bytes::<TlsBudget, Charge>().unwrap();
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
        let bytes = BudgetHandle::allocation_bytes::<TlsBudget, Charge>().unwrap();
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
