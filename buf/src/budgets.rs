//! A maker of budgets that can keep what it made, so that a run can check
//! when it ends that every budget it made counts nothing.

use std::panic::Location;
use std::sync::Arc;

use crate::budget::Budget;
use crate::sync::Mutex;

/// Makes the budgets of one run. A maker that [keeps](Self::kept) its
/// budgets, as a lab's does, remembers each with where it was made, so the
/// run can check when it ends that every one counts nothing
/// ([`check_at_zero`](Self::check_at_zero)). A charge still counted then
/// was lost: forgotten, or held by something a reference cycle keeps alive.
///
/// The [default](Self::default) maker keeps nothing and makes plain
/// budgets, for a composition outside any run and for a live run, which
/// may make budgets for as long as it runs. A layer that makes budgets of
/// its own, as a listener makes one for each connection, takes a maker
/// from whoever builds it.
#[derive(Clone, Default)]
pub struct Budgets {
    kept: Option<Arc<Mutex<Vec<Made>>>>,
}

/// A budget a keeping maker made, and where.
struct Made {
    budget: Budget,
    at: &'static Location<'static>,
}

impl std::fmt::Debug for Budgets {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Budgets")
            .field("keeps", &self.kept.is_some())
            .finish()
    }
}

/// A maker holds no charge: the budgets it keeps are handles.
impl crate::Audit for Budgets {
    fn audit(&self, _: &mut crate::Held) {}
}

impl Budgets {
    /// A maker that keeps every budget it makes, to be checked.
    pub fn kept() -> Budgets {
        Budgets {
            kept: Some(Arc::new(Mutex::new(Vec::new()))),
        }
    }

    /// A budget of at most `limit` bytes.
    ///
    /// A keeping maker lets go of a budget once nothing else reaches it and
    /// it counts nothing, since nothing can charge it again. So what it
    /// keeps grows with the budgets alive, not with every one it made.
    #[track_caller]
    pub fn budget(&self, limit: usize) -> Budget {
        let budget = Budget::new(limit);
        if let Some(kept) = &self.kept {
            let mut kept = kept.lock();
            if kept.len() == kept.capacity() {
                kept.retain(|made| made.budget.used() != 0 || made.budget.shared());
            }
            kept.push(Made {
                budget: budget.clone(),
                at: Location::caller(),
            });
        }
        budget
    }

    /// A budget that never refuses.
    #[track_caller]
    pub fn unlimited(&self) -> Budget {
        self.budget(usize::MAX)
    }

    /// Whether every budget this maker kept counts nothing, and if not,
    /// where each one that still counts bytes was made and how many. A
    /// maker that keeps nothing always passes.
    pub fn check_at_zero(&self) -> Result<(), StillCharged> {
        let Some(kept) = &self.kept else {
            return Ok(());
        };
        let held: Vec<_> = kept
            .lock()
            .iter()
            .filter(|made| made.budget.used() != 0)
            .map(|made| Counting {
                at: made.at,
                used: made.budget.used(),
                limit: made.budget.limit(),
            })
            .collect();
        if held.is_empty() {
            Ok(())
        } else {
            Err(StillCharged { budgets: held })
        }
    }
}

/// The budgets that still counted bytes when they were checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StillCharged {
    /// Each budget still counting bytes.
    pub budgets: Vec<Counting>,
}

/// A budget still counting bytes: where it was made, what it counts, and
/// its limit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counting {
    /// Where the budget was made.
    pub at: &'static Location<'static>,
    /// The bytes it counts.
    pub used: usize,
    /// Its limit.
    pub limit: usize,
}

impl std::fmt::Display for StillCharged {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (i, counting) in self.budgets.iter().enumerate() {
            if i > 0 {
                f.write_str("; ")?;
            }
            write!(
                f,
                "the budget made at {} still counts {} bytes",
                counting.at, counting.used
            )?;
            if counting.limit != usize::MAX {
                write!(f, " of its {}", counting.limit)?;
            }
        }
        Ok(())
    }
}

impl std::error::Error for StillCharged {}

#[cfg(test)]
mod tests {
    use super::*;

    /// A maker that keeps nothing passes whatever its budgets count.
    #[test]
    fn a_maker_that_keeps_nothing_always_passes() {
        let budgets = Budgets::default();
        let budget = budgets.budget(100);
        std::mem::forget(budget.charge(10).unwrap());
        assert!(budgets.check_at_zero().is_ok());
    }

    /// Budgets whose charges all came back pass, however many were made,
    /// and one whose charge was forgotten fails, named by where it was made.
    #[test]
    fn a_kept_budget_that_still_counts_bytes_is_named() {
        let budgets = Budgets::kept();
        for _ in 0..100 {
            let budget = budgets.budget(100);
            drop(budget.charge(10).unwrap());
        }
        assert!(budgets.check_at_zero().is_ok());
        let line = line!() + 1;
        let lost = budgets.budget(100);
        std::mem::forget(lost.charge(10).unwrap());
        let still = budgets.check_at_zero().unwrap_err();
        assert_eq!(still.budgets.len(), 1);
        assert_eq!(still.budgets[0].at.file(), file!());
        assert_eq!(still.budgets[0].at.line(), line);
        assert_eq!(still.budgets[0].used, lost.used());
    }

    /// Bytes taken with no charge to hold them, and never given back, are
    /// found though the budget's last handle is gone and the maker has let
    /// go of the budgets that ended clean since.
    #[test]
    fn bytes_taken_and_kept_by_nothing_are_found() {
        let budgets = Budgets::kept();
        let taken = budgets.budget(100);
        assert_eq!(taken.take(7..=7), Some(7));
        drop(taken);
        for _ in 0..100 {
            drop(budgets.budget(100));
        }
        let still = budgets.check_at_zero().unwrap_err();
        assert_eq!(still.budgets.len(), 1);
        assert_eq!(still.budgets[0].used, 7);
    }
}
