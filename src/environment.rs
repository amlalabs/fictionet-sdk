use std::panic::Location;

use crate::Budget;
use crate::entropy::{Seed, SeededEntropy};
use crate::sync::Mutex;

pub(crate) struct RunEnvironment {
    pub(crate) clock: std::sync::Arc<crate::clock::Clock>,
    pub(crate) child_scopes: crate::stdlib::layer::ScopeSource,
    pub(crate) entropy: SeededEntropy,
    /// The budgets the run made ([`Cx::budget`](crate::Cx::budget)), with
    /// where each was made: kept by a lab, which checks at its end that
    /// every one is back at zero. A real run keeps none, since it may make
    /// budgets for as long as it runs.
    pub(crate) budgets: Mutex<Vec<(Budget, &'static Location<'static>)>>,
}

impl RunEnvironment {
    pub(crate) fn new(seed: Seed, mode: crate::RunMode) -> Self {
        Self {
            clock: crate::clock::Clock::new(mode),
            entropy: SeededEntropy::new(seed),
            child_scopes: crate::stdlib::layer::ScopeSource::default(),
            budgets: Mutex::new(Vec::new()),
        }
    }

    /// A budget of at most `limit` bytes, made at `at`, which a lab keeps.
    pub(crate) fn budget(&self, limit: usize, at: &'static Location<'static>) -> Budget {
        let budget = Budget::new(limit);
        if self.clock.mode() == crate::RunMode::Lab {
            self.budgets.lock().push((budget.clone(), at));
        }
        budget
    }

    /// Panics, naming each one, if a budget the run made still counts
    /// bytes. Called when a lab ends, once every task has ended: whatever
    /// still holds a charge then is held by nothing in the world.
    pub(crate) fn check_budgets_at_zero(&self) {
        let budgets = self.budgets.lock();
        let held: Vec<String> = budgets
            .iter()
            .filter(|(budget, _)| budget.used() != 0)
            .map(|(budget, at)| {
                format!(
                    "the budget made at {at} still counts {} bytes of its {}",
                    budget.used(),
                    budget.limit()
                )
            })
            .collect();
        if !held.is_empty() {
            panic!(
                "the lab ended with bytes still charged, held by nothing in the world: {}. \
                 A charge was forgotten, or what holds it is kept alive by a reference cycle.",
                held.join("; ")
            );
        }
    }
}
