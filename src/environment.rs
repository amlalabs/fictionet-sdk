use crate::Budgets;
use crate::entropy::{Seed, SeededEntropy};

pub(crate) struct RunEnvironment {
    pub(crate) clock: std::sync::Arc<crate::clock::Clock>,
    pub(crate) child_scopes: crate::stdlib::layer::ScopeSource,
    pub(crate) entropy: SeededEntropy,
    /// What makes the run's budgets ([`Cx::budgets`](crate::Cx::budgets)).
    /// A lab's keeps each one, and the lab checks at its end that every one
    /// is back at zero. A live run's keeps none, since it may make budgets
    /// for as long as it runs.
    pub(crate) budgets: Budgets,
}

impl RunEnvironment {
    pub(crate) fn new(seed: Seed, mode: crate::RunMode) -> Self {
        Self {
            clock: crate::clock::Clock::new(mode),
            entropy: SeededEntropy::new(seed),
            child_scopes: crate::stdlib::layer::ScopeSource::default(),
            budgets: match mode {
                crate::RunMode::Lab => Budgets::kept(),
                crate::RunMode::Real => Budgets::default(),
            },
        }
    }
}
