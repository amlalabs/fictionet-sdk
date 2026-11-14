use crate::Budgets;
use crate::entropy::{Seed, SeededEntropy};

pub(crate) struct RunEnvironment {
    pub(crate) child_scopes: crate::stdlib::layer::ScopeSource,
    pub(crate) entropy: SeededEntropy,
    connections: crate::sync::Mutex<u32>,
    /// What makes the run's budgets ([`Cx::budgets`](crate::Cx::budgets)).
    /// A lab's keeps each one, and the lab checks at its end that every one
    /// is back at zero. A live run's keeps none, since it may make budgets
    /// for as long as it runs.
    pub(crate) budgets: Budgets,
}

impl RunEnvironment {
    pub(crate) fn next_connection(&self) -> u32 {
        let mut next = self.connections.lock();
        let ordinal = *next;
        *next = ordinal
            .checked_add(1)
            .expect("a run opens fewer than 2^32 connections");
        ordinal
    }

    pub(crate) fn new(seed: Seed, mode: crate::RunMode) -> Self {
        Self {
            entropy: SeededEntropy::new(seed),
            connections: crate::sync::Mutex::new(0),
            child_scopes: crate::stdlib::layer::ScopeSource::default(),
            budgets: match mode {
                crate::RunMode::Lab => Budgets::kept(),
                crate::RunMode::Real => Budgets::default(),
            },
        }
    }
}
