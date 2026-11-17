use fictionet_core::{Matches, Queue, Table};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nud {
    Incomplete,
    Reachable,
    Stale,
    Delay,
    Probe,
}

pub struct Neighbor<B, const Q: usize> {
    pub mac: Option<[u8; 6]>,
    pub is_router: bool,
    pub nud: Nud,
    pub due: u128,
    pub probes: u8,
    pub source: [u8; 16],
    pub queue: Queue<B, Q>,
    pub last_used: u128,
    pub confirmed_at: u128,
}

struct Exact([u8; 16]);

impl Matches<[u8; 16]> for Exact {
    fn matches(&self, key: &[u8; 16]) -> bool {
        self.0 == *key
    }
}

/// Neighbor rows and their lookup order. Keys in `order` name the live rows.
pub struct Neighbors<B, const N: usize, const Q: usize> {
    rows: Table<[u8; 16], Neighbor<B, Q>, N>,
    order: Queue<[u8; 16], N>,
}

impl<B, const N: usize, const Q: usize> Default for Neighbors<B, N, Q> {
    fn default() -> Self {
        Self::new()
    }
}

impl<B, const N: usize, const Q: usize> Neighbors<B, N, Q> {
    pub fn new() -> Self {
        Self {
            rows: Table::new(),
            order: Queue::new(),
        }
    }

    /// Confirm a resolved neighbor and make it the newest row.
    pub fn confirm(&mut self, address: [u8; 16], now: u64, reachable_time: u32) {
        let Some(at) = self.rows.find(&Exact(address)) else {
            return;
        };
        let Some(entry) = self.rows.get_mut(at) else {
            return;
        };
        if entry.nud == Nud::Incomplete {
            return;
        }
        entry.nud = Nud::Reachable;
        entry.due = u128::from(now) + u128::from(reachable_time);
        entry.confirmed_at = u128::from(now);
        entry.probes = 0;

        self.order.move_to_back(address);
    }
}
