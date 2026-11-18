use fictionet_core::{Matches, Queue, Table};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nud {
    Incomplete,
    Reachable,
    Stale,
    Delay,
    Probe,
}

pub struct Neighbor {
    pub mac: Option<[u8; 6]>,
    pub is_router: bool,
    pub nud: Nud,
    pub due: u128,
    pub probes: u8,
    pub source: [u8; 16],
    /// When this host last sent through the row; `None` until it does.
    pub last_used: Option<u128>,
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
    rows: Table<[u8; 16], Neighbor, N>,
    order: Queue<[u8; 16], N>,
    pending: [Queue<B, Q>; N],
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
            pending: core::array::from_fn(|_| Queue::new()),
        }
    }

    /// Learn a link address without confirming forward reachability.
    /// The returned row names its retained packets. The caller drains that
    /// row before completing the receive action, transmitting packets whose
    /// sources remain assigned. Packet queues stay outside the cache rows.
    /// A full cache refuses a new key without changing existing entries.
    pub fn learn(
        &mut self,
        address: [u8; 16],
        mac: [u8; 6],
        router: Option<bool>,
        now: u64,
    ) -> Option<usize> {
        match self.rows.find(&Exact(address)) {
            Some(at) => {
                if let Some(entry) = self.rows.get_mut(at) {
                    let changed = match entry.mac {
                        Some(previous) => previous != mac,
                        None => true,
                    };
                    entry.mac = Some(mac);
                    if let Some(flag) = router {
                        entry.is_router = flag;
                    }
                    if changed {
                        entry.nud = Nud::Stale;
                    }
                    self.order.move_to_back(&address);
                    Some(at)
                } else {
                    None
                }
            }
            None => {
                let entry = Neighbor {
                    mac: Some(mac),
                    is_router: router.unwrap_or(false),
                    nud: Nud::Stale,
                    due: u128::from(now),
                    probes: 0,
                    source: [0; 16],
                    last_used: None,
                    confirmed_at: 0,
                };
                let at = match self.rows.insert(address, entry) {
                    Ok(at) => at,
                    Err(_) => return None,
                };
                match self.order.push(address) {
                    Ok(()) => Some(at),
                    Err(_) => {
                        let _ = self.rows.remove(at);
                        None
                    }
                }
            }
        }
    }

    /// Retain a packet in a live row, or return it when the row or queue
    /// cannot accept it. The engine decides whether the source is valid.
    pub fn retain(&mut self, at: usize, packet: B) -> Result<(), B> {
        match self.rows.get(at) {
            None => Err(packet),
            Some(_) => {
                if at >= N {
                    return Err(packet);
                }
                self.pending[at].push(packet)
            }
        }
    }

    /// Release one retained packet without moving a queue or its storage.
    pub fn release(&mut self, at: usize) -> Option<B> {
        if at >= N {
            return None;
        }
        self.pending[at].pop()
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

        self.order.move_to_back(&address);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PEER: [u8; 16] = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

    #[test]
    fn unsolicited_learning_does_not_refresh_reachability() {
        let mut neighbors = Neighbors::<u8, 2, 2>::new();
        assert!(neighbors.learn(PEER, MAC, Some(true), 0).is_some());
        let at = neighbors.rows.find(&Exact(PEER)).expect("learned peer");
        assert_eq!(neighbors.rows.get(at).expect("live row").nud, Nud::Stale);

        neighbors.confirm(PEER, 10, 30);
        assert!(neighbors.learn(PEER, MAC, None, 20).is_some());
        let entry = neighbors.rows.get(at).expect("live row");
        assert_eq!(entry.nud, Nud::Reachable);
        assert_eq!(entry.due, 40);
        assert_eq!(entry.confirmed_at, 10);
        assert!(entry.is_router);

        assert!(
            neighbors
                .learn(PEER, [2, 0, 0, 0, 0, 2], None, 21)
                .is_some()
        );
        let entry = neighbors.rows.get(at).expect("live row");
        assert_eq!(entry.nud, Nud::Stale);
        assert_eq!(entry.confirmed_at, 10);
        assert!(entry.is_router);
    }

    #[test]
    fn resolution_returns_each_retained_packet_once() {
        let mut neighbors = Neighbors::<u8, 1, 2>::new();
        assert!(neighbors.learn(PEER, MAC, None, 0).is_some());
        let at = neighbors.rows.find(&Exact(PEER)).expect("learned peer");
        let entry = neighbors.rows.get_mut(at).expect("live row");
        entry.nud = Nud::Incomplete;
        entry.mac = None;
        assert_eq!(neighbors.retain(at, 10), Ok(()));
        assert_eq!(neighbors.retain(at, 20), Ok(()));

        let resolved = neighbors
            .learn(PEER, MAC, Some(true), 5)
            .expect("resolution");
        assert_eq!(resolved, at);
        assert_eq!(neighbors.release(resolved), Some(10));
        assert_eq!(neighbors.release(resolved), Some(20));
        assert_eq!(neighbors.release(resolved), None);
        let entry = neighbors.rows.get(at).expect("live row");
        assert_eq!(entry.nud, Nud::Stale);
        assert!(neighbors.pending[at].is_empty());
        assert!(entry.is_router);
        let same = neighbors.learn(PEER, MAC, None, 6).expect("same peer");
        assert_eq!(neighbors.release(same), None);
    }

    #[test]
    fn exhausted_storage_preserves_the_existing_neighbor() {
        let mut neighbors = Neighbors::<u8, 1, 1>::new();
        assert!(neighbors.learn(PEER, MAC, None, 0).is_some());
        let mut other = PEER;
        other[15] = 2;
        assert!(
            neighbors
                .learn(other, [2, 0, 0, 0, 0, 2], None, 0)
                .is_none()
        );
        assert!(neighbors.rows.find(&Exact(other)).is_none());
        let at = neighbors.rows.find(&Exact(PEER)).expect("retained peer");
        assert_eq!(neighbors.rows.get(at).expect("live row").mac, Some(MAC));
        assert_eq!(neighbors.order.pop(), Some(PEER));
        assert_eq!(neighbors.order.pop(), None);

        let mut empty = Neighbors::<u8, 0, 0>::new();
        assert!(empty.learn(PEER, MAC, None, 0).is_none());
        assert!(empty.order.is_empty());
    }

    #[test]
    fn retaining_enforces_row_and_packet_limits() {
        assert!(core::mem::size_of::<Option<([u8; 16], Neighbor)>>() <= 128);
        let mut neighbors = Neighbors::<u8, 2, 2>::new();
        assert_eq!(neighbors.retain(0, 1), Err(1));
        let at = neighbors.learn(PEER, MAC, None, 0).expect("learned peer");
        assert_eq!(neighbors.retain(at, 10), Ok(()));
        assert_eq!(neighbors.retain(at, 20), Ok(()));
        assert_eq!(neighbors.retain(at, 30), Err(30));
        assert_eq!(neighbors.retain(usize::MAX, 40), Err(40));
        assert_eq!(neighbors.release(usize::MAX), None);
        assert_eq!(neighbors.release(at), Some(10));
        assert_eq!(neighbors.release(at), Some(20));
        assert_eq!(neighbors.release(at), None);
    }
}
