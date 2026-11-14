use std::net::SocketAddr;

use fictionet::stdlib::layer::{Budget, Charge, ChargedDeque, Chunk, Datagram};
use fictionet_buf::Audit;
/// Why a socket queue refused a datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dropped {
    /// The bounded queue is full.
    QueueFull,
    /// Its budget cannot pay for the retained datagram.
    Budget,
}

pub(super) const QUEUE: usize = 1 << 20;
pub(super) const DATAGRAM_COST: usize = 256;

/// A socket queue pays for places, chunk headers and payload before allocation.
#[derive(Audit)]
pub(super) struct Queue {
    items: ChargedDeque<(Datagram<SocketAddr>, Charge)>,
    bytes: usize,
    limit: usize,
}

impl Queue {
    pub(super) fn new(budget: &Budget, limit: usize, slots: usize) -> Self {
        Self {
            items: ChargedDeque::new(budget, slots),
            bytes: 0,
            limit,
        }
    }

    fn put(
        &mut self,
        budget: &Budget,
        length: usize,
        make: impl FnOnce() -> Option<Datagram<SocketAddr>>,
    ) -> Result<(), Dropped> {
        let cost = length
            .checked_add(DATAGRAM_COST)
            .ok_or(Dropped::QueueFull)?;
        if cost > self.limit.saturating_sub(self.bytes) {
            return Err(Dropped::QueueFull);
        }
        let header = budget.charge(Chunk::HEADER).ok_or(Dropped::Budget)?;
        let datagram = make().ok_or(Dropped::Budget)?;
        let place = self.items.place().ok_or(Dropped::Budget)?;
        place.push_back((datagram, header));
        self.bytes += cost;
        Ok(())
    }

    pub(super) fn keep(
        &mut self,
        budget: &Budget,
        payload: &[u8],
        peer: SocketAddr,
        completion: bool,
    ) -> Result<(), Dropped> {
        self.put(budget, payload.len(), || {
            let datagram = Datagram::new(Chunk::copy_of(budget, payload)?, peer);
            Some(if completion {
                datagram.with_completion()
            } else {
                datagram
            })
        })
    }

    pub(super) fn accept(
        &mut self,
        budget: &Budget,
        datagram: Datagram<SocketAddr>,
    ) -> Result<(), Dropped> {
        self.put(budget, datagram.payload().len(), || Some(datagram))
    }

    pub(super) fn pop_front(&mut self) -> Option<(Datagram<SocketAddr>, Charge)> {
        let item = self.items.pop_front()?;
        self.bytes -= item.0.payload().len() + DATAGRAM_COST;
        if self.items.is_empty() {
            self.items.shrink_to(0);
        }
        Some(item)
    }

    pub(super) fn clear(&mut self) {
        self.items.clear();
        self.items.shrink_to(0);
        self.bytes = 0;
    }
    pub(super) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
}

#[cfg(kani)]
#[path = "../../../../verification/packet-udp/kani/udp_resources.rs"]
mod resource_proofs;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_full_queue_drops_what_does_not_fit_and_charges_go_with_datagrams() {
        let budget = Budget::new(4 << 20);
        let mut queue = Queue::new(&budget, QUEUE, QUEUE / DATAGRAM_COST);
        let peer = SocketAddr::from(([10, 0, 0, 2], 1234));
        let payload = vec![7; 60_000];
        let fits = QUEUE / (payload.len() + DATAGRAM_COST);
        for _ in 0..fits {
            assert_eq!(queue.keep(&budget, &payload, peer, false), Ok(()));
        }
        for _ in 0..3 {
            assert_eq!(
                queue.keep(&budget, &payload, peer, false),
                Err(Dropped::QueueFull)
            );
        }
        let held = budget.used();
        let kept = payload.len() + Chunk::HEADER + size_of::<(Datagram<SocketAddr>, Charge)>();
        assert!(held >= fits * kept, "{held} for {fits} datagrams");
        let (first, header) = queue.pop_front().unwrap();
        drop(header);
        assert_eq!(budget.used(), held - Chunk::HEADER);
        assert_eq!(first.payload(), payload);
        assert_eq!(*first.meta(), peer);
        drop(first);
        assert_eq!(budget.used(), held - Chunk::HEADER - payload.len());
        assert_eq!(queue.keep(&budget, &payload, peer, false), Ok(()));
        drop(queue);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_datagram_the_budget_has_no_room_for_is_dropped() {
        let budget = Budget::new(Chunk::HEADER + size_of::<(Datagram<SocketAddr>, Charge)>() + 10);
        let mut queue = Queue::new(&budget, QUEUE, QUEUE / DATAGRAM_COST);
        let peer = SocketAddr::from(([10, 0, 0, 2], 1234));
        assert_eq!(
            queue.keep(&budget, &[1; 50], peer, false),
            Err(Dropped::Budget)
        );
        assert_eq!(budget.used(), 0);
        assert_eq!(queue.keep(&budget, b"", peer, false), Ok(()));
        let (datagram, _) = queue.pop_front().unwrap();
        assert_eq!(datagram.payload(), b"");
        assert_eq!(*datagram.meta(), peer);
        assert!(queue.pop_front().is_none());
    }

    #[test]
    fn datagrams_leave_only_when_the_reader_takes_them() {
        let budget = Budget::unlimited();
        let mut queue = Queue::new(&budget, QUEUE, QUEUE / DATAGRAM_COST);
        let peer = SocketAddr::from(([10, 0, 0, 2], 1234));
        for n in 0..3 {
            queue.keep(&budget, &[n], peer, false).unwrap();
        }
        for n in 0..3 {
            let (datagram, _) = queue.pop_front().unwrap();
            assert_eq!(datagram.payload(), &[n]);
            assert_eq!(*datagram.meta(), peer);
        }
        assert!(queue.pop_front().is_none());
    }
}
