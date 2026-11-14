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


