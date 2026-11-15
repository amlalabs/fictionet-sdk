//! The packets sent in one packet number space, in packet number order.

use fictionet_core::{AccountId, Backing, Fork, Mem, Table, Time};

/// What has become of a sent packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub(crate) enum Fate {
    /// Neither acknowledged nor lost.
    Out,
    /// Named by a range of an ACK frame whose end has not come.
    Fresh,
    /// Acknowledged, and the machine's holder has not been told.
    Acked,
    /// Declared lost, and the holder has not been told.
    Lost,
    /// Acknowledged, and the holder has been told.
    AckedTold,
    /// Declared lost, and the holder has been told.
    LostTold,
}

/// One sent packet: the fields of RFC 9002 Appendix A.1.1.
#[derive(Clone, Copy, Debug, Fork)]
pub(crate) struct Slot<M> {
    /// packet_number.
    pub number: u64,
    /// time_sent.
    pub time: Time,
    /// sent_bytes.
    pub bytes: u16,
    /// ack_eliciting.
    pub eliciting: bool,
    /// in_flight: the controller's note when the packet counts toward
    /// bytes in flight, and `None` when it does not.
    pub mark: Option<M>,
    /// What has become of it.
    pub fate: Fate,
}

/// The sent packets of one space, lowest packet number first.
///
/// Told packets stay until every packet before them has gone, so a run
/// of lost packets can still be broken by an acknowledged packet.
/// Retired slots are reused as a ring within the charged table.
#[derive(Clone, Debug, Fork)]
pub(crate) struct Sent<M> {
    slots: Table<Slot<M>>,
    head: usize,
    len: usize,
    /// No packet before this place has a fate to tell.
    scan: usize,
    /// The packets with a fate to tell.
    ready: usize,
}

impl<M: Copy> Sent<M> {
    pub fn new(account: AccountId) -> Self {
        Sent {
            slots: Table::new(account),
            head: 0,
            len: 0,
            scan: 0,
            ready: 0,
        }
    }

    /// The table index of a place in packet number order.
    fn at(&self, place: usize) -> usize {
        let tail = self.slots.len().saturating_sub(self.head);
        if place < tail {
            self.head.saturating_add(place)
        } else {
            place.saturating_sub(tail)
        }
    }

    /// Adds a packet, or hands it back without changing the collection.
    pub fn push<B: Backing>(&mut self, mem: &mut Mem<B>, slot: Slot<M>) -> Result<(), Slot<M>> {
        if !mem.charge(self.slots.account(), 0) {
            return Err(slot);
        }
        if self.len < self.slots.len() {
            let at = self.at(self.len);
            let Some(spare) = self.slots.as_mut_slice().get_mut(at) else {
                return Err(slot);
            };
            *spare = slot;
        } else {
            self.slots.push(mem, slot)?;
            // Admission succeeded. Put the old ring in packet order,
            // leaving the new packet at the end.
            if let Some(old) = self.slots.as_mut_slice().get_mut(..self.len) {
                old.rotate_left(self.head.min(old.len()));
            }
            // Make every charged slot reusable, so rotating the ring is
            // needed only when the table grows.
            while self
                .slots
                .len()
                .saturating_mul(core::mem::size_of::<Slot<M>>())
                < self.slots.charged()
            {
                self.slots.push(mem, slot)?;
            }
            self.head = 0;
        }
        self.len = self.len.saturating_add(1);
        Ok(())
    }

    /// The packet just added, to record the controller's mark only after
    /// the account has paid for it.
    pub fn last_mut(&mut self) -> Option<&mut Slot<M>> {
        let at = self.at(self.len.checked_sub(1)?);
        self.slots.as_mut_slice().get_mut(at)
    }

    /// The place of the first packet numbered `number` or more.
    pub fn place(&self, number: u64) -> usize {
        let (mut low, mut high) = (0usize, self.len);
        while low < high {
            let mid = low.saturating_add(high.saturating_sub(low) / 2);
            if self
                .slots
                .as_slice()
                .get(self.at(mid))
                .is_some_and(|slot| slot.number < number)
            {
                low = mid.saturating_add(1);
            } else {
                high = mid;
            }
        }
        low
    }

    /// The packets from place `from` on, lowest first.
    pub fn from(&mut self, from: usize) -> impl Iterator<Item = (usize, &mut Slot<M>)> {
        let head = self.head.min(self.slots.len());
        let (before, after) = self.slots.as_mut_slice().split_at_mut(head);
        after
            .iter_mut()
            .chain(before.iter_mut())
            .take(self.len)
            .enumerate()
            .skip(from)
    }

    /// The packets, lowest first.
    pub fn iter(&self) -> impl Iterator<Item = &Slot<M>> {
        let head = self.head.min(self.slots.len());
        let (before, after) = self.slots.as_slice().split_at(head);
        after.iter().chain(before.iter()).take(self.len)
    }

    /// Notes that `count` more packets have a fate to tell, the first of
    /// them at `place`.
    pub fn tell(&mut self, place: usize, count: usize) {
        self.ready = self.ready.saturating_add(count);
        self.scan = self.scan.min(place);
    }

    /// True when a fate waits to be told.
    pub fn ready(&self) -> bool {
        self.ready != 0
    }

    /// Tells one fate, lowest packet number first.
    pub fn give(&mut self) -> Option<(u64, bool)> {
        if self.ready == 0 {
            return None;
        }
        let mut told = None;
        for (place, slot) in self.from(self.scan) {
            let acked = match slot.fate {
                Fate::Acked => true,
                Fate::Lost => false,
                Fate::Out | Fate::Fresh | Fate::AckedTold | Fate::LostTold => continue,
            };
            slot.fate = if acked {
                Fate::AckedTold
            } else {
                Fate::LostTold
            };
            told = Some((place, slot.number, acked));
            break;
        }
        let (place, number, acked) = told?;
        self.ready = self.ready.saturating_sub(1);
        self.scan = place.saturating_add(1);
        while self
            .iter()
            .next()
            .is_some_and(|slot| matches!(slot.fate, Fate::AckedTold | Fate::LostTold))
        {
            self.head = self.at(1);
            self.len = self.len.saturating_sub(1);
            self.scan = self.scan.saturating_sub(1);
        }
        Some((number, acked))
    }

    /// Forgets every packet and gives the storage charge back.
    pub fn clear<B: Backing>(&mut self, mem: &mut Mem<B>) {
        let empty = Table::new(self.slots.account());
        core::mem::replace(&mut self.slots, empty).free(mem);
        self.head = 0;
        self.len = 0;
        self.scan = 0;
        self.ready = 0;
    }
}
