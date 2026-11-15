//! Sent packets in packet number order.

use std::collections::VecDeque;

use fictionet_core::Time;

/// What has become of a sent packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fate {
    Out,
    Fresh,
    Acked,
    Lost,
    AckedTold,
    LostTold,
}

/// The record retained for a sent packet.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Slot<M> {
    pub number: u64,
    pub time: Time,
    pub bytes: u16,
    pub eliciting: bool,
    pub mark: Option<M>,
    pub fate: Fate,
}

/// Reported packets remain until earlier packets are reported, so an
/// acknowledgment can break a run of lost packets.
#[derive(Clone, Debug)]
pub(crate) struct Sent<M> {
    slots: VecDeque<Slot<M>>,
    scan: usize,
    ready: usize,
}

impl<M: Copy> Sent<M> {
    pub fn new() -> Self {
        Self {
            slots: VecDeque::new(),
            scan: 0,
            ready: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns the packet unchanged if its record cannot be stored.
    pub fn push(&mut self, slot: Slot<M>) -> Result<(), Slot<M>> {
        if self.slots.try_reserve(1).is_err() {
            return Err(slot);
        }
        self.slots.push_back(slot);
        Ok(())
    }

    pub fn last_mut(&mut self) -> Option<&mut Slot<M>> {
        self.slots.back_mut()
    }

    /// The first place with packet number at least `number`.
    pub fn place(&self, number: u64) -> usize {
        let (mut low, mut high) = (0usize, self.slots.len());
        while low < high {
            let mid = low.saturating_add(high.saturating_sub(low) / 2);
            if self.slots.get(mid).is_some_and(|slot| slot.number < number) {
                low = mid.saturating_add(1);
            } else {
                high = mid;
            }
        }
        low
    }

    pub fn from(&mut self, from: usize) -> impl Iterator<Item = (usize, &mut Slot<M>)> {
        self.slots.iter_mut().enumerate().skip(from)
    }

    pub fn iter(&self) -> impl Iterator<Item = &Slot<M>> {
        self.slots.iter()
    }

    pub fn tell(&mut self, place: usize, count: usize) {
        self.ready = self.ready.saturating_add(count);
        self.scan = self.scan.min(place);
    }

    pub fn ready(&self) -> bool {
        self.ready != 0
    }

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
            .slots
            .front()
            .is_some_and(|slot| matches!(slot.fate, Fate::AckedTold | Fate::LostTold))
        {
            self.slots.pop_front();
            self.scan = self.scan.saturating_sub(1);
        }
        Some((number, acked))
    }

    pub fn clear(&mut self) {
        self.slots.clear();
        self.scan = 0;
        self.ready = 0;
    }
}
