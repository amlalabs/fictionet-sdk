//! The packets sent in one packet number space, in packet number order.

use alloc::collections::VecDeque;

use fictionet_core::{Fork, Time};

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
/// A packet stays, after its holder is told its fate, until every packet
/// before it has gone too. So what lies between two packets still says
/// whether a packet sent between them was acknowledged.
#[derive(Clone, Debug, Fork)]
pub(crate) struct Sent<M> {
    slots: VecDeque<Slot<M>>,
    /// No slot before this place has a fate to tell.
    scan: usize,
    /// The slots with a fate to tell.
    ready: usize,
}

impl<M> Sent<M> {
    pub fn new() -> Self {
        Sent {
            slots: VecDeque::new(),
            scan: 0,
            ready: 0,
        }
    }

    /// Adds a packet whose number is above every number added before.
    pub fn push(&mut self, slot: Slot<M>) {
        self.slots.push_back(slot);
    }

    /// The place of the first packet numbered `number` or more.
    pub fn place(&self, number: u64) -> usize {
        self.slots.partition_point(|slot| slot.number < number)
    }

    /// The packets from place `from` on, lowest first.
    pub fn from(&mut self, from: usize) -> impl Iterator<Item = (usize, &mut Slot<M>)> {
        self.slots.iter_mut().enumerate().skip(from)
    }

    /// The packets, lowest first.
    pub fn iter(&self) -> impl Iterator<Item = &Slot<M>> {
        self.slots.iter()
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

    /// Tells one fate: the packet's number, and true when it was
    /// acknowledged or false when it was lost. Lowest packet number first.
    pub fn give(&mut self) -> Option<(u64, bool)> {
        if self.ready == 0 {
            return None;
        }
        let mut told = None;
        for (place, slot) in self.slots.iter_mut().enumerate().skip(self.scan) {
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

    /// Forgets every packet.
    pub fn clear(&mut self) {
        self.slots.clear();
        self.scan = 0;
        self.ready = 0;
    }
}
