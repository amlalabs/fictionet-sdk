//! The map between the layer's records and TCP's slots, and the OPENs TCP
//! has yet to answer, in order (`rfc/sockets`: `State.records`, keyed by
//! TCP's slot, and `State.awaiting`).

use fictionet_core::pool::{Id, Pool};

use crate::{Endpoint, Held, Link, Record, Sockets};

impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<G, C>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    /// The TCP slot of the record `record`, once TCP has named it: for a
    /// connection, where the user reads its received octets in place (TCP's
    /// own `readable` on that slot) before it takes them with RECEIVE.
    pub fn slot_of(&self, record: Id) -> Option<Id> {
        match self.links.as_ref().get(record.index()) {
            Some(link) => match link.by_record {
                Some((r, slot)) => {
                    if r == record {
                        Some(slot)
                    } else {
                        None
                    }
                }
                None => None,
            },
            None => None,
        }
    }

    /// The record on TCP's slot `slot`.
    pub(crate) fn record_of(&self, slot: Id) -> Option<Id> {
        match self.links.as_ref().get(slot.index()) {
            Some(link) => match link.by_slot {
                Some((s, record)) => {
                    if s == slot {
                        Some(record)
                    } else {
                        None
                    }
                }
                None => None,
            },
            None => None,
        }
    }

    /// Maps `record` and TCP's slot `slot` to each other; `false` when the
    /// table is too short for either.
    pub(crate) fn link(&mut self, record: Id, slot: Id) -> bool {
        let links = self.links.as_mut();
        if (record.index() >= links.len()) | (slot.index() >= links.len()) {
            return false;
        }
        links[record.index()].by_record = Some((record, slot));
        links[slot.index()].by_slot = Some((slot, record));
        true
    }

    /// Forgets the map of `record` and its slot.
    pub(crate) fn unlink(&mut self, record: Id) {
        let slot = self.slot_of(record);
        let links = self.links.as_mut();
        if let Some(link) = links.get_mut(record.index()) {
            link.by_record = None;
        }
        if let Some(slot) = slot
            && let Some(link) = links.get_mut(slot.index())
        {
            link.by_slot = None;
        }
    }

    /// Puts `record`'s OPEN last among those TCP has yet to answer.
    pub(crate) fn await_name(&mut self, record: Id) {
        if let Some(link) = self.links.as_mut().get_mut(record.index()) {
            link.next_awaiting = None;
        }
        match self.awaiting_last {
            Some(last) => {
                if let Some(link) = self.links.as_mut().get_mut(last.index()) {
                    link.next_awaiting = Some(record);
                }
            }
            None => self.awaiting = Some(record),
        }
        self.awaiting_last = Some(record);
    }

    /// Takes the oldest OPEN TCP has yet to answer: the record it is for.
    pub(crate) fn next_awaiting(&mut self) -> Option<Id> {
        let first = self.awaiting;
        if let Some(record) = first {
            let after = self.awaiting_after(record);
            self.awaiting = after;
            if after.is_none() {
                self.awaiting_last = None;
            }
        }
        first
    }

    /// The OPEN TCP is to answer after `record`'s.
    fn awaiting_after(&self, record: Id) -> Option<Id> {
        match self.links.as_ref().get(record.index()) {
            Some(link) => match link.next_awaiting {
                Some(next) => Some(next),
                None => None,
            },
            None => None,
        }
    }

    /// Whether the table holds an entry for `record`: an OPEN for it can be
    /// put in the list and its slot mapped.
    pub(crate) fn linkable(&self, record: Id) -> bool {
        record.index() < self.links.as_ref().len()
    }
}
