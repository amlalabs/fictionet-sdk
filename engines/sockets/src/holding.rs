//! What TCP tells of a connection before the user accepts it: held in the
//! caller's pool, in order, and given up after the accept (`rfc/sockets`,
//! `Step.tcpEventWaiting`, `Step.tcpWritableWaiting`, `Step.deliver*`).

use fictionet_core::pool::{Id, Pool};

use crate::Link;
use crate::{Endpoint, Event, Held, Hold, QUEUE, Record, Sockets};

impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<G, C>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    /// Whether there is room to hold one more thing.
    pub(crate) fn hold_room(&self) -> bool {
        self.held.room()
    }

    /// Holds `item` for the waiting record `slot`, after what it holds.
    pub(crate) fn hold(&mut self, slot: Id, item: Hold<G, C>) {
        let Ok(node) = self.held.take(Held { item, next: None }) else {
            return;
        };
        let last = self.last_held(slot);
        if let Some(last) = last
            && let Some(found) = self.held.get_mut(&last)
        {
            found.next = Some(node);
        }
        if let Some(Record::Waiting {
            held, last: newest, ..
        }) = self.records.get_mut(&slot)
        {
            if held.is_none() {
                *held = Some(node);
            }
            *newest = Some(node);
        }
    }

    /// The newest thing held for the waiting record `slot`.
    fn last_held(&self, slot: Id) -> Option<Id> {
        match self.records.get(&slot) {
            Some(Record::Waiting { last, .. }) => *last,
            _ => None,
        }
    }

    /// The oldest thing held for the connection `connection`.
    fn first_held(&self, connection: Id) -> Option<Id> {
        match self.records.get(&connection) {
            Some(Record::Connection { held, .. }) => *held,
            _ => None,
        }
    }

    /// Gives the user what was held for the connection just accepted, while
    /// the user has room. Whether it gave anything.
    pub(crate) fn drain_work(&mut self) -> bool {
        let mut did = false;
        while let Some(connection) = self.draining {
            if self.up.len() >= QUEUE {
                break;
            }
            let Some(first) = self.first_held(connection) else {
                self.draining = None;
                break;
            };
            let Some(node) = self.held.give(first) else {
                self.draining = None;
                break;
            };
            if let Some(Record::Connection { held, .. }) = self.records.get_mut(&connection) {
                *held = node.next;
            }
            match node.item {
                Hold::Notice(notice) => self.say(Event::Stream { connection, notice }),
                Hold::Writable(room) => self.say(Event::Writable { connection, room }),
            }
            did = true;
        }
        did
    }

    /// Drops everything held from `first` on.
    pub(crate) fn drop_held(&mut self, first: Option<Id>) {
        let mut at = first;
        while let Some(node) = at {
            at = match self.held.give(node) {
                Some(found) => found.next,
                None => None,
            };
        }
    }
}
