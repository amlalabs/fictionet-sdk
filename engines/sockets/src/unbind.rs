//! Unbinding, one record at a time (`rfc/sockets`, `Step.unbindOk`).

use fictionet_core::pool::{Id, Pool};

use crate::Link;
use crate::{
    CallError, Command, Endpoint, Held, QUEUE, Record, Sockets, ToTransport, byte_stream, streams,
};

impl<R, H, L, E, P, F, B, D, M, I> Sockets<R, H, L, E, P, F, B, D, M, I>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<B>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    /// Carries the unbind on while the outputs have room. Whether it did
    /// anything.
    pub(crate) fn unbind_work(&mut self) -> bool {
        let mut did = false;
        while let Some(binding) = self.unbinding {
            if self.up.len() >= QUEUE || self.down.len() >= QUEUE {
                break;
            }
            self.unbind_one(binding);
            did = true;
        }
        did
    }

    /// One step of the unbind: a queued accept is answered "error:
    /// closing", or a LISTEN record is closed, or a record the user never
    /// accepted is aborted and what was held for it dropped; with none left,
    /// the binding is gone.
    fn unbind_one(&mut self, binding: Id) {
        let Some(Record::Binding(found)) = self.records.get_mut(&binding) else {
            self.unbinding = None;
            return;
        };
        let accepts = found.accepts;
        if accepts > 0 {
            found.accepts -= 1;
        }
        let listening = found.listening;
        if accepts > 0 {
            self.refuse(Command::Accept { binding }, CallError::Closing);
            return;
        }
        if let Some(slot) = listening {
            let after = self.next_of(slot);
            if let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
                found.listening = after;
            }
            self.release(slot, binding, byte_stream::Command::Close);
            return;
        }
        if let Some(slot) = self.pop_waiting(binding) {
            let held = self.held_of_waiting(slot);
            self.drop_held(held);
            self.release(slot, binding, byte_stream::Command::Abort);
            return;
        }
        let _ = self.records.give(binding);
        self.unbinding = None;
    }

    /// The first thing held for the waiting record `slot`.
    fn held_of_waiting(&self, slot: Id) -> Option<Id> {
        match self.records.get(&slot) {
            Some(Record::Waiting { held, .. }) => *held,
            _ => None,
        }
    }

    /// The record `record` of `binding` is released: TCP is told to end its
    /// slot with `command`, and its buffers come back when TCP closes it.
    pub(crate) fn release(&mut self, record: Id, binding: Id, command: byte_stream::Command<B>) {
        self.set_record(record, Record::Releasing { binding });
        if let Some(slot) = self.slot_of(record) {
            self.tell(ToTransport::Tcp(streams::Command::Stream { slot, command }));
        }
    }
}
