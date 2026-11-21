//! Unbinding, one record at a time (`rfc/sockets`, `Step.unbindOk`).

use fictionet_core::pool::{Id, Pool};

use crate::{CallError, Command, Endpoint, QUEUE, Record, Sockets, byte_stream};

impl<R, E, P, F, B, Q, U, X> Sockets<R, E, P, F, B, Q, U, X>
where
    R: Pool<Record<E, P>, Handle = Id>,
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
    /// accepted is aborted; with none left, the binding is gone.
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
            self.release(slot, binding, byte_stream::Command::Abort);
            return;
        }
        let _ = self.records.give(binding);
        self.unbinding = None;
    }
}
