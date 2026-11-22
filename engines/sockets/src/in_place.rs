//! What the user reads and writes of a connection in place, between its
//! calls, through the layer: the layer finds the connection's slot, and TCP
//! shows it (`fictionet_interface_streams::InPlace`). The user names only
//! the connection; what it reads there it takes with RECEIVE, and what it
//! writes it gives with SEND. Received octets are shown while the name
//! names a connection on a slot, until TCP closes it; the room to write
//! only while the user may still SEND, and STATUS's answer only for a
//! connection the user holds and has not aborted, as a STATUS call is
//! answered.

use fictionet_core::pool::Id;

use crate::{Memory, Sockets, Writing, streams};

impl<M: Memory> Sockets<M> {
    /// The slot of a connection the user holds and has not aborted.
    pub(crate) fn held_slot(&self, connection: Id) -> Option<Id> {
        if matches!(self.writing_of(connection), Writing::Aborted) {
            return None;
        }
        self.slot_of(connection)
    }

    /// The octets ready to read on `connection`, where they sit in its
    /// receive buffer in `tcp`, in order (RFC 9293 3.9.1.3).
    pub fn readable<'t, T: streams::InPlace<Id>>(
        &self,
        tcp: &'t T,
        connection: Id,
    ) -> (&'t [u8], &'t [u8]) {
        match self.slot_of(connection) {
            Some(slot) => tcp.readable(&slot),
            None => (&[], &[]),
        }
    }

    /// The first part of the octets ready to read on `connection`, to read
    /// and change in place.
    pub fn readable_front_mut<'t, T: streams::InPlace<Id>>(
        &self,
        tcp: &'t mut T,
        connection: Id,
    ) -> Option<&'t mut [u8]> {
        match self.slot_of(connection) {
            Some(slot) => tcp.readable_front_mut(&slot),
            None => None,
        }
    }

    /// Where the octets of the next SEND on `connection` go, while the user
    /// may still SEND on it: none after its CLOSE ("error: connection
    /// closing", RFC 9293 3.10.2).
    pub fn writable_front_mut<'t, T: streams::InPlace<Id>>(
        &self,
        tcp: &'t mut T,
        connection: Id,
    ) -> Option<&'t mut [u8]> {
        if !matches!(self.writing_of(connection), Writing::Open) {
            return None;
        }
        match self.slot_of(connection) {
            Some(slot) => tcp.writable_front_mut(&slot),
            None => None,
        }
    }

    /// How many octets are ready to read on `connection`.
    pub fn ready<T: streams::InPlace<Id>>(&self, tcp: &T, connection: Id) -> u64 {
        match self.slot_of(connection) {
            Some(slot) => tcp.ready(&slot),
            None => 0,
        }
    }

    /// How many more octets a SEND on `connection` can give now: none after
    /// its CLOSE.
    pub fn room<T: streams::InPlace<Id>>(&self, tcp: &T, connection: Id) -> usize {
        if !matches!(self.writing_of(connection), Writing::Open) {
            return 0;
        }
        match self.slot_of(connection) {
            Some(slot) => tcp.room(&slot),
            None => 0,
        }
    }

    /// STATUS's answer for `connection` as it stands (RFC 9293 3.9.1.5),
    /// read with no call; none for a name that names no connection the user
    /// holds.
    pub fn status_now<T: streams::InPlace<Id, Info = M::Info>>(
        &self,
        tcp: &T,
        connection: Id,
    ) -> Option<M::Info> {
        match self.held_slot(connection) {
            Some(slot) => tcp.status(&slot),
            None => None,
        }
    }
}
