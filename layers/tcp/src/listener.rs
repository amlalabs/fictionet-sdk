//! The host's listener records: a port and bound a passive OPEN listens
//! on, kept by the host outside the rows, so the port keeps listening
//! while its rows are connections (Linux keeps a listening socket apart
//! from the connections it accepts).

use fictionet_core::layer::Rows;
use fictionet_proto_tcp::segment::Network;

use crate::conn::{Bound, Opened, State};
use crate::memory::Memory;
use crate::{CallError, Tcp, bound_to_peer, bounds_equal, bounds_overlap};

/// Default number of listener records.
pub const LISTENERS: usize = 32;

/// A listener the host keeps.
///
/// It listens while a row it opened is open (in LISTEN, in a handshake,
/// or the connection a SYN made of it); a SYN it has no row in LISTEN for
/// gets a SYN cookie made from what such a row offers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Listener {
    /// The local port; 0 for a free record.
    pub port: u16,
    /// The local address it takes connections for.
    pub bound: Bound,
}

/// A free listener record.
pub const NO_LISTENER: Listener = Listener {
    port: 0,
    bound: Bound::Any,
};

impl Default for Listener {
    fn default() -> Self {
        NO_LISTENER
    }
}

impl<M: Memory> Tcp<M> {
    /// A row the listener on `(port, bound)` opened that is still open.
    fn listener_row(&self, port: u16, bound: Bound) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at)
                && matches!(row.incarnation.opened, Opened::Passive)
                && !matches!(row.incarnation.state, State::Closed | State::TimeWait)
                && (row.incarnation.ends.local_port == port)
                && bounds_equal(row.bound, bound)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// Whether a row the listener on `(port, bound)` opened is still open.
    fn listener_live(&self, port: u16, bound: Bound) -> bool {
        self.listener_row(port, bound).is_some()
    }

    /// Frees every record no open row keeps.
    fn prune_listeners(&mut self) {
        let mut i = 0;
        while i < self.listeners.as_ref().len() {
            let l = self.listeners.as_ref()[i];
            if (l.port != 0) && !self.listener_live(l.port, l.bound) {
                self.listeners.as_mut()[i] = NO_LISTENER;
            }
            i += 1;
        }
    }

    /// A row of the listener that takes a segment from `network` to
    /// `destination_port`, the listener's record freed when no row keeps
    /// it.
    pub(crate) fn listener_of_peer(
        &mut self,
        network: &Network,
        destination_port: u16,
    ) -> Option<usize> {
        let mut i = 0;
        while i < self.listeners.as_ref().len() {
            let l = self.listeners.as_ref()[i];
            if (l.port == destination_port) && (l.port != 0) && bound_to_peer(l.bound, network) {
                if let Some(at) = self.listener_row(l.port, l.bound) {
                    return Some(at);
                }
                self.listeners.as_mut()[i] = NO_LISTENER;
            }
            i += 1;
        }
        None
    }

    /// Whether a listener other than one on exactly `(port, bound)` holds
    /// an overlapping bound of `port` (RFC 9293 MUST-42).
    pub(crate) fn listener_conflicts(&self, port: u16, bound: Bound) -> bool {
        let mut i = 0;
        while i < self.listeners.as_ref().len() {
            let l = self.listeners.as_ref()[i];
            if (l.port == port)
                && (l.port != 0)
                && bounds_overlap(l.bound, bound)
                && !bounds_equal(l.bound, bound)
                && self.listener_live(l.port, l.bound)
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether the row at `at` in LISTEN has its listener's record.
    pub(crate) fn listen_admitted(&self, at: usize) -> bool {
        let Some(row) = self.rows.row(at) else {
            return true;
        };
        let (port, bound) = (row.incarnation.ends.local_port, row.bound);
        let mut i = 0;
        while i < self.listeners.as_ref().len() {
            let l = self.listeners.as_ref()[i];
            if (l.port == port) && bounds_equal(l.bound, bound) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The checked part of a passive OPEN for the row at `at`, already in
    /// LISTEN: it joins the listener on its port and bound as an accept
    /// slot, or starts that listener's record.
    ///
    /// # Errors
    ///
    /// `PortInUse` when another listener holds an overlapping bound of the
    /// port (MUST-42); `InsufficientResources` when every record is taken.
    pub fn admit_listen(&mut self, at: usize) -> Result<(), CallError> {
        let Some(row) = self.rows.row(at) else {
            return Err(CallError::InsufficientResources);
        };
        let l = Listener {
            port: row.incarnation.ends.local_port,
            bound: row.bound,
        };
        if self.listener_conflicts(l.port, l.bound) || self.listen_conflicts(at, l.port, l.bound) {
            return Err(CallError::PortInUse);
        }
        let capacity = self.listeners.as_ref().len();
        let mut free = capacity;
        let mut exists = false;
        let mut i = 0;
        while i < capacity && !exists {
            let r = self.listeners.as_ref()[i];
            exists = (r.port == l.port) && bounds_equal(r.bound, l.bound);
            if (r.port == 0) & (free == capacity) {
                free = i;
            }
            i += 1;
        }
        if exists {
            return Ok(());
        }
        if free == capacity {
            self.prune_listeners();
            let mut i = 0;
            while i < capacity && free == capacity {
                if self.listeners.as_ref()[i].port == 0 {
                    free = i;
                }
                i += 1;
            }
        }
        if free == capacity {
            return Err(CallError::InsufficientResources);
        }
        self.listeners.as_mut()[free] = l;
        Ok(())
    }

    fn row_listens(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => matches!(row.incarnation.state, State::Listen),
            None => false,
        }
    }

    /// The row in LISTEN or connection for a segment from `network` to
    /// `destination_port` from `source_port`, as `find_for` has it, with
    /// each row in LISTEN it meets admitted to its listener first: a row
    /// whose listener conflicts closes, as its passive OPEN is refused. A
    /// row with every record taken listens on with no record.
    pub(crate) fn find_admitted(
        &mut self,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        loop {
            let Some(at) = self.find_for(network, source_port, destination_port) else {
                return None;
            };
            if !self.row_listens(at)
                || self.listen_admitted(at)
                || !matches!(self.admit_listen(at), Err(CallError::PortInUse))
            {
                return Some(at);
            }
            let Some(row) = self.rows.row_mut(at) else {
                return None;
            };
            row.close_row();
        }
    }
}
