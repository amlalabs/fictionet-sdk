//! What a transport's proc keeps charged to its own node, and the random
//! stream it lends its stack: shared by the procs of TCP connections and
//! UDP sockets.

use fictionet::world::{Charge, Env};
use fictionet_buf::Fork;

/// A resizable reservation for the bytes a transport retains.
#[derive(Default, Fork, PartialEq, Eq, Hash)]
pub(crate) struct Charges(Option<Charge>);

impl Charges {
    pub(crate) fn bytes(&self) -> usize {
        self.0.as_ref().map_or(0, Charge::bytes)
    }

    /// Combine a paid inbox transfer with the reservation already held here.
    pub(crate) fn absorb<S, P>(&mut self, env: &mut Env<'_, S, P>, charge: Charge) {
        match &mut self.0 {
            Some(held) => assert!(
                env.absorb(held, charge).is_ok(),
                "an inbox payment belongs to the receiving proc"
            ),
            None => self.0 = Some(charge),
        }
    }

    pub(crate) fn cover<S, P>(&mut self, env: &mut Env<'_, S, P>, bytes: usize) -> bool {
        self.cover_room(&mut env.room(), bytes)
    }

    pub(crate) fn cover_room(
        &mut self,
        room: &mut fictionet::world::Room<'_>,
        bytes: usize,
    ) -> bool {
        if bytes <= self.bytes() {
            return true;
        }
        match &mut self.0 {
            Some(charge) => room.resize(charge, bytes),
            None => {
                self.0 = room.charge(bytes);
                self.0.is_some()
            }
        }
    }

    pub(crate) fn release<S, P>(&mut self, env: &mut Env<'_, S, P>, bytes: usize) {
        self.release_room(&mut env.room(), bytes);
    }

    pub(crate) fn release_room(&mut self, room: &mut fictionet::world::Room<'_>, bytes: usize) {
        if bytes == 0 {
            if let Some(charge) = self.0.take() {
                room.release(charge);
            }
        } else if let Some(charge) = &mut self.0 {
            if bytes < charge.bytes() {
                let _ = room.resize(charge, bytes);
            }
        }
    }
}

/// Each charge names its node to the basis.
impl fictionet::world::Rebase for Charges {
    fn rebase(&mut self, basis: &mut fictionet::world::Basis) {
        self.0.rebase(basis);
    }
}
