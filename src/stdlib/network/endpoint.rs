//! Mounts staged transports directly on a standalone wire.

use fictionet::run::fabric::MachineHandle;
use fictionet::{Cx, End};

/// A staged machine and its wire, ready to publish.
pub struct Prepared {
    pub(crate) machine: MachineHandle,
    pub(crate) inner: Option<End>,
}

impl Prepared {
    /// Publishes the machine in the caller's run.
    pub fn start(self, fcx: &Cx) {
        fcx.spawn_step(move |cx| fictionet::run::fabric::RunHost::mount(cx, self));
    }
}

impl Drop for Prepared {
    fn drop(&mut self) {
        self.machine.discard_pending();
    }
}
