//! A connection moves at most one item per port on one turn.
use crate::{Scheme, connection::Connection};
use fictionet_core::Time;
use fictionet_net::OwnedNet;

pub trait Channel: Sized {
    type Config;
    const SCHEME: Scheme;
    fn new(config: &Self::Config) -> Option<Self>;
    fn serves(&self, host: &str) -> bool;
    fn transfer(
        &mut self,
        wire: &mut Connection,
        net: &mut OwnedNet,
        now: Time,
        credit: bool,
    ) -> Option<bool>;
    fn flushed(&self) -> bool;
}

impl Channel for () {
    type Config = ();
    const SCHEME: Scheme = Scheme::Http;

    fn new((): &()) -> Option<Self> {
        Some(())
    }
    fn serves(&self, _: &str) -> bool {
        true
    }
    fn transfer(
        &mut self,
        wire: &mut Connection,
        net: &mut OwnedNet,
        now: Time,
        credit: bool,
    ) -> Option<bool> {
        let mut moved = if wire.socket.command_room()
            && let Some(command) = wire.engine.give_below()
        {
            wire.socket.take(command).ok()?;
            true
        } else {
            false
        };
        moved |= wire.move_tcp(net, credit);
        if credit && let Some(event) = wire.socket.give() {
            wire.engine.take_below(now, event).ok()?;
            moved = true;
        }
        Some(moved)
    }
    fn flushed(&self) -> bool {
        true
    }
}

#[cfg(feature = "rustls")]
mod secure;
#[cfg(feature = "rustls")]
pub use secure::Https;
