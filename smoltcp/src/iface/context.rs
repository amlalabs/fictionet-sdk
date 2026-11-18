//! Explicit address, clock, and seeded randomness for TCP sockets.

use crate::rand::Rand;
use crate::time::Instant;
use crate::wire::{IpAddress, IpEndpoint, TcpSeqNumber};

/// What a [`Context`] is made from.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// The host's own address: a unicast address, or the unspecified one.
    pub ip_addr: IpAddress,
    /// The seed of the generator that picks initial sequence numbers.
    pub random_seed: u64,
}

/// The host a socket runs on: its address, the MTU of its interface, the
/// current time and the generator for initial sequence numbers. Passed to
/// every socket call that needs one of them.
#[derive(Clone, Debug)]
pub struct Context {
    mtu: usize,
    now: Instant,
    rand: Rand,
    ip_addr: IpAddress,
}

impl Context {
    /// A context at time `now` for an interface with this IP MTU, in bytes.
    /// `None` if the address is neither unicast nor unspecified, or the MTU is
    /// under 60 bytes.
    #[must_use]
    pub fn new(config: Config, mtu: usize, now: Instant) -> Option<Self> {
        if !(config.ip_addr.is_unicast() || config.ip_addr.is_unspecified()) || mtu < 60 {
            return None;
        }
        Some(Self {
            mtu,
            now,
            rand: Rand::new(config.random_seed),
            ip_addr: config.ip_addr,
        })
    }

    /// Moves the clock to `now`.
    pub const fn set_now(&mut self, now: Instant) {
        self.now = now;
    }

    /// The current time.
    #[must_use]
    pub const fn now(&self) -> Instant {
        self.now
    }

    pub(crate) const fn ip_mtu(&self) -> usize {
        self.mtu
    }

    pub(crate) const fn initial_seq(&mut self, _: IpEndpoint, _: IpEndpoint) -> TcpSeqNumber {
        TcpSeqNumber::new(self.rand.rand_u32())
    }

    /// Whether `addr` is the host's own address.
    pub fn has_ip_addr(&self, addr: impl Into<IpAddress>) -> bool {
        self.ip_addr == addr.into()
    }
}
