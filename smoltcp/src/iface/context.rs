//! Explicit address, clock, and seeded randomness for TCP sockets.

use crate::rand::Rand;
use crate::time::Instant;
use crate::wire::{IpAddress, IpEndpoint, TcpSeqNumber};

#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub ip_addr: IpAddress,
    pub random_seed: u64,
}

#[derive(Clone, Debug)]
pub struct Context {
    mtu: usize,
    now: Instant,
    rand: Rand,
    ip_addr: IpAddress,
}

impl Context {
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

    pub fn set_now(&mut self, now: Instant) {
        self.now = now;
    }

    pub fn now(&self) -> Instant {
        self.now
    }

    pub(crate) fn ip_mtu(&self) -> usize {
        self.mtu
    }

    pub(crate) fn initial_seq(&mut self, _: IpEndpoint, _: IpEndpoint) -> TcpSeqNumber {
        TcpSeqNumber(self.rand.rand_u32() as i32)
    }

    pub fn has_ip_addr(&self, addr: impl Into<IpAddress>) -> bool {
        self.ip_addr == addr.into()
    }
}
