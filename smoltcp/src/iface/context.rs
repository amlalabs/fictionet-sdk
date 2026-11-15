//! Explicit address, clock, and sequence number source.

use crate::time::Instant;
use crate::wire::{IpAddress, IpEndpoint, TcpSeqNumber};
use fictionet_core::Stream;

/// Picks a connection's sequence number using the caller's stream.
pub type InitialSeq = fn(IpEndpoint, IpEndpoint, Instant, &mut Stream) -> u32;

pub struct Config<I = InitialSeq> {
    pub ip_addr: IpAddress,
    pub initial_seq: I,
}

pub struct Context<I = InitialSeq> {
    pub(crate) mtu: usize,
    pub(crate) now: Instant,
    initial_seq: I,
    pub(crate) ip_addr: IpAddress,
}

impl<I> Context<I> {
    pub fn new(config: Config<I>, mtu: usize, now: Instant) -> Option<Self> {
        if !(config.ip_addr.is_unicast() || config.ip_addr.is_unspecified()) || mtu < 60 {
            return None;
        }
        Some(Self {
            mtu,
            now,
            initial_seq: config.initial_seq,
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
    pub fn has_ip_addr(&self, addr: impl Into<IpAddress>) -> bool {
        self.ip_addr == addr.into()
    }
}

impl<I: FnMut(IpEndpoint, IpEndpoint, Instant, &mut Stream) -> u32> Context<I> {
    pub(crate) fn initial_seq(
        &mut self,
        local: IpEndpoint,
        remote: IpEndpoint,
        stream: &mut Stream,
    ) -> TcpSeqNumber {
        TcpSeqNumber((self.initial_seq)(local, remote, self.now, stream) as i32)
    }
}
