//! Local key-share preparation before a hello (RFC 8446 sections 4.1 and 4.2.8).

use alloc::{vec, vec::Vec};
use fictionet_core::Generator;

use crate::control::{Connection, Output};
use crate::delivery::Receive;
use crate::read::Read;
use crate::send::SendState;
use crate::transport::{Session, Transport};
use crate::write::Write;

/// Produce an owned private key for a configured group from a fresh draw.
pub trait PrivateShare<K> {
    /// Derive the private key using the group's key-generation rules.
    fn private_key(&self, group: u16, fresh: &[u8; 64]) -> K;
}

/// The endpoint's current handshake phase.
pub enum Phase {
    /// Waiting for the first ClientHello to be sent or received.
    Start,
    /// The server owes its first response to a ClientHello.
    AnswerHello,
    /// A HelloRetryRequest requires another ClientHello.
    RetryHello,
    /// The server owes EncryptedExtensions.
    EncryptedExtensions,
    /// The server chooses its authentication path.
    ServerAuth,
    /// The server owes its Certificate.
    ServerCertificate,
    /// The server owes its CertificateVerify.
    ServerVerify,
    /// The server owes its Finished.
    ServerFinished,
    /// The client can start its handshake flight.
    ClientStart,
    /// The client owes its Certificate.
    ClientCertificate,
    /// The client owes its CertificateVerify.
    ClientVerify,
    /// The client owes its Finished.
    ClientFinished,
    /// Both initial Finished messages are committed.
    Connected,
}

impl Phase {
    fn can_prepare_share(&self) -> bool {
        matches!(self, Self::Start | Self::RetryHello | Self::AnswerHello)
    }
}

struct ShareSlot<K> {
    group: u16,
    key: Option<K>,
}

/// Prepared private keys in fixed slots allocated from the configured groups.
/// The index array preserves preparation order when replacing a private key.
pub struct Shares<K> {
    slots: Vec<ShareSlot<K>>,
    order: Vec<usize>,
    prepared: usize,
}

impl<K> Shares<K> {
    /// Allocate one stable slot per configured group before receiving input.
    pub fn new(groups: &[u16]) -> Self {
        let mut slots = Vec::with_capacity(groups.len());
        let mut index = 0;
        while index < groups.len() {
            slots.push(ShareSlot {
                group: groups[index],
                key: None,
            });
            index += 1;
        }
        Self {
            slots,
            order: vec![0; groups.len()],
            prepared: 0,
        }
    }

    fn slot(&self, group: u16) -> Option<usize> {
        let mut index = 0;
        let mut found = None;
        while index < self.slots.len() {
            if self.slots[index].group == group {
                found = Some(index);
                index = self.slots.len();
            } else {
                index += 1;
            }
        }
        found
    }

    /// Retrieve a prepared private key by its named group.
    pub fn get(&self, group: u16) -> Option<&K> {
        let Some(index) = self.slot(group) else {
            return None;
        };
        match &self.slots[index].key {
            Some(key) => Some(key),
            None => None,
        }
    }

    fn position(&self, slot: usize) -> usize {
        let mut index = 0;
        let mut found = self.prepared;
        while index < self.prepared {
            if self.order[index] == slot {
                found = index;
                index = self.prepared;
            } else {
                index += 1;
            }
        }
        found
    }

    fn store(&mut self, slot: usize, key: K) {
        let mut index = self.position(slot);
        if index == self.prepared {
            self.prepared += 1;
        }
        while index + 1 < self.prepared {
            self.order[index] = self.order[index + 1];
            index += 1;
        }
        self.order[index] = slot;
        self.slots[slot].key = Some(key);
    }
}

/// One entropy block per logical TLS draw, using the core generator.
/// The next block index is the endpoint's entropy counter.
pub struct Draws<G> {
    generator: G,
    seed: [u8; 32],
    next: u64,
}

impl<G: Generator> Draws<G> {
    /// Start the independent draw sequence for one connection.
    pub fn new(generator: G, seed: [u8; 32]) -> Self {
        Self {
            generator,
            seed,
            next: 0,
        }
    }

    fn draw(&mut self) -> Option<[u8; 64]> {
        if self.next == u64::MAX {
            return None;
        }
        let block = self.generator.block(&self.seed, self.next);
        self.next += 1;
        Some(block)
    }
}

/// The hello phase, prepared TLS group keys, and the endpoint's entropy draws.
pub struct HelloState<G, K> {
    /// The current handshake phase.
    pub phase: Phase,
    /// Group keys held until hello negotiation commits.
    pub shares: Shares<K>,
    /// Connection entropy used for local protocol actions.
    pub draws: Draws<G>,
}

impl<G: Generator, K> HelloState<G, K> {
    fn prepare<S: PrivateShare<K>>(&mut self, service: &S, group: u16) -> bool {
        if !self.phase.can_prepare_share() {
            return false;
        }
        let Some(slot) = self.shares.slot(group) else {
            return false;
        };
        let Some(fresh) = self.draws.draw() else {
            return false;
        };
        self.shares.store(slot, service.private_key(group, &fresh));
        true
    }
}

type ShareDirections<A, G, K> = Write<A, Read<A, Receive<SendState<HelloState<G, K>>>>>;

impl<B, A, G: Generator, K, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, ShareDirections<A, G, K>>, P, T>, Output<E>, N>
{
    /// Prepare or replace a key share, consuming one entropy block and no
    /// output slots. Refusal preserves the endpoint and its entropy index.
    pub fn prepare_share<S: PrivateShare<K>>(&mut self, service: &S, group: u16) -> bool {
        let Some(session) = self.live_mut() else {
            return false;
        };
        session
            .state
            .state
            .state
            .state
            .handshake
            .handshake
            .prepare(service, group)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct DrawIndex;

    impl Generator for DrawIndex {
        fn block(&self, _: &[u8; 32], counter: u64) -> [u8; 64] {
            let mut out = [0; 64];
            out[..8].copy_from_slice(&counter.to_be_bytes());
            out
        }
    }

    impl PrivateShare<u64> for DrawIndex {
        fn private_key(&self, _: u16, fresh: &[u8; 64]) -> u64 {
            u64::from_be_bytes(fresh[..8].try_into().unwrap())
        }
    }

    fn hello() -> HelloState<DrawIndex, u64> {
        HelloState {
            phase: Phase::Start,
            shares: Shares::new(&[29, 23, 29]),
            draws: Draws::new(DrawIndex, [0; 32]),
        }
    }

    #[test]
    fn replacement_keeps_the_slot_and_moves_its_index_to_the_end() {
        let mut state = hello();
        assert!(state.prepare(&DrawIndex, 29));
        assert!(state.prepare(&DrawIndex, 23));
        let preceding_key = core::ptr::from_ref(state.shares.get(23).unwrap());
        assert_eq!(&state.shares.order[..2], [0, 1]);
        assert!(state.prepare(&DrawIndex, 29));
        assert_eq!(&state.shares.order[..2], [1, 0]);
        assert_eq!(state.shares.prepared, 2);
        assert_eq!(state.shares.slots[2].key, None);
        assert_eq!(state.shares.get(29), Some(&2));
        assert_eq!(state.shares.get(23), Some(&1));
        assert_eq!(
            core::ptr::from_ref(state.shares.get(23).unwrap()),
            preceding_key
        );
        assert_eq!(state.draws.next, 3);
    }

    #[test]
    fn each_refusal_preserves_share_order_and_entropy() {
        let mut state = hello();
        assert!(!state.prepare(&DrawIndex, 42));
        assert_eq!(state.draws.next, 0);
        state.phase = Phase::Connected;
        assert!(!state.prepare(&DrawIndex, 29));
        assert_eq!(state.draws.next, 0);
        state.phase = Phase::RetryHello;
        state.draws.next = u64::MAX - 1;
        assert!(state.prepare(&DrawIndex, 23));
        assert!(!state.prepare(&DrawIndex, 23));
        assert!(!state.prepare(&DrawIndex, 29));
        assert_eq!(state.draws.next, u64::MAX);
        assert_eq!(state.shares.prepared, 1);
        assert_eq!(state.shares.get(23), Some(&(u64::MAX - 1)));
        assert_eq!(state.shares.get(29), None);
    }
}
