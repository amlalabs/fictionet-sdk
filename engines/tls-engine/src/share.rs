//! Local key-share preparation before a hello (RFC 8446 sections 4.1 and 4.2.8).

use alloc::{vec, vec::Vec};
use fictionet_core::{Generator, Stream};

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
    /// Waiting for the first `ClientHello` to be sent or received.
    Start,
    /// The server owes its first response to a `ClientHello`.
    AnswerHello,
    /// A `HelloRetryRequest` requires another `ClientHello`.
    RetryHello,
    /// The server owes `EncryptedExtensions`.
    EncryptedExtensions,
    /// The server chooses its authentication path.
    ServerAuth,
    /// The server owes its Certificate.
    ServerCertificate,
    /// The server owes its `CertificateVerify`.
    ServerVerify,
    /// The server owes its Finished.
    ServerFinished,
    /// The client can start its handshake flight.
    ClientStart,
    /// The client owes its Certificate.
    ClientCertificate,
    /// The client owes its `CertificateVerify`.
    ClientVerify,
    /// The client owes its Finished.
    ClientFinished,
    /// Both initial Finished messages are committed.
    Connected,
}

impl Phase {
    const fn can_prepare_share(&self) -> bool {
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
    #[must_use]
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
    #[must_use]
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

    /// Move a prepared slot's index from its place in the order to the end.
    fn move_to_end(&mut self, slot: usize) {
        let mut index = self.position(slot);
        let prepared = self.prepared;
        let order = &mut self.order;
        while index + 1 < prepared {
            order[index] = order[index + 1];
            index += 1;
        }
        order[index] = slot;
    }

    /// Put a slot that holds no key at the end of the order.
    fn append(&mut self, slot: usize) {
        self.order[self.prepared] = slot;
        self.prepared += 1;
    }

    /// Store a key in its slot. A first key appends the slot to the order
    /// without a scan; a replacement moves the slot's index to the end.
    fn store(&mut self, slot: usize, key: K) {
        if self.slots[slot].key.is_none() {
            self.append(slot);
        } else {
            self.move_to_end(slot);
        }
        self.slots[slot].key = Some(key);
    }
}

/// The connection's entropy source. It owns its position: each call returns
/// the next 64-octet block, one block per logical TLS draw, and the engine
/// keeps no draw counter of its own.
pub trait Entropy {
    /// The next block of the connection's entropy.
    fn draw(&mut self) -> [u8; 64];
}

/// Core's keystream as a TLS entropy source, one 64-octet block per draw.
impl<G: Generator> Entropy for Stream<G> {
    fn draw(&mut self) -> [u8; 64] {
        let mut block = [0; 64];
        self.fill(&mut block);
        block
    }
}

/// The hello phase, prepared TLS group keys, and the endpoint's entropy.
pub struct HelloState<R, K> {
    /// The current handshake phase.
    pub phase: Phase,
    /// Group keys held until hello negotiation commits.
    pub shares: Shares<K>,
    /// Connection entropy used for local protocol actions.
    pub entropy: R,
}

impl<R: Entropy, K> HelloState<R, K> {
    fn prepare<S: PrivateShare<K>>(&mut self, service: &S, group: u16) -> bool {
        if !self.phase.can_prepare_share() {
            return false;
        }
        let Some(slot) = self.shares.slot(group) else {
            return false;
        };
        let fresh = self.entropy.draw();
        self.shares.store(slot, service.private_key(group, &fresh));
        true
    }
}

type ShareDirections<A, R, K> = Write<A, Read<A, Receive<SendState<HelloState<R, K>>>>>;

impl<B, A, R: Entropy, K, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, ShareDirections<A, R, K>>, P, T>, Output<E>, N>
{
    /// Prepare or replace a key share, consuming one entropy block and no
    /// output slots. Refusal preserves the endpoint and draws nothing.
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

    /// A source whose block carries the number of draws before it.
    struct Counting {
        drawn: u64,
    }

    impl Entropy for Counting {
        fn draw(&mut self) -> [u8; 64] {
            let mut out = [0; 64];
            out[..8].copy_from_slice(&self.drawn.to_be_bytes());
            self.drawn += 1;
            out
        }
    }

    struct FirstWord;

    impl PrivateShare<u64> for FirstWord {
        fn private_key(&self, _: u16, fresh: &[u8; 64]) -> u64 {
            u64::from_be_bytes(fresh[..8].try_into().unwrap())
        }
    }

    fn hello() -> HelloState<Counting, u64> {
        HelloState {
            phase: Phase::Start,
            shares: Shares::new(&[29, 23, 29]),
            entropy: Counting { drawn: 0 },
        }
    }

    #[test]
    fn first_keys_append_in_preparation_order() {
        let mut state = hello();
        assert!(state.prepare(&FirstWord, 23));
        assert!(state.prepare(&FirstWord, 29));
        assert_eq!(&state.shares.order[..2], [1, 0]);
        assert_eq!(state.shares.prepared, 2);
        assert_eq!(state.shares.get(23), Some(&0));
        assert_eq!(state.shares.get(29), Some(&1));
    }

    #[test]
    fn replacement_keeps_the_slot_and_moves_its_index_to_the_end() {
        let mut state = hello();
        assert!(state.prepare(&FirstWord, 29));
        assert!(state.prepare(&FirstWord, 23));
        let preceding_key = core::ptr::from_ref(state.shares.get(23).unwrap());
        assert_eq!(&state.shares.order[..2], [0, 1]);
        assert!(state.prepare(&FirstWord, 29));
        assert_eq!(&state.shares.order[..2], [1, 0]);
        assert_eq!(state.shares.prepared, 2);
        assert_eq!(state.shares.slots[2].key, None);
        assert_eq!(state.shares.get(29), Some(&2));
        assert_eq!(state.shares.get(23), Some(&1));
        assert_eq!(
            core::ptr::from_ref(state.shares.get(23).unwrap()),
            preceding_key
        );
        assert_eq!(state.entropy.drawn, 3);
    }

    #[test]
    fn each_refusal_preserves_share_order_and_draws_nothing() {
        let mut state = hello();
        assert!(!state.prepare(&FirstWord, 42));
        assert_eq!(state.entropy.drawn, 0);
        state.phase = Phase::Connected;
        assert!(!state.prepare(&FirstWord, 29));
        assert_eq!(state.entropy.drawn, 0);
        assert_eq!(state.shares.prepared, 0);
        assert_eq!(state.shares.get(29), None);
    }

    #[test]
    fn the_engine_does_not_refuse_at_the_source_position() {
        let mut state = hello();
        state.phase = Phase::RetryHello;
        state.entropy.drawn = u64::MAX - 1;
        assert!(state.prepare(&FirstWord, 23));
        assert_eq!(state.shares.get(23), Some(&(u64::MAX - 1)));
        assert_eq!(state.entropy.drawn, u64::MAX);
    }
}
