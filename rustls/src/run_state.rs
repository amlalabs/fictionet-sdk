//! What changes during a run, held apart from the configs.
//!
//! A config is fixed for the run, so a connection and its fork share it. The
//! random stream, the clock, the session stores and the ticketer change as
//! connections use them. They belong to the world the connections run in,
//! which keeps them in one [`RunState`] and hands it in on each call that
//! reads input or writes handshake data. A fork of the world forks the run
//! state once, beside the connections that use it.

use alloc::boxed::Box;
use pki_types::UnixTime;

use crate::client::ClientSessionStore;
use crate::crypto::SecureRandom;
use crate::server::{ProducesTickets, StoresServerSessions};

/// What a connection's step reads and changes beyond the connection itself.
#[derive(Debug)]
pub struct RunState {
    /// The random stream every random value of the step is drawn from:
    /// hello randoms, key shares, signature salts, ticket nonces.
    pub random: Box<dyn SecureRandom>,
    /// The time now. The caller moves it on between steps.
    pub now: UnixTime,
    /// The server's session store, which stateful resumption reads and a
    /// TLS 1.3 resumption takes its session out of.
    pub server_sessions: Box<dyn StoresServerSessions>,
    /// The server's ticketer. A server whose ticketer is enabled seals its
    /// sessions into tickets instead of storing them.
    pub ticketer: Box<dyn ProducesTickets>,
    /// The client's session store, used when the client config enables
    /// resumption.
    pub client_sessions: Box<dyn ClientSessionStore>,
}

impl RunState {
    /// A run state with `random` and `now`, which stores no sessions and
    /// issues no tickets. Set the stores and the ticketer to resume.
    pub fn new(random: Box<dyn SecureRandom>, now: UnixTime) -> Self {
        Self {
            random,
            now,
            server_sessions: Box::new(crate::server::NoServerSessionStorage {}),
            ticketer: Box::new(crate::server::handy::NeverProducesTickets {}),
            client_sessions: Box::new(crate::client::handy::NoClientSessionStorage),
        }
    }
}

impl fictionet_buf::Fork for RunState {
    /// A copy that goes on as the original would: the stream at the same
    /// place, the same time, and copies of the stores and the ticketer.
    fn fork(&self) -> Self {
        Self {
            random: self.random.fork(),
            now: self.now,
            server_sessions: self.server_sessions.fork(),
            ticketer: self.ticketer.fork(),
            client_sessions: self.client_sessions.fork(),
        }
    }
}

/// A run for tests: the system's randomness and clock, and both session
/// stores in memory.
#[cfg(all(test, feature = "ring"))]
pub(crate) fn test_state() -> RunState {
    RunState {
        server_sessions: Box::new(crate::server::ServerSessionMemoryCache::new(256)),
        client_sessions: Box::new(crate::client::ClientSessionMemoryCache::new(256)),
        ..test_state_without_sessions()
    }
}

/// A run for tests that stores no sessions and issues no tickets.
#[cfg(all(test, feature = "ring"))]
pub(crate) fn test_state_without_sessions() -> RunState {
    RunState::new(Box::new(crate::crypto::ring::Ring), UnixTime::now())
}
