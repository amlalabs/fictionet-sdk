//! Token version binding on the production cache and authenticated token codec.
//!
//! Every order of four calls may issue three distinct tokens, take either wire
//! version, or present any issued token under either version. The key contains
//! the cache's slots, queues and free order and every issued token. No clock
//! advances: token decoding here checks authentication, not token expiry.

use bytes::Bytes;
use quinn_proto::crypto::{CryptoError, HandshakeTokenKey};
use quinn_proto::{TokenCacheSnapshot, TokenMemoryCache, TokenStore, token_explore};
use ring::hkdf;

use crate::{Model, StateKey};

/// A deliberately wrong part, or the production behavior.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Policy {
    /// The production cache and version-authenticated key.
    Production,
    /// A token store puts every version in the same namespace.
    WithoutClientVersion,
    /// A token store puts each taken token back.
    WithoutRemoval,
    /// A handshake key ignores the authenticated version argument.
    WithoutServerVersion,
}

/// The token cache and codec through every order of a bounded number of calls.
pub struct Tokens {
    /// The part plugged into the public token interfaces.
    pub policy: Policy,
    /// Also reject successful validation to demonstrate reachability.
    pub no_validation: bool,
}

struct Store {
    cache: TokenMemoryCache,
    policy: Policy,
}

impl TokenStore for Store {
    fn insert(&self, server: &str, version: u32, token: Bytes) {
        let version = if self.policy == Policy::WithoutClientVersion {
            1
        } else {
            version
        };
        self.cache.insert(server, version, token);
    }

    fn take(&self, server: &str, version: u32) -> Option<Bytes> {
        let version = if self.policy == Policy::WithoutClientVersion {
            1
        } else {
            version
        };
        let token = self.cache.take(server, version);
        if self.policy == Policy::WithoutRemoval
            && let Some(token) = &token
        {
            self.cache.insert(server, version, token.clone());
        }
        token
    }
}

struct KeyMaterial {
    key: hkdf::Prk,
    omit_version: bool,
}

impl HandshakeTokenKey for KeyMaterial {
    fn seal(
        &self,
        nonce: &[u8],
        data: &mut [u8],
        additional: &[u8],
    ) -> Result<[u8; 16], CryptoError> {
        self.key.seal(
            nonce,
            data,
            if self.omit_version { &[] } else { additional },
        )
    }

    fn open<'a>(
        &self,
        nonce: &[u8],
        data: &'a mut [u8],
        additional: &[u8],
    ) -> Result<&'a mut [u8], CryptoError> {
        self.key.open(
            nonce,
            data,
            if self.omit_version { &[] } else { additional },
        )
    }
}

/// The actual cache together with the issuer's and receiver's knowledge.
pub struct State {
    store: Store,
    issued: Vec<(u32, Vec<u8>)>,
    taken: Vec<bool>,
    calls: u8,
    validated: bool,
    fault: Option<Violation>,
}

/// All mutable state in the cache and its environment.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    cache: TokenCacheSnapshot,
    issued: Vec<(u32, Vec<u8>)>,
    taken: Vec<bool>,
    calls: u8,
    validated: bool,
    fault: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            cache: self.store.cache.explore_snapshot(),
            issued: self.issued.clone(),
            taken: self.taken.clone(),
            calls: self.calls,
            validated: self.validated,
            fault: self.fault,
        }
    }

    fn clock(&self) -> u8 {
        0
    }
}

/// One call by the issuer, client, or an unconstrained token-bearing peer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Issue a new token in either version.
    Issue {
        /// The wire version under which the token is issued.
        version: u32,
        /// Either production token payload.
        kind: token_explore::Kind,
    },
    /// Ask the cache for either version.
    Take(u32),
    /// Present any issued token under either version.
    Receive { token: usize, version: u32 },
}

/// A property checked by the token version model.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// A client received a token issued under another wire version.
    ClientVersion,
    /// Authentication accepted a token under another wire version.
    ServerVersion,
    /// The cache returned the same issued token twice.
    TakenOnce,
    /// Versions together exceeded the per-server token limit.
    BoundedCount,
    /// Authentication succeeded, establishing reachability.
    NoValidation,
    /// The cache returned a token that was never issued.
    IssuedToken,
}

impl Tokens {
    fn material(&self) -> KeyMaterial {
        KeyMaterial {
            key: hkdf::Salt::new(hkdf::HKDF_SHA256, &[]).extract(&[17; 64]),
            omit_version: self.policy == Policy::WithoutServerVersion,
        }
    }
}

impl Model for Tokens {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            store: Store {
                cache: TokenMemoryCache::new(1, 2),
                policy: self.policy,
            },
            issued: Vec::new(),
            taken: Vec::new(),
            calls: 0,
            validated: false,
            fault: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.calls == 4 {
            return;
        }
        for version in [1, 0x6b33_43cf] {
            if state.issued.len() < 3 {
                for kind in [token_explore::Kind::Validation, token_explore::Kind::Retry] {
                    out.push(Choice::Issue { version, kind });
                }
            }
            out.push(Choice::Take(version));
            for token in 0..state.issued.len() {
                out.push(Choice::Receive { token, version });
            }
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.calls += 1;
        match choice {
            Choice::Issue { version, kind } => {
                let token = token_explore::issue(
                    &self.material(),
                    version,
                    state.issued.len() as u128,
                    kind,
                );
                state
                    .store
                    .insert("host", version, Bytes::copy_from_slice(&token));
                state.issued.push((version, token));
                state.taken.push(false);
            }
            Choice::Take(version) => {
                if let Some(token) = state.store.take("host", version) {
                    match state
                        .issued
                        .iter()
                        .position(|(_, issued)| issued.as_slice() == token.as_ref())
                    {
                        Some(index) if state.issued[index].0 != version => {
                            state.fault = Some(Violation::ClientVersion)
                        }
                        Some(index) if state.taken[index] => {
                            state.fault = Some(Violation::TakenOnce)
                        }
                        Some(index) => state.taken[index] = true,
                        None => state.fault = Some(Violation::IssuedToken),
                    }
                }
            }
            Choice::Receive { token, version } => {
                let (issued, bytes) = &state.issued[token];
                state.validated = token_explore::accepts(&self.material(), version, bytes);
                if state.validated && *issued != version {
                    state.fault = Some(Violation::ServerVersion);
                }
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        if let Some(fault) = state.fault {
            return Err(fault);
        }
        if state
            .store
            .cache
            .explore_snapshot()
            .entries
            .iter()
            .any(|entry| entry.tokens.len() > 2)
        {
            return Err(Violation::BoundedCount);
        }
        if self.no_validation && state.validated {
            return Err(Violation::NoValidation);
        }
        Ok(())
    }

    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn token_versions_and_controls() {
        let bounds = Bounds {
            states: 100_000,
            depth: 10,
        };
        let report = explore(
            &Tokens {
                policy: Policy::Production,
                no_validation: false,
            },
            bounds,
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report:?}");
        for (policy, expected, no_validation) in [
            (
                Policy::WithoutClientVersion,
                Violation::ClientVersion,
                false,
            ),
            (Policy::WithoutRemoval, Violation::TakenOnce, false),
            (
                Policy::WithoutServerVersion,
                Violation::ServerVersion,
                false,
            ),
            (Policy::Production, Violation::NoValidation, true),
        ] {
            let report = explore(
                &Tokens {
                    policy,
                    no_validation,
                },
                bounds,
            );
            assert!(
                matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                "{report:?}"
            );
        }
    }
}
