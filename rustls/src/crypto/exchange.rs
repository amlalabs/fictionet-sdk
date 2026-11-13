use alloc::boxed::Box;
use core::ops::Deref;

use fictionet_buf::Fork;

use super::{ActiveKeyExchange, SharedSecret};
use crate::budget::crypto::{BytePayment, CryptoBox};
use crate::ffdhe_groups::FfdheGroup;
use crate::msgs::enums::NamedGroup;
use crate::{Error, SupportedProtocolVersion};

/// An active exchange whose concrete allocation and eventual shared
/// secret have been admitted before key generation begins.
#[derive(Fork)]
pub struct ActiveExchange {
    inner: CryptoBox<KeyExchange>,
    output: BytePayment,
}

impl ActiveExchange {
    /// Owns an admitted exchange and its shared-secret output payment.
    pub fn new(inner: CryptoBox<KeyExchange>, output: BytePayment) -> Self {
        Self { inner, output }
    }

    /// Completes the exchange without asking the budget after consuming it.
    pub fn complete(self, peer: &[u8]) -> Result<SharedSecret, Error> {
        let Self { inner, output } = self;
        inner.consume(|inner| inner.complete(peer, output))
    }

    /// Completes the exchange, applying the version's FFDHE padding rules.
    pub fn complete_for_tls_version(
        self,
        peer: &[u8],
        version: &SupportedProtocolVersion,
    ) -> Result<SharedSecret, Error> {
        let Self { inner, output } = self;
        inner.consume(|inner| inner.complete_for_tls_version(peer, version, output))
    }

    /// Completes the selected classical component of a hybrid exchange.
    pub fn complete_hybrid_component(self, peer: &[u8]) -> Result<SharedSecret, Error> {
        let Self { inner, output } = self;
        inner.consume(|inner| inner.complete_hybrid_component(peer, output))
    }
}

impl Deref for ActiveExchange {
    type Target = KeyExchange;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

/// A key exchange in progress, in one of the groups this crate builds with.
///
/// The set is closed, so an exchange is a plain value, and a connection
/// that holds one, waiting for its peer's share, forks with it.
#[derive(Fork)]
pub struct KeyExchange(Exchange);

#[derive(Fork)]
enum Exchange {
    #[cfg(feature = "ring")]
    Ecdh(super::ring::kx::KeyExchange),
    /// An exchange for the crate's tests, in a group these never are.
    #[cfg(any(all(test, feature = "std"), kani))]
    Test(fakes::FakeExchange),
}

/// Each arm of an exchange, named once.
macro_rules! each {
    ($value:expr, $exchange:pat => $body:expr) => {
        match $value {
            #[cfg(feature = "ring")]
            Exchange::Ecdh($exchange) => $body,
            #[cfg(any(all(test, feature = "std"), kani))]
            Exchange::Test($exchange) => $body,
        }
    };
}

impl KeyExchange {
    /// Our public key, to send to the peer.
    pub fn pub_key(&self) -> &[u8] {
        each!(self.0, ref exchange => exchange.pub_key())
    }

    /// The group of this exchange.
    pub fn group(&self) -> NamedGroup {
        each!(self.0, ref exchange => exchange.group())
    }

    /// The FFDHE group of this exchange, if it is one.
    pub fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        each!(self.0, ref exchange => exchange.ffdhe_group())
    }

    /// The classical part of a hybrid exchange: its group and key share.
    pub fn hybrid_component(&self) -> Option<(NamedGroup, &[u8])> {
        each!(self.0, ref exchange => exchange.hybrid_component())
    }
}

impl ActiveKeyExchange for KeyExchange {
    fn complete(
        self: Box<Self>,
        peer_pub_key: &[u8],
        output: BytePayment,
    ) -> Result<SharedSecret, Error> {
        // Moving the exchange out frees its box before the arithmetic.
        let Self(exchange) = *self;
        each!(exchange, exchange => exchange.complete_value(peer_pub_key, output))
    }

    fn hybrid_component(&self) -> Option<(NamedGroup, &[u8])> {
        Self::hybrid_component(self)
    }

    fn pub_key(&self) -> &[u8] {
        Self::pub_key(self)
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        Self::ffdhe_group(self)
    }

    fn group(&self) -> NamedGroup {
        Self::group(self)
    }
}

#[cfg(feature = "ring")]
impl From<super::ring::kx::KeyExchange> for KeyExchange {
    fn from(exchange: super::ring::kx::KeyExchange) -> Self {
        Self(Exchange::Ecdh(exchange))
    }
}

#[cfg(any(all(test, feature = "std"), kani))]
pub(crate) mod fakes {
    //! An exchange whose shared secret is fixed, for tests of what holds
    //! and completes an exchange, not of its arithmetic.

    use alloc::boxed::Box;

    use fictionet_buf::Fork;

    use super::*;

    /// Completes to `secret` for any peer share but one starting with 0,
    /// which it refuses as invalid. Its public key is `public`.
    #[derive(Fork)]
    pub(crate) struct FakeExchange {
        pub(crate) secret: [u8; 8],
        pub(crate) public: &'static [u8],
        pub(crate) group: NamedGroup,
    }

    impl From<FakeExchange> for KeyExchange {
        fn from(exchange: FakeExchange) -> Self {
            Self(Exchange::Test(exchange))
        }
    }

    impl FakeExchange {
        pub(crate) fn complete_value(
            self,
            peer: &[u8],
            output: BytePayment,
        ) -> Result<SharedSecret, Error> {
            if peer.first() == Some(&0) {
                return Err(crate::PeerMisbehaved::InvalidKeyShare.into());
            }
            SharedSecret::new(&self.secret, output)
        }
    }

    impl ActiveKeyExchange for FakeExchange {
        fn complete(
            self: Box<Self>,
            peer: &[u8],
            output: BytePayment,
        ) -> Result<SharedSecret, Error> {
            (*self).complete_value(peer, output)
        }

        fn pub_key(&self) -> &[u8] {
            self.public
        }

        fn group(&self) -> NamedGroup {
            self.group
        }
    }
}
