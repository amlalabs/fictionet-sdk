use core::ops::Deref;

use super::{ActiveKeyExchange, SharedSecret};
use crate::budget::crypto::{BytePayment, CryptoBox};
use crate::{Error, SupportedProtocolVersion};

/// An active exchange whose concrete allocation and eventual shared
/// secret have been admitted before key generation begins.
pub struct ActiveExchange {
    inner: CryptoBox<dyn ActiveKeyExchange>,
    output: BytePayment,
}

impl ActiveExchange {
    /// Owns an admitted exchange and its shared-secret output payment.
    pub fn new(inner: CryptoBox<dyn ActiveKeyExchange>, output: BytePayment) -> Self {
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
    type Target = dyn ActiveKeyExchange;

    fn deref(&self) -> &Self::Target {
        &*self.inner
    }
}
