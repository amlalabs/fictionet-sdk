//! Forking a connection: [`fictionet_buf::Fork`] for this crate's types.
//!
//! A connection forks as its parts do. Most derive it. What is here are the
//! parts that are plain copies: values that are `Copy`, and references to
//! what is fixed for the run, such as a cipher suite or a hash function,
//! which a fork shares with its original.
//!
//! What a connection's config holds is shared with the fork, as the config
//! is. That includes, today, the session store, the ticketer and the
//! random source, which change as connections use them. Those belong to
//! the world the connection runs in, not to the connection: a fork of the
//! world forks them once for all its connections. Until the calls that use
//! them take them from the world, a fork of a connection alone shares them
//! with its original.

use fictionet_buf::Fork;

/// `Fork` for types whose fork is a copy of the value.
macro_rules! fork_by_copy {
    ($($ty:ty),* $(,)?) => {$(
        impl fictionet_buf::Fork for $ty {
            fn fork(&self) -> Self {
                *self
            }
        }
    )*};
}

pub(crate) use fork_by_copy;

fork_by_copy!(
    crate::msgs::handshake::SessionId,
    crate::suites::SupportedCipherSuite,
    &'static crate::tls13::Tls13CipherSuite,
    &'static dyn crate::crypto::hash::Hash,
    &'static dyn crate::crypto::tls13::Hkdf,
    &'static dyn crate::compress::CertCompressor,
    &'static dyn crate::crypto::hpke::Hpke,
    crate::msgs::handshake::HpkeSymmetricCipherSuite,
    crate::msgs::handshake::Random,
    crate::client::EchStatus,
);

#[cfg(feature = "tls12")]
fork_by_copy!(&'static crate::tls12::Tls12CipherSuite);

/// `Fork` for types whose clone is a fork: values that are never written
/// once made, whose clone copies what they own and shares only what is
/// fixed for the run.
macro_rules! fork_by_clone {
    ($($ty:ty),* $(,)?) => {$(
        impl fictionet_buf::Fork for $ty {
            fn fork(&self) -> Self {
                self.clone()
            }
        }
    )*};
}

fork_by_copy!(crate::quic::Version);

// A session kept for resumption: its bytes are shared and never written,
// and it names the config's verifiers, which are fixed, without owning them.
fork_by_clone!(crate::msgs::persist::ClientSessionCommon);

#[cfg(feature = "tls12")]
fork_by_clone!(crate::msgs::persist::Tls12ClientSessionValue);

// A name the client offered: plain bytes it owns.
fork_by_clone!(crate::msgs::handshake::ProtocolName);

// The error a connection failed with: a value that is never written, and
// what it shares, an error from elsewhere, is never written either.
fork_by_clone!(crate::Error);

// The encrypted hello the client sent, kept to send again after a retry.
fork_by_clone!(crate::msgs::handshake::EncryptedClientHello);

// A signature the peer sent: its scheme and bytes.
fork_by_clone!(crate::verify::DigitallySignedStruct);

/// A payload a state keeps owns its bytes, or borrows bytes that live for
/// the run.
impl Fork for crate::msgs::base::Payload<'static> {
    fn fork(&self) -> Self {
        match self {
            Self::Borrowed(bytes) => Self::Borrowed(bytes),
            Self::Owned(bytes) => Self::Owned(bytes.fork()),
        }
    }
}

impl Fork for crate::msgs::handshake::TransportParameters<'static> {
    fn fork(&self) -> Self {
        match self {
            Self::QuicDraft(payload) => Self::QuicDraft(payload.fork()),
            Self::Quic(payload) => Self::Quic(payload.fork()),
        }
    }
}

impl Fork for crate::msgs::handshake::ClientExtensionsInput<'static> {
    fn fork(&self) -> Self {
        Self {
            transport_parameters: self.transport_parameters.fork(),
            protocols: self.protocols.fork(),
            protocols_paid: self.protocols_paid.fork(),
        }
    }
}

impl Fork for crate::msgs::handshake::ServerExtensionsInput<'static> {
    fn fork(&self) -> Self {
        Self {
            transport_parameters: self.transport_parameters.fork(),
        }
    }
}

// Secrets a QUIC connection hands on: plain values and its fixed suite.
fork_by_clone!(crate::quic::Secrets);

/// A connection's QUIC state forks as its parts do.
///
/// A QUIC server holds, until it reads the ClientHello, the closure that
/// answers the client's transport parameters, which cannot be copied. A QUIC
/// connection has no `Fork` in this crate, and a TCP connection never holds
/// one, so the state forked here has none.
impl Fork for crate::quic::Quic {
    fn fork(&self) -> Self {
        debug_assert!(self.answer.is_none(), "only a QUIC server holds an answer");
        Self {
            params: self.params.fork(),
            alert: self.alert.fork(),
            hs_queue: self.hs_queue.fork(),
            early_secret: self.early_secret.fork(),
            hs_secrets: self.hs_secrets.fork(),
            traffic_secrets: self.traffic_secrets.fork(),
            #[cfg(feature = "std")]
            returned_traffic_keys: self.returned_traffic_keys,
            version: self.version,
            early_version: self.early_version,
            handshake_secrets_derived: self.handshake_secrets_derived,
            answer: None,
        }
    }
}

#[cfg(all(test, feature = "std"))]
mod tests;
