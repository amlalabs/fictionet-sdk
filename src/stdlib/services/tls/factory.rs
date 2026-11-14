use std::sync::Arc;

use fictionet::stdlib::layer::{Audit, Budget, ByteStream, Layer, LayerWork, Side, Top};
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::services::stack::{BoxError, Boxed, ErasedWork};
use fictionet::time::Instant;

use super::{BoxedStep, HandshakeError, Pick, Secure};
use rustls_pki_types::{CertificateDer, PrivateKeyDer};

/// Authoritative negotiation state. Failure must remain failure even after
/// an implementation has handed its error to the driver.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Handshake<'a> {
    /// No application may be constructed yet.
    Pending,
    /// The authenticated stream is ready for its application.
    Established {
        /// The name requested by the peer, if present.
        server_name: Option<&'a str>,
        /// The application protocol agreed with the peer, if present.
        alpn: Option<&'a [u8]>,
    },
    /// Negotiation failed; no application may be constructed.
    Failed,
}

/// A replaceable TLS stream layer. Metadata is authoritative only once
/// established. Implementations retain plaintext until the upper layer
/// accepts it, and enforce the opening handshake deadline.
pub trait Negotiation: Layer<Lower = ByteStream, Upper = ByteStream> {
    /// Current handshake state and negotiated metadata.
    fn handshake(&self) -> Handshake<'_>;
}

/// Certificate material independent of the TLS implementation.
/// DER wrappers describe standard certificate and private-key encodings;
/// they contain no TLS engine configuration or signing implementation.
pub struct CertifiedKey {
    /// The leaf certificate followed by its issuing chain, in DER.
    pub chain: Vec<CertificateDer<'static>>,
    /// The private key in PKCS#1, PKCS#8, or SEC1 DER encoding.
    pub key: PrivateKeyDer<'static>,
}

impl Audit for CertifiedKey {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        held.unseen::<Self>();
    }
}

/// The listener's selected certificate and application protocols.
#[derive(Audit)]
pub struct Selected {
    /// Certificate material for the requested name.
    pub certificate: Arc<CertifiedKey>,
    /// Protocols offered by that name's application, in preference order.
    pub alpn: Vec<Vec<u8>>,
}

impl Selected {
    /// Builds a rustls configuration from the selected material. This is
    /// an adapter for rustls layers; another implementation reads the DER
    /// material directly. Clock, randomness and session storage come from
    /// each connection's [`run_state_from`](super::run_state_from), not from the
    /// configuration. The configuration bounds its handshake output
    /// ([`ServerConfig::most_connection`](super::ServerConfig::most_connection)),
    /// so a connection's handshake waits for memory and never fails for it.
    pub fn rustls_config(&self) -> Result<super::ServerConfig, rustls::Error> {
        let mut config = super::config_builder()
            .with_safe_default_protocol_versions()?
            .with_no_client_auth()
            .with_single_cert(
                self.certificate.chain.clone(),
                self.certificate.key.clone_key(),
            )?;
        config.alpn_protocols = self.alpn.clone();
        Ok(config)
    }
}

/// Selects certificate material by the name in the client's hello, at
/// once or after a step. `None` refuses the name.
pub type Selection<S, P> = Arc<
    dyn Fn(Option<&str>) -> Pick<Option<Selected>, BoxedStep<S, P, Option<Selected>>> + Send + Sync,
>;

/// What a TLS factory receives for one accepted connection, before
/// negotiation.
pub struct Opening<S, P, C> {
    /// Context chosen by the world opening this connection.
    pub context: C,
    /// Connection identity before negotiation.
    pub info: ConnInfo,
    /// The connection's allocation budget.
    pub budget: Budget,
    /// Absolute deadline, including asynchronous certificate selection.
    pub deadline: Instant,
    /// The listener's per-name certificate selection. Invoke this with the
    /// client's requested name to use the world's certificates; application
    /// routing follows the name reported in `Handshake::Established`.
    pub select: Selection<S, P>,
}

type Stack<S, P> = Boxed<ByteStream, Top, ErasedWork<S, P>>;
type Application<S, P> = Box<dyn FnOnce(Handshake<'_>) -> Option<Stack<S, P>> + Send>;
type Make<S, P, C> = dyn Fn(Opening<S, P, C>, Application<S, P>) -> Stack<S, P> + Send + Sync;

/// A listener's TLS implementation. The default composition is
/// `Chain<TlsLayer, Later<Boxed>>`, through [`Secure`]. Applications are
/// constructed only after successful negotiation, before plaintext delivery.
pub struct Factory<S, P, C> {
    make: Arc<Make<S, P, C>>,
    error: fn(BoxError) -> HandshakeError,
}

impl<S, P, C> Clone for Factory<S, P, C> {
    fn clone(&self) -> Self {
        Self {
            make: self.make.clone(),
            error: self.error,
        }
    }
}

impl<S: 'static, P: 'static, C: 'static> Factory<S, P, C> {
    /// Uses `make` to construct a fresh replacement layer per connection.
    pub fn new<T>(make: impl Fn(Opening<S, P, C>) -> T + Send + Sync + 'static) -> Self
    where
        T: Negotiation + Audit + Send + 'static,
        T::Report: core::fmt::Debug + Send + 'static,
        T::Work: LayerWork<S, P, Output = T::Done> + Audit + Send + 'static,
        T::Done: Audit + Send + 'static,
        T::Error: Into<BoxError> + core::fmt::Debug + core::fmt::Display + Send + Sync + 'static,
    {
        Self {
            make: Arc::new(move |opening, application| {
                Boxed::new(Secure::new(make(opening), move |tls: &T| {
                    application(tls.handshake())
                }))
            }),
            error: |error| {
                let error = match error.downcast::<Side<T::Error, BoxError>>() {
                    Ok(error) => match *error {
                        Side::Lower(error) => error.into(),
                        Side::Upper(error) => error,
                    },
                    Err(error) => error,
                };
                match error.downcast::<HandshakeError>() {
                    Ok(error) => *error,
                    Err(error) => HandshakeError::Failed(error.to_string()),
                }
            },
        }
    }

    /// Converts an error from this factory's boxed stack for TLS observers.
    /// Standard handshake errors retain their classification; replacement
    /// errors of another type are reported as `HandshakeError::Failed`.
    pub fn handshake_error(&self, error: BoxError) -> HandshakeError {
        (self.error)(error)
    }

    /// Composes this listener's TLS with the negotiated application.
    /// Returning `None` refuses the authenticated stream and resets it.
    pub fn build(
        &self,
        opening: Opening<S, P, C>,
        application: impl FnOnce(Handshake<'_>) -> Option<Stack<S, P>> + Send + 'static,
    ) -> Stack<S, P> {
        (self.make)(opening, Box::new(application))
    }
}
