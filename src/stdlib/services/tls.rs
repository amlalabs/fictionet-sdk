//! TLS: the server side of a TLS connection, played by the world.
//!
//! Use this module when a machine in the world serves HTTPS, or any other
//! protocol over TLS, by hand. If the world is a set of websites,
//! [`web::Sites`](fictionet::stdlib::web::Sites) does TLS for you.
//!
//! [`TlsLayer`] is TLS as a [layer](fictionet::stdlib::layer), with ordered
//! byte streams below and above it and no I/O. Put a protocol on top of it
//! with [`Chain`](fictionet::stdlib::layer::Chain), as
//! `Chain<TlsLayer, Http1>` serves HTTPS, or with [`Secure`] when what runs
//! on top depends on the name and protocol the handshake settles. Run the
//! stack over a TCP connection with
//! [`fictionet::run::stream`](fictionet::run::stream), or without
//! a runtime in a [`Harness`](fictionet::stdlib::layer::Harness).
//!
//! For code written against a [`Connection`], [`server`] runs the same
//! layer over one, usually a
//! [`TcpConnection`](fictionet::stdlib::network::tcp::TcpConnection), and
//! gives back a `Connection` that carries the decrypted bytes.
//!
//! World listeners supply [`CertifiedKey`] material, using certificate files
//! or certificates issued by [`ca`](fictionet::stdlib::services::ca). A
//! replacement [`Factory`] receives the DER chain, private key and ALPN list;
//! the default factory builds a rustls [`ServerConfig`]. [`Factory::rustls`]
//! allows engine settings such as key logging to be configured separately.
//! Key log entries can be passed to [`dissect`](fictionet::stdlib::dissect)
//! for decryption.
//!
//! The handshake has two steps, so the world can decide how to answer after
//! it sees what the client asked for. [`server`] reads the client's hello,
//! and [`ClientHello::finish`] completes the handshake with the config the
//! world picks. Each is a [step](fictionet::world::Step), which a task runs
//! with [`Cx::run`](fictionet::Cx::run). In this example, the world serves
//! a fake certificate on one connection in ten:
//!
//! ```
//! # //! # use fictionet::Cx;
//! # use fictionet::stdlib::{network::tcp, services::tls};
//! # use rustls::ServerConfig;
//! # async fn serve_stripe(_fcx: &Cx, _conn: impl fictionet::RunConnection) {}
//! # async fn accept(fcx: Cx, start: std::time::SystemTime, mut listener: tcp::Listener, real: Arc<ServerConfig>, fake: Arc<ServerConfig>) {
//! while let Ok(tcp) = fcx.run(listener.accept(&fcx)).await {
//!     let (real, fake) = (real.clone(), fake.clone()); // Arc<ServerConfig>s
//!     fcx.spawn(move |fcx| async move {
//!         // Reads the client's hello. Nothing is sent to the client yet.
//!         // One bad connection is not a failure of the world, so errors end
//!         // this task with Ok(()).
//!         let hello = tls::server(fcx.stream(fictionet::Label::Named("tls")), start, tcp, fcx.unlimited_budget());
//!         let Ok(hello) = fcx.run(hello).await else { return Ok(()) };
//!
//!         // A fake certificate 10% of the time.
//!         let config = if fcx.random_f64() < 0.1 { fake } else { real };
//!
//!         let Ok(conn) = fcx.run(hello.finish(config)).await else { return Ok(()) };
//!         serve_stripe(&fcx, conn).await;
//!         Ok(())
//!     });
//! }
//! # }
//! ```
//!
//! A world that always uses one config writes the same two steps and never
//! looks at the hello.
//!
//! This module is the simplest way to serve TLS, not the only one. A world
//! can run rustls, OpenSSL, or anything else over a connection itself,
//! since [`Connection`] is an open trait.

mod budget;
mod factory;
mod layer;
mod pick;
mod provider;
mod secure;

#[cfg(kani)]
#[path = "../../../verification/tls-contract/kani/Buffers.rs"]
mod contract_buffers;

pub use provider::{
    RunClock, SESSIONS, SessionStore, client_config_builder, client_session_store, config_builder,
    crypto_provider, maximum_signing_size, run_state_from, session_store,
};

pub use budget::{Lent, TlsBudget};
pub use factory::{CertifiedKey, Factory, Handshake, Negotiation, Opening, Selected, Selection};
pub use layer::{Choosing, Hello, SelectedConfig, TlsLayer};
#[cfg(feature = "explore")]
pub use layer::{TlsHeld, TlsMutation, TlsSnapshot};
pub use pick::{AtOnce, BoxedStep, Mapped, Pick};
pub use secure::Secure;
#[cfg(feature = "explore")]
pub use secure::SecureSnapshot;

use std::task::{Poll, ready};
use std::time::SystemTime;

use fictionet::stdlib::layer::{Budget, NotAfterNow};
use fictionet::stdlib::services::stack::{StackError, StreamEnd};

pub use rustls::ServerConfig;

use fictionet::stdlib::network::ConnError;
use fictionet::world::{Env, Step};

/// The name of a TLS alert, or "unknown" for an unrecognized code.
pub fn alert_name(code: u8) -> &'static str {
    match code {
        0 => "close_notify",
        10 => "unexpected_message",
        20 => "bad_record_mac",
        21 => "decryption_failed",
        22 => "record_overflow",
        30 => "decompression_failure",
        40 => "handshake_failure",
        41 => "no_certificate",
        42 => "bad_certificate",
        43 => "unsupported_certificate",
        44 => "certificate_revoked",
        45 => "certificate_expired",
        46 => "certificate_unknown",
        47 => "illegal_parameter",
        48 => "unknown_ca",
        49 => "access_denied",
        50 => "decode_error",
        51 => "decrypt_error",
        60 => "export_restriction",
        70 => "protocol_version",
        71 => "insufficient_security",
        80 => "internal_error",
        86 => "inappropriate_fallback",
        90 => "user_canceled",
        100 => "no_renegotiation",
        109 => "missing_extension",
        110 => "unsupported_extension",
        111 => "certificate_unobtainable",
        112 => "unrecognized_name",
        113 => "bad_certificate_status_response",
        114 => "bad_certificate_hash_value",
        115 => "unknown_psk_identity",
        116 => "certificate_required",
        117 => "general_error",
        120 => "no_application_protocol",
        121 => "ech_required",
        _ => "unknown",
    }
}

/// How a handshake failed, in more detail than [`ConnError`]: what
/// [`server`], [`ClientHello::finish`] and [`TlsLayer`]
/// return, for a world that logs how each handshake ended.
#[derive(Debug)]
#[non_exhaustive]
pub enum HandshakeError {
    /// The client closed the connection before the handshake finished.
    Closed,
    /// The client sent this fatal alert.
    Alert(u8),
    /// The bytes were not TLS, or broke the protocol.
    Failed(String),
    /// There was no config for the name the client asked for, and the
    /// handshake was refused with `unrecognized_name`. Returned by
    /// [`TlsLayer`].
    Rejected,
    /// The handshake did not finish by its deadline: from a [`TlsLayer`]
    /// given one ([`TlsLayer::handshake_by`]).
    TimedOut,
    /// The connection underneath failed. Never [`ConnError::Cancelled`]:
    /// a cancel is [`HandshakeError::Cancelled`].
    Conn(ConnError),
    /// A layer of the stack armed a timer for a time not later than now
    /// ([`Env::arm`](fictionet::stdlib::layer::Env::arm)), and the stack
    /// was ended.
    Timer {
        /// The type name of the layer that armed it.
        layer: &'static str,
        /// The time it asked for, and the time of its call.
        refused: NotAfterNow,
    },
    /// A layer of the stack reported a change with nothing moved
    /// ([`Layer::advance`](fictionet::stdlib::layer::Layer::advance)), and
    /// the stack was ended.
    Unmoved {
        /// The type name of the stack, for the report.
        layer: &'static str,
    },
    /// The proc that stepped the handshake was stopped, or the task that
    /// ran it was cancelled.
    Cancelled,
}

impl std::fmt::Display for HandshakeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            HandshakeError::Closed => {
                f.write_str("the client closed the connection before the handshake finished")
            }
            HandshakeError::Alert(a) => write!(f, "the client sent alert {a}"),
            HandshakeError::Failed(why) => f.write_str(why),
            HandshakeError::Rejected => {
                f.write_str("there is no TLS config for the name the client asked for")
            }
            HandshakeError::TimedOut => f.write_str("the handshake did not finish in time"),
            HandshakeError::Conn(_) => f.write_str("the connection failed during the handshake"),
            HandshakeError::Timer { layer, refused } => write!(f, "{layer} armed {refused}"),
            HandshakeError::Unmoved { layer } => {
                write!(f, "{layer} reported a change with nothing moved")
            }
            HandshakeError::Cancelled => f.write_str("the handshake stopped"),
        }
    }
}

impl std::error::Error for HandshakeError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            HandshakeError::Conn(e) => Some(e),
            HandshakeError::Cancelled => Some(&fictionet::Cancelled),
            _ => None,
        }
    }
}

impl From<ConnError> for HandshakeError {
    /// A connection's error, with a cancel as [`HandshakeError::Cancelled`].
    fn from(e: ConnError) -> Self {
        match e {
            ConnError::Cancelled => HandshakeError::Cancelled,
            e => HandshakeError::Conn(e),
        }
    }
}

impl From<HandshakeError> for ConnError {
    /// A handshake's failure as a connection's: the connection's own error
    /// as it was, a cancel, a timeout, and anything else as
    /// [`ConnError::Broken`].
    fn from(e: HandshakeError) -> ConnError {
        match e {
            HandshakeError::Conn(e) => e,
            HandshakeError::Cancelled => ConnError::Cancelled,
            HandshakeError::TimedOut => ConnError::TimedOut,
            _ => ConnError::Broken,
        }
    }
}

impl From<StackError<HandshakeError>> for HandshakeError {
    fn from(e: StackError<HandshakeError>) -> HandshakeError {
        match e {
            StackError::Layer(e) => e,
            StackError::Timer { layer, refused } => HandshakeError::Timer { layer, refused },
            StackError::Unmoved { layer } => HandshakeError::Unmoved { layer },
            StackError::Panicked(note) => HandshakeError::Failed(note.to_string()),
            StackError::Cancelled => HandshakeError::Cancelled,
        }
    }
}

/// How a run that ended without the layer's own error ended, as a
/// handshake's failure.
fn ended(end: StreamEnd) -> HandshakeError {
    match end {
        StreamEnd::Conn(e) => e.into(),
        StreamEnd::Reset => HandshakeError::Conn(ConnError::Reset),
        StreamEnd::Finished | StreamEnd::Idle => HandshakeError::Closed,
    }
}

#[cfg(test)]
mod tests {
    use super::alert_name;

    #[test]
    fn tls_alert_names() {
        let known = [
            (0, "close_notify"),
            (10, "unexpected_message"),
            (20, "bad_record_mac"),
            (21, "decryption_failed"),
            (22, "record_overflow"),
            (30, "decompression_failure"),
            (40, "handshake_failure"),
            (41, "no_certificate"),
            (42, "bad_certificate"),
            (43, "unsupported_certificate"),
            (44, "certificate_revoked"),
            (45, "certificate_expired"),
            (46, "certificate_unknown"),
            (47, "illegal_parameter"),
            (48, "unknown_ca"),
            (49, "access_denied"),
            (50, "decode_error"),
            (51, "decrypt_error"),
            (60, "export_restriction"),
            (70, "protocol_version"),
            (71, "insufficient_security"),
            (80, "internal_error"),
            (86, "inappropriate_fallback"),
            (90, "user_canceled"),
            (100, "no_renegotiation"),
            (109, "missing_extension"),
            (110, "unsupported_extension"),
            (111, "certificate_unobtainable"),
            (112, "unrecognized_name"),
            (113, "bad_certificate_status_response"),
            (114, "bad_certificate_hash_value"),
            (115, "unknown_psk_identity"),
            (116, "certificate_required"),
            (117, "general_error"),
            (120, "no_application_protocol"),
            (121, "ech_required"),
        ];
        for code in 0..=u8::MAX {
            let expected = known
                .iter()
                .find(|(c, _)| *c == code)
                .map_or("unknown", |(_, name)| *name);
            assert_eq!(alert_name(code), expected, "alert {code}");
        }
    }
}
