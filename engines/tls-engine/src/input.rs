//! Inputs to a TLS endpoint, including the application's handshake choices.

use alloc::vec::Vec;
use fictionet_core::{Piece, byte_stream::octets::Octets};

/// A TLS 1.3 handshake body; variable-size fields are held as owned octets
/// in their TLS presentation encoding. Each variant fixes the message type.
pub enum Message<B> {
    /// Client negotiation parameters.
    ClientHello(Octets<B>),
    /// Server negotiation parameters or a retry request.
    ServerHello(Octets<B>),
    /// End of the client's accepted early data.
    EndOfEarlyData,
    /// Encrypted server negotiation parameters.
    EncryptedExtensions(Octets<B>),
    /// A request for peer authentication.
    CertificateRequest(Octets<B>),
    /// The sender's certificate chain.
    Certificate(Octets<B>),
    /// A signature authenticating the handshake transcript.
    CertificateVerify(Octets<B>),
    /// Verification data for the current handshake transcript.
    Finished(Octets<B>),
    /// A resumption ticket issued by the server.
    NewSessionTicket(Octets<B>),
    /// A traffic key update and optional peer update request.
    KeyUpdate(u8),
}

/// Inputs at the same record and control boundary as `TlsEngine.Input`.
pub enum Input<B> {
    /// Receive one encoded TLS record.
    Record(Piece<B>),
    /// Send one handshake message.
    Send(Message<B>),
    /// Send an ordered handshake flight.
    SendFlight(Vec<Message<B>>),
    /// Abort negotiation with the supplied alert description.
    AbortNegotiation(u8),
    /// Send regular application data.
    Application(Piece<B>),
    /// Send early application data.
    EarlyApplication(Piece<B>),
    /// Prepare a private key for the supplied named group.
    PrepareShare(u16),
    /// Send a compatibility change cipher spec record.
    ChangeCipherSpec,
    /// Close the local write direction cleanly.
    Close,
    /// Cancel local application writes.
    Cancel,
    /// Report an orderly end of the underlying read transport.
    TransportEnd,
    /// Report failure of the underlying transport.
    TransportFailure,
    /// Report an unrecoverable local failure.
    InternalFailure,
    /// Advance the local clock by the supplied milliseconds.
    Tick(u64),
    /// Move the oldest held handshake effect into the output queue.
    Flush,
    /// Derive keying material from the normal exporter secret.
    Exporter {
        /// Application-specific exporter label.
        label: Octets<B>,
        /// Optional context bound to the derived output.
        context: Option<Octets<B>>,
        /// Requested output length in bytes.
        length: usize,
    },
    /// Derive keying material from the early exporter secret.
    EarlyExporter {
        /// Application-specific exporter label.
        label: Octets<B>,
        /// Optional context bound to the derived output.
        context: Option<Octets<B>>,
        /// Requested output length in bytes.
        length: usize,
    },
}
