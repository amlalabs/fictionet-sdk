//! Inputs to a TLS endpoint, including the application's handshake choices.

use alloc::vec::Vec;
use fictionet_core::{Piece, byte_stream::octets::Octets};

/// A TLS 1.3 handshake body; variable-size fields are held as owned octets
/// in their TLS presentation encoding. Each variant fixes the message type.
pub enum Message<B> {
    ClientHello(Octets<B>),
    ServerHello(Octets<B>),
    EndOfEarlyData,
    EncryptedExtensions(Octets<B>),
    CertificateRequest(Octets<B>),
    Certificate(Octets<B>),
    CertificateVerify(Octets<B>),
    Finished(Octets<B>),
    NewSessionTicket(Octets<B>),
    KeyUpdate(u8),
}

/// Inputs at the same record and control boundary as `TlsEngine.Input`.
pub enum Input<B> {
    Record(Piece<B>),
    Send(Message<B>),
    SendFlight(Vec<Message<B>>),
    AbortNegotiation(u8),
    Application(Piece<B>),
    EarlyApplication(Piece<B>),
    PrepareShare(u16),
    ChangeCipherSpec,
    Close,
    Cancel,
    TransportEnd,
    TransportFailure,
    InternalFailure,
    Tick(u64),
    /// Move the oldest held handshake effect into the output queue.
    Flush,
    Exporter {
        label: Octets<B>,
        context: Option<Octets<B>>,
        length: usize,
    },
    EarlyExporter {
        label: Octets<B>,
        context: Option<Octets<B>>,
        length: usize,
    },
}
