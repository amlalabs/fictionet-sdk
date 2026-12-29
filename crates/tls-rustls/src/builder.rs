use core::fmt;
use core::marker::PhantomData;

use fictionet_interface_byte_stream::socket::MakeBuffer;
use rustls::pki_types::ServerName;

use crate::alerts::OutboundAlertTracker;
use crate::{Sizes, TlsStream};

/// Why no TLS stream was made.
#[derive(Clone, Debug, PartialEq)]
pub enum BuildError {
    /// A size is 0, or [`segment_bytes`](Builder::segment_bytes) is larger than one of the
    /// other three.
    Sizes,
    /// rustls refused its configuration.
    Rustls(rustls::Error),
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Sizes => f.write_str("a size is 0, or a segment is larger than another size"),
            Self::Rustls(_) => f.write_str("rustls refused its configuration"),
        }
    }
}

impl core::error::Error for BuildError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Sizes => None,
            Self::Rustls(error) => Some(error),
        }
    }
}

enum Role<'a> {
    Server(&'a rustls::ServerConfig),
    Client(&'a rustls::ClientConfig, ServerName<'static>),
}

/// The settings of a [`TlsServer`](crate::TlsServer) or a [`TlsClient`](crate::TlsClient) that
/// is still to be made: see [`TlsServer::builder`](crate::TlsServer::builder) and
/// [`TlsClient::builder`](crate::TlsClient::builder).
///
/// A stream keeps at most [`plaintext_bytes`](Self::plaintext_bytes) and
/// [`record_bytes`](Self::record_bytes) in queues of its own. What rustls keeps inside comes
/// on top.
#[must_use = "a builder makes nothing until build"]
pub struct Builder<'a, B, M, const SERVER: bool> {
    role: Role<'a>,
    buffers: M,
    plaintext_bytes: usize,
    record_bytes: usize,
    segment_bytes: usize,
    backing_bytes: Option<usize>,
    made: PhantomData<fn() -> B>,
}

impl<B, M, const SERVER: bool> fmt::Debug for Builder<'_, B, M, SERVER> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Builder")
            .field("plaintext_bytes", &self.plaintext_bytes)
            .field("record_bytes", &self.record_bytes)
            .field("segment_bytes", &self.segment_bytes)
            .field("backing_bytes", &self.backing_bytes)
            .finish_non_exhaustive()
    }
}

impl<B, M> TlsStream<B, M, true> {
    /// A TLS server with this configuration. `buffers` gives the memory for the bytes it hands
    /// out.
    ///
    /// ```no_run
    /// use fictionet_interface_byte_stream::socket::MakeBuffer;
    /// use fictionet_tls_rustls::{BuildError, TlsServer, rustls::ServerConfig};
    ///
    /// struct Buffers;
    ///
    /// impl MakeBuffer<Vec<u8>> for Buffers {
    ///     fn alloc(&mut self, len: usize) -> Option<Vec<u8>> {
    ///         Some(vec![0; len])
    ///     }
    /// }
    ///
    /// fn serve(tls_config: &ServerConfig) -> Result<TlsServer<Vec<u8>, Buffers>, BuildError> {
    ///     TlsServer::builder(tls_config, Buffers).build()
    /// }
    /// ```
    pub const fn builder(tls_config: &rustls::ServerConfig, buffers: M) -> Builder<'_, B, M, true> {
        Builder::new(Role::Server(tls_config), buffers)
    }
}

impl<B, M> TlsStream<B, M, false> {
    /// A TLS client with this configuration, for the server called `name`. rustls checks the
    /// server's certificate against the name, and tells the server a DNS name unless
    /// `tls_config` says not to. `buffers` gives the memory for the bytes the client hands out.
    pub const fn builder<'a>(
        tls_config: &'a rustls::ClientConfig,
        name: ServerName<'static>,
        buffers: M,
    ) -> Builder<'a, B, M, false> {
        Builder::new(Role::Client(tls_config, name), buffers)
    }
}

impl<'a, B, M, const SERVER: bool> Builder<'a, B, M, SERVER> {
    const fn new(role: Role<'a>, buffers: M) -> Self {
        Self {
            role,
            buffers,
            plaintext_bytes: 8_192,
            record_bytes: 8_192,
            segment_bytes: 8_192,
            backing_bytes: None,
            made: PhantomData,
        }
    }

    /// The most decrypted bytes that wait for the program. The default is 8,192.
    pub const fn plaintext_bytes(mut self, bytes: usize) -> Self {
        self.plaintext_bytes = bytes;
        self
    }

    /// The most encrypted bytes that wait for the network. The default is 8,192.
    pub const fn record_bytes(mut self, bytes: usize) -> Self {
        self.record_bytes = bytes;
        self
    }

    /// The most bytes in one piece, from the program and to either side. A longer write is
    /// handed back. The default is 8,192.
    ///
    /// Each piece is encrypted by itself. A bulk transfer is faster with larger pieces, up to
    /// the 16,384 that TLS allows in one record, and a short answer with smaller ones. Measured
    /// on one desktop computer, over a loopback device, with both queues as large as a piece:
    ///
    /// | Piece | Bulk transfer | Request with an answer of 100 bytes |
    /// |---|---|---|
    /// | 4,096 | 1,189 MB/s | 2.89 µs |
    /// | 8,192 | 1,361 MB/s | 3.22 µs |
    /// | 16,384 | 1,475 MB/s | 3.89 µs |
    ///
    /// [`plaintext_bytes`](Self::plaintext_bytes) and [`record_bytes`](Self::record_bytes) must
    /// each have room for one piece: raise them too for more than 8,192.
    ///
    /// What stands above and below must take pieces, and buffers, of this size: the
    /// `stream_segment` and `stream_backing` of an HTTP/1 engine, the `segment` and `backing`
    /// of a `SocketStream`. With a smaller limit, the first longer piece is refused: the
    /// engine and `SocketStream::command` then fail the connection, and `SocketStream::take`
    /// hands the piece back.
    pub const fn segment_bytes(mut self, bytes: usize) -> Self {
        self.segment_bytes = bytes;
        self
    }

    /// The largest buffer that may stand behind a piece, which may use only a part of it. By
    /// default it is as large as a piece.
    pub const fn backing_bytes(mut self, bytes: usize) -> Self {
        self.backing_bytes = Some(bytes);
        self
    }

    /// Makes the stream.
    ///
    /// # Errors
    ///
    /// - [`BuildError::Sizes`]: the sizes don't fit each other.
    /// - [`BuildError::Rustls`]: rustls refused its configuration.
    pub fn build(self) -> Result<TlsStream<B, M, SERVER>, BuildError>
    where
        B: AsRef<[u8]> + AsMut<[u8]> + Clone,
        M: MakeBuffer<B>,
    {
        let sizes = Sizes {
            plaintext: self.plaintext_bytes,
            record: self.record_bytes,
            segment: self.segment_bytes,
            backing: self.backing_bytes.unwrap_or(self.segment_bytes),
        };
        if !sizes.fit() {
            return Err(BuildError::Sizes);
        }
        let (conn, alerts) = connect(self.role).map_err(BuildError::Rustls)?;
        Ok(TlsStream::new(conn, alerts, sizes, self.buffers))
    }
}

/// The rustls connection of `role`, and what reads the alerts it sends.
fn connect(role: Role<'_>) -> Result<(rustls::Connection, OutboundAlertTracker), rustls::Error> {
    match role {
        Role::Server(config) => {
            let mut config = config.clone();
            let alerts = OutboundAlertTracker::install(&mut config.key_log, true);
            let conn = rustls::ServerConnection::new(config.into())?;
            Ok((conn.into(), alerts))
        }
        Role::Client(config, name) => {
            let mut config = config.clone();
            let alerts = OutboundAlertTracker::install(&mut config.key_log, false);
            let conn = rustls::ClientConnection::new(config.into(), name)?;
            Ok((conn.into(), alerts))
        }
    }
}
