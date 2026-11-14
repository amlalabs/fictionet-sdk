//! Clients for machines that play a sandbox in a simulated network.
//!
//! [`machine`] splits a cable into TCP, UDP, and ICMP. DNS queries and
//! TLS handshakes use the run's clock and randomness.

mod output;
use output::Output;

use fictionet::stdlib::codec::{Stream, Wire};
use fictionet::stdlib::network::ports::{Event, Ports};
use fictionet::stdlib::protocols::dns::op::{Message, Query};
use fictionet::stdlib::protocols::dns::rr::{Name, RecordType};
use fictionet::stdlib::{
    network::{ConnError, Connection, ConnectionExt, DatagramSocketExt, ip, tcp, udp},
    protocols::{dns, http1},
    services::tls,
};
use fictionet::world::{Env, Step};
use fictionet::{Cx, End, Error, RunConnection};
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::pki_types::{CertificateDer, ServerName, UnixTime};
use rustls::{
    ClientConfig, ClientConnection, ConnectionCommon, DigitallySignedStruct, RootCertStore,
    SignatureScheme,
};
use simulated_rustls as rustls;

use std::io::{ErrorKind, Read, Write};
use std::net::{IpAddr, SocketAddr};
use std::sync::Arc;
use std::task::Poll;
use std::time::SystemTime;

/// TCP, UDP, and ICMP on one sandbox cable.
pub struct Machine {
    /// The machine's TCP endpoint.
    pub tcp: tcp::Endpoint,
    /// The machine's UDP endpoint.
    pub udp: udp::Endpoint,
    /// The machine's ICMP packets.
    pub icmp: End,
}

/// Builds a machine at `addr` on a cable.
pub fn machine(fcx: &Cx, end: impl Into<End>, addr: impl Into<IpAddr>) -> Machine {
    let addr = addr.into();
    let (t, u, icmp, _) = ip::split_protocols(fcx, end);
    Machine {
        tcp: tcp::endpoint(fcx, t, addr),
        udp: udp::endpoint(fcx, u, addr),
        icmp,
    }
}

impl Machine {
    /// Queries a DNS server, waiting for an answer with this query's ID.
    /// Cancellation ends the wait. The caller can impose a shorter deadline.
    pub async fn lookup(
        &self,
        fcx: &Cx,
        server: IpAddr,
        name: &str,
        kind: RecordType,
    ) -> Result<Message, Error> {
        let mut socket = self.udp.bind(0)?;
        let mut query = Message::query();
        query.metadata.id = fcx.random_u64() as u16;
        query.metadata.recursion_desired = true;
        query.add_query(Query::query(Name::from_ascii(name)?, kind));
        let to = SocketAddr::new(server, 53);
        socket.send_to(&query.to_vec()?, to);
        loop {
            let (bytes, from) = fcx.until_cancelled(socket.recv()).await?;
            if from != to {
                continue;
            }
            let answer = Message::from_vec(&bytes)?;
            if answer.metadata.id == query.metadata.id
                && answer.metadata.message_type == dns::op::MessageType::Response
            {
                return Ok(answer);
            }
        }
    }

    /// Connects with TLS. With no roots, the client accepts any certificate.
    /// `start` supplies the world's date for certificate verification.
    pub async fn tls(
        &self,
        fcx: &Cx,
        to: SocketAddr,
        name: &str,
        roots: Option<&Arc<RootCertStore>>,
        start: SystemTime,
    ) -> Result<TlsClient<tcp::TcpConnection>, Error> {
        let config = client_config(roots, &[b"http/1.1"])?;
        self.tls_with_config(fcx, to, name, config, tls::run_state(fcx, start))
            .await
    }

    /// Connects with a client configuration, including its ALPN preferences,
    /// and the connection's run state.
    pub async fn tls_with_config(
        &self,
        fcx: &Cx,
        to: SocketAddr,
        name: &str,
        config: Arc<ClientConfig>,
        mut shared: rustls::RunState,
    ) -> Result<TlsClient<tcp::TcpConnection>, Error> {
        let conn = self.tcp.connect(fcx, to).await?;
        let name = ServerName::try_from(name.to_owned())?;
        let session = ClientConnection::new(config, name, &mut shared)?;
        let mut client = TlsClient::with(conn, session, shared);
        client.handshake(fcx).await?;
        Ok(client)
    }
}

/// A rustls client carried by a simulated connection.
///
/// A write returns once rustls took its plaintext, and waits until the
/// connection underneath took the ciphertext of the write before. A flush
/// returns once it took all of it. A downstream failure is returned to the
/// caller.
pub struct TlsClient<C> {
    /// The underlying connection.
    pub conn: C,
    /// The TLS session.
    pub tls: ClientConnection,
    /// The randomness, time and sessions rustls reads and changes.
    pub shared: rustls::RunState,
    clock: tls::RunClock,
    output: Output,
    inbuf: Box<[u8]>,
    /// Bytes read from `conn` that rustls could not take yet, because its
    /// plaintext buffer was full.
    pending: Vec<u8>,
}

impl<C: RunConnection + Unpin> TlsClient<C> {
    /// Creates a client with trusted roots and the world's starting date.
    pub fn new(
        fcx: &Cx,
        conn: C,
        roots: &Arc<RootCertStore>,
        name: &str,
        alpn: &[&[u8]],
        start: SystemTime,
    ) -> Result<Self, Error> {
        let config = client_config(Some(roots), alpn)?;
        let name = ServerName::try_from(name.to_owned())?;
        let mut shared = tls::run_state(fcx, start);
        let tls = ClientConnection::new(config, name, &mut shared)?;
        Ok(TlsClient::with(conn, tls, shared))
    }

    /// Wraps an existing TLS session and the run state it was made with.
    pub fn with(conn: C, tls: ClientConnection, shared: rustls::RunState) -> Self {
        TlsClient {
            conn,
            tls,
            shared,
            clock: tls::RunClock::default(),
            output: Output::default(),
            inbuf: vec![0; 4096].into_boxed_slice(),
            pending: Vec::new(),
        }
    }

    /// Completes the TLS handshake.
    pub async fn handshake(&mut self, fcx: &Cx) -> Result<(), TlsError> {
        fcx.until_cancelled(Handshaking { client: self }).await
    }
}

impl<C> TlsClient<C> {
    /// Reads from the connection into rustls once. `Ok(false)` at the end
    /// of the stream.
    fn poll_fill<S, P>(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<bool, TlsError>>
    where
        C: Connection<S, P>,
    {
        let fresh;
        let mut data: &[u8] = if !self.pending.is_empty() {
            fresh = std::mem::take(&mut self.pending);
            &fresh
        } else {
            let n = match self.conn.poll_read(env, &mut self.inbuf) {
                Poll::Ready(Ok(n)) => n,
                Poll::Ready(Err(e)) => return Poll::Ready(Err(TlsError::Conn(e))),
                Poll::Pending => return Poll::Pending,
            };
            if n == 0 {
                let _ = self.tls.read_tls(&mut &[][..]);
            }
            &self.inbuf[..n]
        };
        let n = data.len();
        loop {
            if !data.is_empty() && self.tls.read_tls(&mut data).is_err() {
                // The plaintext buffer is full: the reader must take some
                // first.
                self.pending = data.to_vec();
                return Poll::Ready(Ok(true));
            }
            self.clock.tick(&mut self.shared, env.now());
            let r = self.tls.process_new_packets(&mut self.shared);
            if let Err(e) = r {
                // Send our alert, best effort.
                let _ = self.output.take_output(&mut self.tls);
                let _ = self.output.poll_flush(&mut self.conn, env);
                return Poll::Ready(Err(TlsError::Tls(e)));
            }
            if data.is_empty() {
                return Poll::Ready(Ok(n > 0));
            }
        }
    }
}

/// The step behind [`TlsClient::handshake`].
struct Handshaking<'a, C> {
    client: &'a mut TlsClient<C>,
}

impl<S: 'static, P: 'static, C: Connection<S, P> + Unpin> Step<S, P> for Handshaking<'_, C> {
    type Output = Result<(), TlsError>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let client = &mut *self.client;
        loop {
            match client.poll_flush(env) {
                Poll::Ready(Ok(())) => {}
                Poll::Ready(Err(e)) => return Poll::Ready(Err(TlsError::Conn(e))),
                Poll::Pending => return Poll::Pending,
            }
            if !client.tls.is_handshaking() {
                return Poll::Ready(Ok(()));
            }
            match client.poll_fill(env) {
                Poll::Ready(Ok(true)) => {}
                Poll::Ready(Ok(false)) => {
                    return Poll::Ready(Err(TlsError::Conn(ConnError::Closed)));
                }
                Poll::Ready(Err(e)) => return Poll::Ready(Err(e)),
                Poll::Pending => return Poll::Pending,
            }
        }
    }
}

/// A TLS client over any connection, in any world.
impl<S: 'static, P: 'static, C: Connection<S, P> + Unpin> Connection<S, P> for TlsClient<C> {
    fn poll_read(
        &mut self,
        env: &mut Env<'_, S, P>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        loop {
            match self.tls.reader().read(buf) {
                Ok(n) => return Poll::Ready(Ok(n)),
                Err(e) if e.kind() == ErrorKind::WouldBlock => {}
                Err(e) if e.kind() == ErrorKind::UnexpectedEof => return Poll::Ready(Ok(0)),
                Err(_) => return Poll::Ready(Err(ConnError::Broken)),
            }
            self.output.take_output(&mut self.tls)?;
            self.output.flush_for_read(&mut self.conn, env)?;
            match self.poll_fill(env) {
                Poll::Ready(Ok(true)) => {}
                Poll::Ready(Ok(false)) => {
                    return match self.tls.reader().read(buf) {
                        Ok(n) => Poll::Ready(Ok(n)),
                        Err(_) => Poll::Ready(Ok(0)),
                    };
                }
                Poll::Ready(Err(_)) => return Poll::Ready(Err(ConnError::Broken)),
                Poll::Pending => return Poll::Pending,
            }
        }
    }

    fn poll_write(
        &mut self,
        env: &mut Env<'_, S, P>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        // One write at a time: the ciphertext before goes out first.
        match self.poll_flush(env) {
            Poll::Ready(Ok(())) => {}
            Poll::Ready(Err(e)) => return Poll::Ready(Err(e)),
            Poll::Pending => return Poll::Pending,
        }
        let n = self
            .tls
            .writer()
            .write(data)
            .map_err(|_| ConnError::Broken)?;
        self.output.take_output(&mut self.tls)?;
        Poll::Ready(Ok(n))
    }

    fn poll_flush(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        self.output.take_output(&mut self.tls)?;
        self.output.poll_flush(&mut self.conn, env)
    }

    fn poll_shutdown(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        assert!(
            self.tls.send_close_notify(),
            "a client without a budget always queues its close_notify"
        );
        match self.poll_flush(env) {
            Poll::Ready(Ok(())) => self.conn.poll_shutdown(env),
            other => other,
        }
    }
}

/// A TLS handshake failure.
#[derive(Debug)]
pub enum TlsError {
    /// The underlying connection failed.
    Conn(ConnError),
    /// TLS verification or framing failed.
    Tls(rustls::Error),
}

fictionet::error_display!(TlsError, f, {
    Self::Conn(e) => e.fmt(f),
    Self::Tls(e) => e.fmt(f),
});

/// A handshake whose region was cancelled failed as its connection's
/// wait did.
impl From<fictionet::Cancelled> for TlsError {
    fn from(_: fictionet::Cancelled) -> Self {
        TlsError::Conn(ConnError::Cancelled)
    }
}

/// The client's TLS: verify against `roots`, or not at all.
pub fn client_config(
    roots: Option<&Arc<RootCertStore>>,
    alpn: &[&[u8]],
) -> Result<Arc<ClientConfig>, Error> {
    let builder = tls::client_config_builder().with_safe_default_protocol_versions()?;
    let mut config = match roots {
        Some(roots) => builder
            .with_root_certificates(roots.clone())
            .with_no_client_auth(),
        None => builder
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(AcceptAll::default()))
            .with_no_client_auth(),
    };
    config.alpn_protocols = alpn.iter().map(|p| p.to_vec()).collect();
    Ok(Arc::new(config))
}

/// Sends one HTTP/1.1 request and reads its final response.
/// The decoder bounds the response with the HTTP module's default limits.
pub async fn request(
    fcx: &Cx,
    conn: &mut impl RunConnection,
    request: &fictionet::stdlib::protocols::http1::Request,
) -> Result<fictionet::stdlib::protocols::http1::Response, Error> {
    let mut decoder = http1::Responses::new();
    decoder.expect_method(request.head.method())?;
    let mut stream = Stream::new(decoder);
    fcx.until_cancelled(conn.write_all(&request.to_bytes()?))
        .await?;
    let mut buf = [0; 4096];
    loop {
        while let Some(response) = stream.next() {
            let response = response.map_err(|e| Error::msg(format!("HTTP response: {e:?}")))?;
            if response.head.status >= 200 || response.head.status == 101 {
                return Ok(response);
            }
        }
        if stream.is_done() {
            return Err(Error::msg("connection ended before an HTTP response"));
        }
        let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
        if n == 0 {
            stream.end();
        } else if stream.push(&buf[..n]) != n {
            return Err(Error::msg("HTTP response exceeds the buffer limit"));
        }
    }
}

/// Accepts any certificate: an agent that runs `curl -k`.
#[derive(Debug)]
struct AcceptAll(Vec<SignatureScheme>);

impl Default for AcceptAll {
    fn default() -> Self {
        Self(
            rustls::crypto::ring::default_provider()
                .signature_verification_algorithms
                .supported_schemes(),
        )
    }
}

impl ServerCertVerifier for AcceptAll {
    fn verify_server_cert(
        &self,
        _: &CertificateDer<'_>,
        _: &[CertificateDer<'_>],
        _: &ServerName<'_>,
        _: &[u8],
        _: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        _: &[u8],
        _: &CertificateDer<'_>,
        _: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        Ok(HandshakeSignatureValid::assertion())
    }

    fn verify_tls13_signature(
        &self,
        _: &[u8],
        _: &CertificateDer<'_>,
        _: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        Ok(HandshakeSignatureValid::assertion())
    }

    fn supported_verify_schemes(&self) -> &[SignatureScheme] {
        &self.0
    }
}

/// Counts the DNS questions a proxy puts on its sandbox link.
pub fn watch_dns(
    cx: &Cx,
    mut attachments: fictionet::Attachments,
    question: impl Fn(Name, RecordType) + Send + Sync + 'static,
) -> fictionet::Attachments {
    let question = Arc::new(question);
    let (attacher, destination) = fictionet::attachments();
    cx.spawn(move |cx| async move {
        loop {
            let budget = cx.budget(fictionet::stdlib::world::net::Limits::default().sandbox_budget);
            let sandbox = attachments.next(&cx, &budget).await?;
            let network = attacher.attach(sandbox.name())?;
            let question = question.clone();
            cx.spawn(move |cx| async move {
                // Port 0 is the sandbox, port 1 the network.
                let mut ports = Ports::new(vec![sandbox.into(), network]);
                loop {
                    let Ok(event) = ports.next(&cx, None, |_| Poll::Pending).await else {
                        break;
                    };
                    let (from, packet) = match event {
                        Event::Packet(from, packet) => (from, packet),
                        Event::Closed(_) | Event::Extra => break,
                        Event::Timer => continue,
                    };
                    if from == 0
                        && let Some(header) = ip::Header::parse(&packet)
                        && header.protocol == ip::protocol::UDP
                        && let Some(datagram) = udp::Datagram::parse(header.payload(&packet))
                        && datagram.destination_port() == 53
                        && let Ok(message) = Message::from_vec(datagram.payload())
                    {
                        for query in message.queries {
                            question(query.name().clone(), query.query_type());
                        }
                    }
                    ports.send(1 - from, packet);
                }
                Ok(())
            });
        }
    });
    destination
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::{AsyncState, RunProc};

    struct Writes {
        bytes: Vec<u8>,
        max: usize,
        pause: bool,
        terminal: Option<Result<usize, ConnError>>,
    }

    /// Every other write waits once, readying its task at once, as a
    /// connection with no room for a moment does.
    impl Connection<AsyncState, RunProc> for Writes {
        fn poll_read(
            &mut self,
            _: &mut Env<'_, AsyncState, RunProc>,
            _: &mut [u8],
        ) -> Poll<Result<usize, ConnError>> {
            Poll::Pending
        }
        fn poll_write(
            &mut self,
            env: &mut Env<'_, AsyncState, RunProc>,
            data: &[u8],
        ) -> Poll<Result<usize, ConnError>> {
            if let Some(result) = self.terminal.take() {
                return Poll::Ready(result);
            }
            let pause = self.pause;
            self.pause = !pause;
            if self.max != usize::MAX && pause {
                env.task_waker().wake_by_ref();
                return Poll::Pending;
            }
            let n = data.len().min(self.max);
            self.bytes.extend_from_slice(&data[..n]);
            Poll::Ready(Ok(n))
        }
        fn poll_shutdown(
            &mut self,
            _: &mut Env<'_, AsyncState, RunProc>,
        ) -> Poll<Result<(), ConnError>> {
            Poll::Ready(Ok(()))
        }
    }

    /// Polls the client's flush once and gives what that poll returned.
    struct FlushOnce<'a>(&'a mut TlsClient<Writes>);

    impl Step<AsyncState, RunProc> for FlushOnce<'_> {
        type Output = Poll<Result<(), ConnError>>;

        fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
            Poll::Ready(self.0.poll_flush(env))
        }
    }

    fn flight(max: usize) -> Vec<u8> {
        let result = Arc::new(fictionet::sync::Mutex::new(Vec::new()));
        let out = result.clone();
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(7),
            move |fcx| async move {
                let conn = Writes {
                    bytes: Vec::new(),
                    max,
                    pause: false,
                    terminal: None,
                };
                let mut client = TlsClient::new(
                    &fcx,
                    conn,
                    &Arc::new(RootCertStore::empty()),
                    "site.test",
                    &[b"http/1.1"],
                    SystemTime::UNIX_EPOCH,
                )?;
                fcx.until_cancelled(client.flush()).await?;
                client.output.bytes.extend_from_slice(b"next flight");
                client.conn.terminal = Some(Ok(0));
                assert_eq!(
                    fcx.run(FlushOnce(&mut client)).await,
                    Poll::Ready(Err(ConnError::Closed))
                );
                client.conn.terminal = Some(Err(ConnError::Broken));
                assert_eq!(
                    fcx.run(FlushOnce(&mut client)).await,
                    Poll::Ready(Err(ConnError::Broken))
                );
                fcx.until_cancelled(client.flush()).await?;
                assert!(client.output.bytes.is_empty());
                *out.lock() = client.conn.bytes;
                Ok(())
            },
        ))
        .unwrap();
        std::mem::take(&mut *result.lock())
    }

    #[test]
    fn tls_short_writes_and_pending_preserve_the_flight() {
        let full = flight(usize::MAX);
        assert!(full.len() > b"next flight".len());
        assert!(full.ends_with(b"next flight"));
        assert_eq!(flight(1), full);
        assert_eq!(flight(7), full);
    }
}
