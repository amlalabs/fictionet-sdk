//! Host HTTP requests run on an owned Tokio runtime. The world drives its
//! request body, and bounded channels carry bytes in both directions.

use std::future::poll_fn;
use std::io;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};
use std::time::Duration;

use bytes::Bytes;
use http::{Method, Request, Response};
use http_body::{Body as _, Frame, SizeHint};
use http_body_util::BodyExt;
use hyper_util::client::legacy::{
    Client as HttpClient,
    connect::{Connection, HttpConnector},
};
use hyper_util::rt::{TokioExecutor, TokioIo, TokioTimer};
use tokio::runtime::Runtime;
use tokio::sync::{Semaphore, mpsc};
use tokio::task::AbortHandle;
use tokio_util::sync::PollSender;
use tower_service::Service;

use fictionet::Error;
use fictionet::stdlib::layer::Budget;
use fictionet::stdlib::services::tls::client_session_store;
use fictionet::stdlib::web::httpd::Body;

mod tls;

use tls::{Sessions, TlsStream};

/// An HTTP/1.1 client using host DNS, pooled sockets and verified TLS.
/// It works with any executor; its runtime only drives host I/O.
pub struct Client {
    http: HttpClient<Connector, http_body_util::combinators::BoxBody<Bytes, Error>>,
    slots: Arc<Semaphore>,
    runtime: Option<Runtime>,
}

impl fictionet::stdlib::web::Upstream for Client {
    fn request(self: Arc<Self>, request: Request<Body>) -> fictionet::stdlib::web::UpstreamFuture {
        Box::pin(self.send(request))
    }
}

impl Client {
    /// A budget for one client's TLS when its owner has none of its own:
    /// room for the handshakes and records of its 64 exchanges at once.
    pub const TLS_BUDGET: usize = 16 << 20;

    /// Creates a client with the Mozilla root store, no redirects or host
    /// proxy settings, and no response timeout. Model calls and event
    /// streams may remain quiet for minutes.
    ///
    /// Its TLS connections, and the sessions it keeps to resume them, are
    /// paid from `budget`. A connection whose charge the budget refuses
    /// waits until memory frees; one that needs more than the whole budget
    /// fails its request. Fails if `budget` cannot hold the session store.
    pub fn new(budget: &Budget) -> Result<Self, Error> {
        Self::with_timeout(budget, Duration::from_secs(30))
    }

    fn with_timeout(budget: &Budget, timeout: Duration) -> Result<Self, Error> {
        let roots =
            rustls::RootCertStore::from_iter(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
        let tls = rustls::ClientConfig::builder_with_provider(Arc::new(
            rustls::crypto::ring::default_provider(),
        ))
        .with_safe_default_protocol_versions()
        .expect("ring supports the default TLS versions")
        .with_root_certificates(roots)
        .with_no_client_auth();
        Self::with_config(tls, budget, timeout, 64)
    }

    fn with_config(
        mut tls: rustls::ClientConfig,
        budget: &Budget,
        timeout: Duration,
        exchanges: usize,
    ) -> Result<Self, Error> {
        tls.alpn_protocols = vec![b"http/1.1".to_vec()];
        let sessions = Sessions::new(client_session_store(budget)?);
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(1)
            .enable_all()
            .thread_name("fictionet-upstream")
            .build()
            .expect("create the upstream runtime");
        let mut tcp = HttpConnector::new();
        tcp.enforce_http(false);
        tcp.set_nodelay(true);
        let http = HttpClient::builder(TokioExecutor::new())
            .pool_timer(TokioTimer::new())
            .pool_idle_timeout(Duration::from_secs(90))
            .http1_max_buf_size(400 * 1024)
            .build(Connector {
                tcp,
                tls: Arc::new(tls),
                sessions,
                budget: budget.clone(),
                timeout,
            });
        Ok(Self {
            http,
            slots: Arc::new(Semaphore::new(exchanges)),
            runtime: Some(runtime),
        })
    }

    async fn send(self: Arc<Self>, request: Request<Body>) -> Result<Response<Body>, Error> {
        let (mut parts, body) = request.into_parts();
        let length = body.remaining();
        if !parts.headers.contains_key(http::header::CONTENT_LENGTH)
            && let Some(length) = length
            && (length > 0
                || !matches!(
                    parts.method,
                    Method::GET
                        | Method::HEAD
                        | Method::DELETE
                        | Method::OPTIONS
                        | Method::TRACE
                        | Method::CONNECT
                ))
        {
            parts
                .headers
                .insert(http::header::CONTENT_LENGTH, length.into());
        }
        parts.version = http::Version::HTTP_11;
        let replay = if idempotent(&parts.method) {
            body.bytes()
        } else {
            None
        };
        let replay = replay.map(|bytes| {
            Request::from_parts(
                parts.clone(),
                http_body_util::Full::new(Bytes::from_owner(bytes))
                    .map_err(|never| match never {})
                    .boxed(),
            )
        });
        let (sender, receiver) = mpsc::channel(1);
        let mut upload = Upload {
            body: Some(body),
            data: Bytes::new(),
            sender: Some(PollSender::new(sender)),
            stopped: false,
        };
        let outgoing = Request::from_parts(
            parts,
            UploadBody {
                receiver,
                remaining: length,
                yielded: false,
            }
            .boxed(),
        );
        let permit = self.slots.clone().acquire_owned().await?;
        let (head, response) = tokio::sync::oneshot::channel();
        let (sender, receiver) = mpsc::channel(1);
        let http = self.http.clone();
        let task = self.runtime.as_ref().unwrap().spawn(async move {
            let _permit = permit;
            let mut result = http.request(outgoing).await;
            if let Some(replay) = replay
                && result.as_ref().err().is_some_and(|error| retryable(error))
            {
                result = http.request(replay).await;
            }
            let response = match result {
                Ok(response) => response,
                Err(error) => {
                    let _ = head.send(Err(failure(error)));
                    return;
                }
            };
            if response
                .headers()
                .contains_key(http::header::TRANSFER_ENCODING)
                && response
                    .headers()
                    .contains_key(http::header::CONTENT_LENGTH)
            {
                let _ = head.send(Err(Error::msg(
                    "the upstream response has both transfer encoding and content length",
                )));
                return;
            }
            if response.status() == http::StatusCode::SWITCHING_PROTOCOLS {
                let _ = head.send(Err(Error::msg(
                    "upstream protocol upgrades are unsupported",
                )));
                return;
            }
            let remaining = response.body().size_hint().exact();
            let (parts, mut body) = response.into_parts();
            if head.send(Ok((parts, remaining))).is_err() {
                return;
            }
            loop {
                if body.is_end_stream() {
                    return;
                }
                match body.frame().await.transpose() {
                    Ok(Some(frame)) => {
                        let Ok(mut bytes) = frame.into_data() else {
                            continue;
                        };
                        while !bytes.is_empty() {
                            if sender
                                .send(Ok(bytes.split_to(bytes.len().min(8192))))
                                .await
                                .is_err()
                            {
                                return;
                            }
                        }
                    }
                    Ok(None) => return,
                    Err(error) => {
                        let _ = sender.send(Err(error.into())).await;
                        return;
                    }
                }
            }
        });
        let abort = Abort(task.abort_handle());
        let mut response = Box::pin(response);
        let head = poll_fn(|cx| {
            if let Poll::Ready(result) = response.as_mut().poll(cx) {
                return Poll::Ready(result.map_err(Error::from).and_then(|head| head));
            }
            if let Err(error) = upload.poll(cx) {
                return Poll::Ready(Err(error));
            }
            Poll::Pending
        })
        .await?;
        if head.0.status.is_client_error() || head.0.status.is_server_error() {
            // A rejection ends the upload. Keep its channel alive until the
            // response ends, so an unfinished request cannot cut off the reply.
            upload.stopped = true;
            upload.body = None;
            upload.data = Bytes::new();
        }
        Ok(Response::from_parts(
            head.0,
            Body::Stream(Box::pin(Incoming {
                receiver,
                upload,
                _abort: abort,
                _client: self,
                remaining: head.1,
                done: false,
            })),
        ))
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        // The last owner may be dropped inside another runtime's task.
        if let Some(runtime) = self.runtime.take() {
            runtime.shutdown_background();
        }
    }
}

fn causes<'a>(
    error: &'a (dyn std::error::Error + 'static),
) -> impl Iterator<Item = &'a (dyn std::error::Error + 'static)> {
    std::iter::successors(Some(error), |e| e.source())
}

fn idempotent(method: &Method) -> bool {
    matches!(
        *method,
        Method::GET | Method::HEAD | Method::PUT | Method::DELETE | Method::OPTIONS | Method::TRACE
    )
}

fn retryable(error: &(dyn std::error::Error + 'static)) -> bool {
    causes(error).any(|e| {
        e.downcast_ref::<hyper::Error>()
            .is_some_and(|e| e.is_incomplete_message())
            || e.downcast_ref::<io::Error>().is_some_and(|e| {
                matches!(
                    e.kind(),
                    io::ErrorKind::ConnectionReset
                        | io::ErrorKind::BrokenPipe
                        | io::ErrorKind::UnexpectedEof
                )
            })
    })
}

fn failure(error: hyper_util::client::legacy::Error) -> Error {
    if causes(&error).any(|e| e.is::<tokio::time::error::Elapsed>()) {
        return Error::msg("connecting timed out");
    }
    if causes(&error).any(|e| {
        e.downcast_ref::<hyper::Error>()
            .is_some_and(|e| e.is_parse_status())
    }) {
        return Error::msg("the upstream response is malformed: invalid HTTP start line");
    }
    Error::msg(fictionet::ErrorChain(&error).to_string())
}

type BoxError = Box<dyn std::error::Error + Send + Sync>;

/// Opens TCP connections, and TLS over them for `https`, each paid from
/// the client's budget.
#[derive(Clone)]
struct Connector {
    tcp: HttpConnector,
    tls: Arc<rustls::ClientConfig>,
    sessions: Sessions,
    budget: Budget,
    timeout: Duration,
}

impl Service<http::Uri> for Connector {
    type Response = Io;
    type Error = BoxError;
    type Future = Pin<Box<dyn Future<Output = Result<Io, BoxError>> + Send>>;

    fn poll_ready(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), BoxError>> {
        self.tcp.poll_ready(cx).map_err(Into::into)
    }

    fn call(&mut self, uri: http::Uri) -> Self::Future {
        let name = match uri.scheme_str() {
            Some("http") => None,
            Some("https") => {
                // An IPv6 literal keeps its brackets in the URI's host.
                let host = uri.host().unwrap_or_default();
                let host = host.trim_start_matches('[').trim_end_matches(']');
                match rustls::pki_types::ServerName::try_from(host.to_owned()) {
                    Ok(name) => Some(name),
                    Err(error) => return Box::pin(async move { Err(error.into()) }),
                }
            }
            scheme => {
                let error = format!("unsupported scheme {}", scheme.unwrap_or("(none)"));
                return Box::pin(async move { Err(error.into()) });
            }
        };
        let connect = self.tcp.call(uri);
        let tls = self.tls.clone();
        let sessions = self.sessions.clone();
        let budget = self.budget.clone();
        let timeout = self.timeout;
        Box::pin(async move {
            let inner = tokio::time::timeout(timeout, async move {
                let tcp = connect.await?;
                Ok::<_, BoxError>(match name {
                    None => Socket::Plain(tcp),
                    Some(name) => Socket::Tls(Box::new(
                        TlsStream::connect(tcp, tls, name, &budget, &sessions).await?,
                    )),
                })
            })
            .await??;
            Ok(Io {
                inner,
                write_failed: false,
            })
        })
    }
}

enum Socket {
    Plain(TokioIo<tokio::net::TcpStream>),
    Tls(Box<TlsStream>),
}

impl Socket {
    fn connected(&self) -> hyper_util::client::legacy::connect::Connected {
        match self {
            Socket::Plain(tcp) => tcp.connected(),
            Socket::Tls(tls) => tls.tcp().connected(),
        }
    }
}

impl hyper::rt::Read for Socket {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: hyper::rt::ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        match self.get_mut() {
            Socket::Plain(tcp) => Pin::new(tcp).poll_read(cx, buf),
            Socket::Tls(tls) => Pin::new(tls).poll_read(cx, buf),
        }
    }
}

impl hyper::rt::Write for Socket {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        bytes: &[u8],
    ) -> Poll<io::Result<usize>> {
        match self.get_mut() {
            Socket::Plain(tcp) => Pin::new(tcp).poll_write(cx, bytes),
            Socket::Tls(tls) => Pin::new(tls).poll_write(cx, bytes),
        }
    }

    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        match self.get_mut() {
            Socket::Plain(tcp) => Pin::new(tcp).poll_flush(cx),
            Socket::Tls(tls) => Pin::new(tls).poll_flush(cx),
        }
    }

    fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        match self.get_mut() {
            Socket::Plain(tcp) => Pin::new(tcp).poll_shutdown(cx),
            Socket::Tls(tls) => Pin::new(tls).poll_shutdown(cx),
        }
    }
}

// Let HTTP framing decide whether a TLS EOF truncated a response, and let
// a buffered response be read when a server closes during an upload.
// After a write fails, stop uploading and let the response or read error
// determine the exchange's result.
struct Io {
    inner: Socket,
    write_failed: bool,
}

impl Connection for Io {
    fn connected(&self) -> hyper_util::client::legacy::connect::Connected {
        self.inner.connected()
    }
}

impl hyper::rt::Read for Io {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: hyper::rt::ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        match Pin::new(&mut self.inner).poll_read(cx, buf) {
            Poll::Ready(Err(error)) if error.kind() == io::ErrorKind::UnexpectedEof => {
                Poll::Ready(Ok(()))
            }
            result => result,
        }
    }
}

impl hyper::rt::Write for Io {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        bytes: &[u8],
    ) -> Poll<io::Result<usize>> {
        if self.write_failed {
            return Poll::Pending;
        }
        match Pin::new(&mut self.inner).poll_write(cx, bytes) {
            Poll::Ready(Err(_)) => {
                self.write_failed = true;
                cx.waker().wake_by_ref();
                Poll::Pending
            }
            result => result,
        }
    }

    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        if self.write_failed {
            return Poll::Pending;
        }
        match Pin::new(&mut self.inner).poll_flush(cx) {
            Poll::Ready(Err(_)) => {
                self.write_failed = true;
                cx.waker().wake_by_ref();
                Poll::Pending
            }
            result => result,
        }
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.inner).poll_shutdown(cx)
    }
}

struct Abort(AbortHandle);
impl Drop for Abort {
    fn drop(&mut self) {
        self.0.abort();
    }
}

struct UploadBody {
    receiver: mpsc::Receiver<Result<Bytes, Error>>,
    remaining: Option<u64>,
    yielded: bool,
}

impl http_body::Body for UploadBody {
    type Data = Bytes;
    type Error = Error;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, Error>>> {
        // Hyper drains ready body frames in its write loop. A producer on
        // another thread can refill even a one-slot channel continuously.
        // Bound that loop so the connection also polls for an early response.
        if self.yielded {
            self.yielded = false;
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        let result = std::task::ready!(self.receiver.poll_recv(cx));
        self.yielded = result.is_some();
        if let Some(Ok(bytes)) = &result
            && let Some(remaining) = &mut self.remaining
        {
            *remaining = remaining.saturating_sub(bytes.len() as u64);
        }
        Poll::Ready(result.map(|r| r.map(Frame::data)))
    }

    fn is_end_stream(&self) -> bool {
        self.remaining == Some(0)
    }

    fn size_hint(&self) -> SizeHint {
        self.remaining
            .map_or_else(SizeHint::default, SizeHint::with_exact)
    }
}

struct Upload {
    body: Option<Body>,
    data: Bytes,
    sender: Option<PollSender<Result<Bytes, Error>>>,
    stopped: bool,
}

impl Upload {
    fn poll(&mut self, cx: &mut Context<'_>) -> Result<(), Error> {
        if self.stopped {
            return Ok(());
        }
        loop {
            let Some(sender) = &mut self.sender else {
                return Ok(());
            };
            match sender.poll_reserve(cx) {
                Poll::Pending => return Ok(()),
                Poll::Ready(Err(_)) => {
                    self.sender = None;
                    self.body = None;
                    return Ok(());
                }
                Poll::Ready(Ok(())) => {}
            }
            if !self.data.is_empty() {
                let bytes = self.data.split_to(self.data.len().min(64 * 1024));
                if sender.send_item(Ok(bytes)).is_err() {
                    self.sender = None;
                    self.body = None;
                } else {
                    cx.waker().wake_by_ref();
                }
                return Ok(());
            }
            let Some(body) = &mut self.body else {
                self.sender = None;
                return Ok(());
            };
            match body.poll_next(cx) {
                Poll::Ready(Some(Ok(frame))) => {
                    self.data = Bytes::from_owner(frame);
                }
                Poll::Ready(Some(Err(error))) => return Err(error),
                Poll::Ready(None) => self.body = None,
                Poll::Pending => return Ok(()),
            }
        }
    }
}

struct Incoming {
    receiver: mpsc::Receiver<Result<Bytes, Error>>,
    upload: Upload,
    _abort: Abort,
    _client: Arc<Client>,
    remaining: Option<u64>,
    done: bool,
}

/// What it receives comes from outside the world and is paid by no budget.
impl fictionet::stdlib::layer::Audit for Incoming {
    fn audit(&self, _: &mut fictionet::stdlib::layer::Held) {}
}

impl fictionet::stdlib::web::httpd::BodyStream for Incoming {
    fn poll_next(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<fictionet::Chunk, Error>>> {
        let this = self.get_mut();
        if this.done || this.remaining == Some(0) {
            this.done = true;
            return Poll::Ready(None);
        }
        if let Err(error) = this.upload.poll(cx) {
            this.done = true;
            return Poll::Ready(Some(Err(error)));
        }
        match std::task::ready!(this.receiver.poll_recv(cx)) {
            Some(Ok(bytes)) => {
                if let Some(remaining) = &mut this.remaining {
                    *remaining = remaining.saturating_sub(bytes.len() as u64);
                }
                Poll::Ready(Some(Ok(fictionet::Chunk::unpaid(bytes.to_vec()))))
            }
            result => {
                this.done = true;
                Poll::Ready(result.map(|r| r.map(|bytes| fictionet::Chunk::unpaid(bytes.to_vec()))))
            }
        }
    }

    fn is_end_stream(&self) -> bool {
        self.done
    }

    fn remaining(&self) -> Option<u64> {
        self.remaining
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
