//! The server's side: each request the engine reads becomes a call to a
//! tower service, and the service's response becomes the engine's commands.

use crate::{
    connection::{Above, Connection, Engine, HEAD},
    head::{self, Rest},
};
use axum::{
    body::{Body, Bytes, HttpBody},
    http::{Method, Request, Response, StatusCode, Version},
};
use fictionet_core::{Piece, Source};
use fictionet_engines::http1::{Command, Event};
use fictionet_protocols::http1::Framing;
use fictionet_tokio::{Handle, TcpListener};
use http_body::Frame;
use std::{
    convert::Infallible,
    future::{Future, poll_fn},
    io,
    pin::Pin,
    sync::{Arc, Mutex, MutexGuard, PoisonError},
    task::{Context, Poll, Waker},
};
use tokio::io::{AsyncRead, AsyncWrite};
use tower_service::Service;

/// Serves every connection `listener` accepts, each in its own task on the
/// listener's host, like `axum::serve`. It ends only if accepting fails.
///
/// `service` is an axum `Router` or any tower service of HTTP requests. It
/// is cloned for each connection.
pub async fn serve<S>(handle: &Handle, listener: TcpListener, service: S) -> io::Result<()>
where
    S: Service<Request<Body>, Response = Response<Body>, Error = Infallible>
        + Clone
        + Send
        + 'static,
    S::Future: Send,
{
    loop {
        let (stream, _) = listener.accept().await?;
        let (host, service) = (handle.clone(), service.clone());
        handle.spawn(async move {
            // A connection that fails ends alone. The others go on.
            let _ = serve_connection(&host, stream, service).await;
        });
    }
}

/// Serves one HTTP/1 connection on any byte stream until either side
/// closes it: a `TcpStream`, or TLS or anything else over one.
///
/// Requests are answered one at a time, in order, and the connection is
/// kept open between them as HTTP/1 says. A request body reaches the
/// handler as it arrives, and no more of it is read than the handler has
/// taken. A response body of known length is sent with that length; any
/// other is sent chunked, each frame as it is ready, or until close for an
/// HTTP/1.0 client. A head longer than 8192 bytes, either way, ends the
/// connection. CONNECT is answered 405.
pub async fn serve_connection<IO, S>(handle: &Handle, io: IO, service: S) -> io::Result<()>
where
    IO: AsyncRead + AsyncWrite + Unpin,
    S: Service<Request<Body>, Response = Response<Body>, Error = Infallible>,
{
    let mut connection = Connection::new(io, Engine::server(), Exchange::new(service));
    poll_fn(|cx| connection.poll(cx, handle.now())).await
}

/// The part of a request body that has arrived and not been taken.
#[derive(Default)]
struct Feed {
    chunk: Option<Bytes>,
    ended: bool,
    cut: bool,
    dropped: bool,
    /// Whoever reads the body, when it waits for a chunk.
    reader: Option<Waker>,
    /// The connection, when it waits for the chunk to be taken.
    taker: Option<Waker>,
}

fn lock(feed: &Mutex<Feed>) -> MutexGuard<'_, Feed> {
    feed.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A request body, as the handler holds it.
struct Upload(Arc<Mutex<Feed>>);

impl HttpBody for Upload {
    type Data = Bytes;
    type Error = io::Error;

    fn poll_frame(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, io::Error>>> {
        let mut feed = lock(&self.0);
        if let Some(chunk) = feed.chunk.take() {
            if let Some(waker) = feed.taker.take() {
                waker.wake();
            }
            Poll::Ready(Some(Ok(Frame::data(chunk))))
        } else if feed.cut {
            feed.cut = false;
            feed.ended = true;
            Poll::Ready(Some(Err(io::ErrorKind::UnexpectedEof.into())))
        } else if feed.ended {
            Poll::Ready(None)
        } else {
            feed.reader = Some(cx.waker().clone());
            Poll::Pending
        }
    }
}

impl Drop for Upload {
    fn drop(&mut self) {
        let mut feed = lock(&self.0);
        feed.dropped = true;
        feed.chunk = None;
        if let Some(waker) = feed.taker.take() {
            waker.wake();
        }
    }
}

enum Stage<F> {
    /// Between requests.
    Idle,
    /// A request the service is not yet ready to take.
    Waiting(Box<Request<Body>>),
    Running(Pin<Box<F>>),
    /// The head is written; the body's frames follow.
    Replying {
        body: Body,
        rest: Rest,
    },
    Closed,
}

struct Exchange<S: Service<Request<Body>>> {
    service: S,
    stage: Stage<S::Future>,
    /// The body of the request being read, while it still arrives.
    upload: Option<Arc<Mutex<Feed>>>,
    /// The next command for the engine.
    ready: Option<Command<Bytes>>,
    /// Whether the request being answered was a HEAD.
    head: bool,
    /// Whether it came from an HTTP/1.0 client.
    old: bool,
}

impl<S> Exchange<S>
where
    S: Service<Request<Body>, Response = Response<Body>, Error = Infallible>,
{
    fn new(service: S) -> Self {
        Self {
            service,
            stage: Stage::Idle,
            upload: None,
            ready: None,
            head: false,
            old: false,
        }
    }

    /// Whether the next event can be taken: not while a chunk of the
    /// request body waits for the handler.
    fn room(&mut self, cx: &mut Context<'_>) -> bool {
        match &self.upload {
            Some(feed) => {
                let mut feed = lock(feed);
                if feed.chunk.is_some() && !feed.dropped {
                    feed.taker = Some(cx.waker().clone());
                    false
                } else {
                    true
                }
            }
            None => true,
        }
    }

    fn take(&mut self, event: Event<Bytes, HEAD>) {
        match event {
            Event::Head {
                bytes,
                len,
                framing,
            } => {
                if !matches!(self.stage, Stage::Idle) {
                    // The engine gives one request at a time. Hang up.
                    self.close();
                    self.ready = Some(Command::End);
                    return;
                }
                let Some(parts) = bytes.get(..len).and_then(head::request) else {
                    self.refuse(StatusCode::BAD_REQUEST);
                    return;
                };
                self.head = parts.method == Method::HEAD;
                self.old = parts.version == Version::HTTP_10;
                if parts.method == Method::CONNECT {
                    self.refuse(StatusCode::METHOD_NOT_ALLOWED);
                    return;
                }
                let body = if framing == Framing::Empty {
                    Body::empty()
                } else {
                    let feed = Arc::new(Mutex::new(Feed::default()));
                    self.upload = Some(feed.clone());
                    Body::new(Upload(feed))
                };
                self.stage = Stage::Waiting(Box::new(Request::from_parts(parts, body)));
            }
            Event::Body(piece) => {
                if let Some(feed) = &self.upload {
                    let mut feed = lock(feed);
                    if !feed.dropped {
                        let start = piece.start();
                        let end = start.saturating_add(piece.len());
                        feed.chunk = Some(piece.buffer().slice(start..end));
                        if let Some(waker) = feed.reader.take() {
                            waker.wake();
                        }
                    }
                }
            }
            Event::End => {
                if let Some(feed) = self.upload.take() {
                    let mut feed = lock(&feed);
                    feed.ended = true;
                    if let Some(waker) = feed.reader.take() {
                        waker.wake();
                    }
                }
            }
            Event::Tunnel(_) => {}
            Event::Closed | Event::Error(_) => self.close(),
        }
    }

    /// Answers a request this side will not pass to the service.
    fn refuse(&mut self, status: StatusCode) {
        let mut response = Response::new(Body::empty());
        *response.status_mut() = status;
        self.reply(response);
    }

    /// The engine has closed, or must: nothing more is read or answered.
    fn close(&mut self) {
        if !matches!(self.stage, Stage::Closed) {
            self.stage = Stage::Closed;
            self.ready = None;
        }
        if let Some(feed) = self.upload.take() {
            let mut feed = lock(&feed);
            feed.cut = true;
            if let Some(waker) = feed.reader.take() {
                waker.wake();
            }
        }
    }

    /// Writes the head and chooses how the body is framed.
    fn reply(&mut self, response: Response<Body>) {
        let (parts, body) = response.into_parts();
        let status = parts.status;
        let bodiless = self.head
            || status.is_informational()
            || status == StatusCode::NO_CONTENT
            || status == StatusCode::NOT_MODIFIED;
        let rest = match body.size_hint().exact() {
            _ if bodiless => Rest::None,
            Some(length) => Rest::Length(length),
            None if self.old => Rest::Close,
            None => Rest::Chunked,
        };
        let head = Bytes::from(head::put_response(&parts, rest));
        self.ready = Some(Command::Head(Piece::new(head)));
        self.stage = match rest {
            Rest::None | Rest::Length(0) => Stage::Idle,
            _ => Stage::Replying { body, rest },
        };
    }

    /// Makes the next body command from the response's next frame.
    fn frame(&mut self, cx: &mut Context<'_>) -> bool {
        let Stage::Replying { body, rest } = &mut self.stage else {
            return false;
        };
        match Pin::new(body).poll_frame(cx) {
            Poll::Pending => false,
            Poll::Ready(Some(Ok(frame))) => {
                // Trailers are not sent.
                if let Ok(data) = frame.into_data()
                    && !data.is_empty()
                {
                    let data = match rest {
                        Rest::Chunked => chunk(&data),
                        Rest::Length(left) => {
                            let count = u64::try_from(data.len()).unwrap_or(u64::MAX);
                            *left = left.saturating_sub(count);
                            data
                        }
                        _ => data,
                    };
                    // With these bytes a body of known length is whole, and
                    // the engine may read the next request at once.
                    if *rest == Rest::Length(0) {
                        self.stage = Stage::Idle;
                    }
                    self.ready = Some(Command::Body(Piece::new(data)));
                }
                true
            }
            Poll::Ready(end) => {
                // A body that fails, or ends short of the length it named,
                // cannot be finished: ending it here closes the connection.
                self.ready = match (end, *rest) {
                    (None, Rest::Chunked) => {
                        Some(Command::Body(Piece::new(Bytes::from_static(b"0\r\n\r\n"))))
                    }
                    (None, Rest::Length(0)) => None,
                    _ => Some(Command::End),
                };
                self.stage = Stage::Idle;
                true
            }
        }
    }

    /// Moves the request on: into the service, then through its future,
    /// then through the response's body.
    fn work(&mut self, cx: &mut Context<'_>) -> bool {
        let mut did = false;
        loop {
            match std::mem::replace(&mut self.stage, Stage::Idle) {
                Stage::Waiting(request) => match self.service.poll_ready(cx) {
                    Poll::Ready(Ok(())) => {
                        self.stage = Stage::Running(Box::pin(self.service.call(*request)));
                        did = true;
                    }
                    Poll::Ready(Err(never)) => match never {},
                    Poll::Pending => {
                        self.stage = Stage::Waiting(request);
                        return did;
                    }
                },
                Stage::Running(mut future) => match future.as_mut().poll(cx) {
                    Poll::Ready(Ok(response)) => {
                        self.reply(response);
                        return true;
                    }
                    Poll::Ready(Err(never)) => match never {},
                    Poll::Pending => {
                        self.stage = Stage::Running(future);
                        return did;
                    }
                },
                stage => {
                    self.stage = stage;
                    return self.frame(cx) || did;
                }
            }
        }
    }
}

/// One chunk of a chunked body: its size, the bytes, and the line end.
fn chunk(data: &[u8]) -> Bytes {
    let mut out = format!("{:x}\r\n", data.len()).into_bytes();
    out.extend_from_slice(data);
    out.extend_from_slice(b"\r\n");
    Bytes::from(out)
}

impl<S: Service<Request<Body>>> Source<Command<Bytes>> for Exchange<S> {
    fn next(&mut self) -> Option<Command<Bytes>> {
        self.ready.take()
    }
}

impl<S> Above for Exchange<S>
where
    S: Service<Request<Body>, Response = Response<Body>, Error = Infallible>,
{
    fn poll(&mut self, cx: &mut Context<'_>, engine: &mut Engine) -> bool {
        let mut did = false;
        while !matches!(self.stage, Stage::Closed)
            && self.room(cx)
            && let Some(event) = Source::<Event<Bytes, HEAD>>::next(engine)
        {
            self.take(event);
            did = true;
        }
        if self.ready.is_none() {
            did |= self.work(cx);
        }
        did
    }
}
