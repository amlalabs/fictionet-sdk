//! hyper's server with the common application on it, in this process. No
//! runtime is needed: the harness polls the connection until nothing moves.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::future::{Future, poll_fn};
use std::io;
use std::pin::Pin;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Wake, Waker};

use hyper::body::{Body, Bytes, Frame, Incoming, SizeHint};
use hyper::header::HeaderValue;
use hyper::rt::{Read, ReadBufCursor, Write};
use hyper::server::conn::http1::Builder;
use hyper::service::service_fn;
use hyper::{HeaderMap, Request, Response, StatusCode, Version};

use super::link::Link;
use super::reply::{Framing, Reply};
use super::seen::{FIELD, Fields, Seen, add};

/// The two directions of a connection.
#[derive(Default)]
struct Stream {
    input: VecDeque<u8>,
    ended: bool,
    output: Vec<u8>,
    closed: bool,
}

/// The server's end of a [`Stream`].
struct End(Rc<RefCell<Stream>>);

impl Read for End {
    fn poll_read(
        self: Pin<&mut Self>,
        _: &mut Context<'_>,
        mut buffer: ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        let mut stream = self.0.borrow_mut();
        if stream.input.is_empty() && !stream.ended {
            // The harness polls again when it has sent something.
            return Poll::Pending;
        }
        let length = stream.input.len().min(buffer.remaining());
        let octets: Vec<u8> = stream.input.drain(..length).collect();
        buffer.put_slice(&octets);
        Poll::Ready(Ok(()))
    }
}

impl Write for End {
    fn poll_write(
        self: Pin<&mut Self>,
        _: &mut Context<'_>,
        octets: &[u8],
    ) -> Poll<io::Result<usize>> {
        self.0.borrow_mut().output.extend_from_slice(octets);
        Poll::Ready(Ok(octets.len()))
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        self.0.borrow_mut().closed = true;
        Poll::Ready(Ok(()))
    }
}

/// The content of a response.
struct Content {
    octets: Bytes,
    /// hyper is told the length, and so delimits it by that.
    sized: bool,
}

impl Body for Content {
    type Data = Bytes;
    type Error = hyper::Error;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, hyper::Error>>> {
        let octets = std::mem::take(&mut self.octets);
        Poll::Ready((!octets.is_empty()).then(|| Ok(Frame::data(octets))))
    }

    fn size_hint(&self) -> SizeHint {
        if self.sized {
            SizeHint::with_exact(self.octets.len() as u64)
        } else {
            SizeHint::default()
        }
    }
}

fn fields(map: &HeaderMap) -> Fields {
    let mut fields = Fields::new();
    for (name, value) in map {
        add(&mut fields, name.as_str().as_bytes(), value.as_bytes());
    }
    fields
}

/// The answer to a body that breaks the rules.
fn refuse() -> Response<Content> {
    let mut response = Response::new(Content {
        octets: Bytes::new(),
        sized: true,
    });
    *response.status_mut() = StatusCode::BAD_REQUEST;
    response
        .headers_mut()
        .insert("connection", HeaderValue::from_static("close"));
    response
}

/// The application: it reads all of a request and says what it understood.
async fn answer(request: Request<Incoming>) -> Result<Response<Content>, hyper::Error> {
    let (head, mut body) = request.into_parts();
    let mut fields_of_head = fields(&head.headers);
    let host = fields_of_head.remove(&b"host"[..]).unwrap_or_default();
    let mut seen = Seen {
        method: head.method.as_str().into(),
        target: head.uri.to_string().into(),
        version: match head.version {
            Version::HTTP_10 => b"1.0".to_vec(),
            _ => b"1.1".to_vec(),
        },
        authority: head.uri.authority().map_or(host, |a| a.as_str().into()),
        fields: fields_of_head,
        ..Seen::default()
    };
    while let Some(frame) = poll_fn(|cx| Pin::new(&mut body).poll_frame(cx)).await {
        // The answer to a broken body is up to the application.
        let Ok(frame) = frame else {
            return Ok(refuse());
        };
        match frame.into_data() {
            Ok(data) => seen.content.extend_from_slice(&data),
            Err(frame) => seen.trailers = frame.trailers_ref().map(fields).unwrap_or_default(),
        }
    }
    let reply = Reply::to(&seen.target);
    let mut response = Response::builder()
        .status(reply.status)
        .header(FIELD, seen.write());
    if reply.framing == Framing::Close {
        response = response.header("connection", "close");
    }
    let response = response.body(Content {
        octets: reply.content(false).into(),
        sized: reply.framing == Framing::Length,
    });
    Ok(response.expect("the parts of the response are right"))
}

/// Notes that a poll is due.
struct Due(AtomicBool);

impl Wake for Due {
    fn wake(self: Arc<Self>) {
        self.0.store(true, Ordering::Relaxed);
    }
}

/// hyper as a server on a connection.
pub struct Server {
    stream: Rc<RefCell<Stream>>,
    connection: Option<Pin<Box<dyn Future<Output = hyper::Result<()>>>>>,
    due: Arc<Due>,
    /// What [`Link::output`] gives.
    output: Vec<u8>,
}

impl Default for Server {
    fn default() -> Self {
        let stream = Rc::<RefCell<Stream>>::default();
        let connection = Builder::new()
            .half_close(true)
            .serve_connection(End(Rc::clone(&stream)), service_fn(answer));
        Self {
            stream,
            connection: Some(Box::pin(connection)),
            due: Arc::new(Due(AtomicBool::new(false))),
            output: Vec::new(),
        }
    }
}

impl Server {
    fn settle(&mut self) {
        let waker = Waker::from(Arc::clone(&self.due));
        let mut context = Context::from_waker(&waker);
        while let Some(connection) = &mut self.connection {
            self.due.0.store(false, Ordering::Relaxed);
            if connection.as_mut().poll(&mut context).is_ready() {
                // A connection that is dropped is closed.
                self.connection = None;
                self.stream.borrow_mut().closed = true;
            } else if !self.due.0.load(Ordering::Relaxed) {
                break;
            }
        }
        let mut stream = self.stream.borrow_mut();
        self.output.append(&mut stream.output);
    }
}

impl Link for Server {
    fn send(&mut self, octets: &[u8]) {
        self.stream.borrow_mut().input.extend(octets);
        self.settle();
    }

    fn finish(&mut self) {
        self.stream.borrow_mut().ended = true;
        self.settle();
    }

    fn wait(&mut self, _: &dyn Fn(&[u8]) -> bool) {}

    fn output(&self) -> &[u8] {
        &self.output
    }

    fn closed(&self) -> bool {
        self.stream.borrow().closed
    }
}
