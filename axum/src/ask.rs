//! The client's side: one request written, one response read.

use crate::{
    connection::{Above, Connection, Engine, HEAD},
    head::{self, Rest},
};
use axum::{
    body::Bytes,
    http::{Method, Request, Response, response},
};
use fictionet_core::{Piece, Source};
use fictionet_engines::http1::{Command, Event};
use fictionet_protocols::http1;
use fictionet_tokio::Handle;
use std::{future::poll_fn, io, task::Context};
use tokio::io::{AsyncRead, AsyncWrite};

/// Sends one request on a connected byte stream, reads the whole response
/// and closes the stream.
///
/// The request's `host` field, or else its URI, must name the host. The
/// error is `InvalidInput` for a request HTTP/1 cannot carry, `InvalidData`
/// for a response that is not HTTP/1, and `UnexpectedEof` if the stream
/// ends before the response does.
pub async fn request<IO>(
    handle: &Handle,
    io: IO,
    request: Request<Bytes>,
) -> io::Result<Response<Bytes>>
where
    IO: AsyncRead + AsyncWrite + Unpin,
{
    let (parts, body) = request.into_parts();
    let sends =
        !body.is_empty() || [Method::POST, Method::PUT, Method::PATCH].contains(&parts.method);
    let rest = if sends {
        Rest::Length(u64::try_from(body.len()).unwrap_or(u64::MAX))
    } else {
        Rest::None
    };
    let head = head::put_request(&parts, rest).ok_or(io::ErrorKind::InvalidInput)?;
    let ask = Ask {
        head: Some(Bytes::from(head)),
        body: Some(body).filter(|body| !body.is_empty()),
        method: if parts.method == Method::HEAD {
            http1::Method::Head
        } else if parts.method == Method::CONNECT {
            return Err(io::ErrorKind::InvalidInput.into());
        } else {
            http1::Method::Other
        },
        parts: None,
        text: Vec::new(),
        answer: None,
        hang_up: false,
    };
    let mut connection = Connection::new(io, Engine::client(), ask);
    poll_fn(|cx| connection.poll(cx, handle.now())).await?;
    match connection.above.answer.take() {
        Some(answer) => answer,
        None => Err(io::ErrorKind::UnexpectedEof.into()),
    }
}

struct Ask {
    head: Option<Bytes>,
    body: Option<Bytes>,
    method: http1::Method,
    parts: Option<response::Parts>,
    text: Vec<u8>,
    answer: Option<io::Result<Response<Bytes>>>,
    /// Set once the answer is known, to close the connection.
    hang_up: bool,
}

impl Ask {
    fn finish(&mut self, answer: io::Result<Response<Bytes>>) {
        if self.answer.is_none() {
            self.answer = Some(answer);
            self.hang_up = true;
        }
    }
}

impl Source<Command<Bytes>> for Ask {
    fn next(&mut self) -> Option<Command<Bytes>> {
        if let Some(head) = self.head.take() {
            Some(Command::Head(Piece::new(head)))
        } else if let Some(body) = self.body.take() {
            Some(Command::Body(Piece::new(body)))
        } else if self.hang_up {
            self.hang_up = false;
            Some(Command::End)
        } else {
            None
        }
    }
}

impl Above for Ask {
    fn poll(&mut self, _cx: &mut Context<'_>, engine: &mut Engine) -> bool {
        let mut did = false;
        while let Some(event) = Source::<Event<Bytes, HEAD>>::next(engine) {
            did = true;
            match event {
                Event::Head { bytes, len, .. } => {
                    match bytes
                        .get(..len)
                        .and_then(|head| head::response(head, self.method))
                    {
                        Some(parts) => self.parts = Some(parts),
                        None => self.finish(Err(io::ErrorKind::InvalidData.into())),
                    }
                }
                Event::Body(piece) => self.text.extend_from_slice(piece.as_ref()),
                Event::End => {
                    // An interim response (1xx) is followed by the real one.
                    if let Some(parts) = self.parts.take()
                        && !parts.status.is_informational()
                    {
                        let text = Bytes::from(std::mem::take(&mut self.text));
                        self.finish(Ok(Response::from_parts(parts, text)));
                    }
                }
                Event::Tunnel(_) => {}
                Event::Closed => self.finish(Err(io::ErrorKind::UnexpectedEof.into())),
                Event::Error(_) => self.finish(Err(io::ErrorKind::InvalidData.into())),
            }
        }
        did
    }
}
