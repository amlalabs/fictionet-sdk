//! One HTTP/1 connection: a byte stream below, the HTTP/1 engine in the
//! middle, and whatever answers or asks above.

use axum::body::Bytes;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_engines::http1::{Command, Http1, Input, Wire};
use std::{
    io,
    pin::Pin,
    task::{Context, Poll},
};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

/// The longest head, in bytes, the engine reads or writes on a connection.
pub(crate) const HEAD: usize = 8192;

/// How many bytes one read of the stream asks for.
const READ: usize = 16384;

pub(crate) type Engine = Http1<Bytes, HEAD>;

/// What sits above the engine: it takes the engine's events and gives it
/// commands.
pub(crate) trait Above: Source<Command<Bytes>> {
    /// Takes the events it has room for and moves its own work on. True if
    /// it did anything. When it waits, it has left `cx`'s waker with what
    /// it waits for.
    fn poll(&mut self, cx: &mut Context<'_>, engine: &mut Engine) -> bool;
}

pub(crate) struct Connection<IO, A> {
    io: IO,
    engine: Engine,
    pub above: A,
    /// Bytes the engine gave that the stream has not yet taken.
    out: Option<Piece<Bytes>>,
    ended: bool,
    closing: bool,
    buffer: Vec<u8>,
}

/// The stream's bytes as the engine's input, read only when it pulls.
struct Reader<'a, 'c, IO> {
    io: &'a mut IO,
    cx: &'a mut Context<'c>,
    ended: &'a mut bool,
    buffer: &'a mut [u8],
    error: Option<io::Error>,
}

impl<IO: AsyncRead + Unpin> Source<Input<Bytes>> for Reader<'_, '_, IO> {
    fn next(&mut self) -> Option<Input<Bytes>> {
        if *self.ended {
            return None;
        }
        let mut buffer = ReadBuf::new(self.buffer);
        match Pin::new(&mut *self.io).poll_read(self.cx, &mut buffer) {
            Poll::Ready(Ok(())) if buffer.filled().is_empty() => {
                *self.ended = true;
                Some(Input::End)
            }
            Poll::Ready(Ok(())) => Some(Input::Bytes(Piece::new(Bytes::copy_from_slice(
                buffer.filled(),
            )))),
            Poll::Ready(Err(error)) => {
                *self.ended = true;
                self.error = Some(error);
                None
            }
            Poll::Pending => None,
        }
    }
}

impl<IO: AsyncRead + AsyncWrite + Unpin, A: Above> Connection<IO, A> {
    pub fn new(io: IO, engine: Engine, above: A) -> Self {
        Self {
            io,
            engine,
            above,
            out: None,
            ended: false,
            closing: false,
            buffer: vec![0; READ],
        }
    }

    /// Moves bytes, events and commands until nothing more can move now.
    /// Ready once the engine has closed the connection.
    pub fn poll(&mut self, cx: &mut Context<'_>, now: Time) -> Poll<io::Result<()>> {
        loop {
            let mut did = false;
            if let Some(piece) = &mut self.out {
                match Pin::new(&mut self.io).poll_write(cx, piece.as_ref()) {
                    Poll::Ready(Ok(0)) => return Poll::Ready(Err(io::ErrorKind::WriteZero.into())),
                    Poll::Ready(Ok(count)) => {
                        Source::<u8>::skip(piece, count);
                        did = true;
                    }
                    Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                    Poll::Pending => {}
                }
                if piece.is_empty() {
                    self.out = None;
                }
            }
            if self.out.is_none() {
                if self.closing {
                    return Pin::new(&mut self.io).poll_shutdown(cx);
                }
                match Source::<Wire<Bytes>>::next(&mut self.engine) {
                    Some(Wire::Bytes(piece)) => {
                        self.out = Some(piece);
                        did = true;
                    }
                    Some(Wire::Close) => {
                        self.closing = true;
                        did = true;
                    }
                    None => {}
                }
            }
            let mut reader = Reader {
                io: &mut self.io,
                cx,
                ended: &mut self.ended,
                buffer: &mut self.buffer,
                error: None,
            };
            did |= SM::<Input<Bytes>>::step(&mut self.engine, now, &mut reader).is_some();
            if let Some(error) = reader.error {
                return Poll::Ready(Err(error));
            }
            did |= self.above.poll(cx, &mut self.engine);
            did |= SM::<Command<Bytes>>::step(&mut self.engine, now, &mut self.above).is_some();
            if !did {
                return Poll::Pending;
            }
        }
    }
}
