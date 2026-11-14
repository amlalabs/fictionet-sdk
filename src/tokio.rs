//! Hands stdlib connections to tokio-based libraries such as hyper and
//! axum.
//!
//! Read this page when a world serves a connection with a library that
//! expects tokio's `AsyncRead` and `AsyncWrite`. Fictionet's own
//! [`Connection`](crate::stdlib::network::Connection) trait is not tied to any runtime. Calling
//! [`into_tokio`](ConnectionTokioExt::into_tokio) on a connection wraps it
//! in a [`Compat`], which implements tokio's traits. Nothing in the core
//! depends on this module, which the opt-in `tokio` feature turns on.
//!
//! A library that spawns tasks or sets timers on tokio needs the world to
//! run on a tokio runtime: [`block_on`](crate::block_on) is not one. Await
//! [`run`](crate::run) inside `#[tokio::main]` instead.
//!
//! Here a TLS connection is finished and written to with tokio's
//! `AsyncWriteExt`:
//!
//! ```
//! use fictionet::prelude::*;
//! use tokio::io::AsyncWriteExt;
//! # use std::sync::Arc;
//! # use fictionet::{Cx, Result, stdlib::{network::tcp, services::tls}};
//! # async fn serve(fcx: Cx, hello: tls::ClientHello<tcp::TcpConnection>, config: Arc<rustls::ServerConfig>) -> Result {
//!
//! let conn = fcx.until_cancelled(hello.finish(config)).await?;
//! let mut io = conn.into_tokio(&fcx);
//! io.write_all(b"HTTP/1.1 204 No Content\r\n\r\n").await?;
//! # Ok(())
//! # }
//! ```

use std::pin::Pin;
use std::task::{Context, Poll};

use crate::{Cx, RunConnection};

/// Adds [`into_tokio`](ConnectionTokioExt::into_tokio) to every
/// [`RunConnection`]. Imported by [`prelude`](crate::prelude).
pub trait ConnectionTokioExt: RunConnection + Sized {
    /// Wraps this connection in a [`Compat`], which implements tokio's
    /// `AsyncRead` and `AsyncWrite`.
    ///
    /// The wrapper keeps a clone of `fcx`, because tokio's traits take no
    /// context. Its reads and writes still stop when `fcx`'s
    /// [region](crate::Cx#regions) is cancelled: they fail with an I/O
    /// error whose source is
    /// [`ConnError::Cancelled`](crate::stdlib::network::ConnError::Cancelled), since
    /// an I/O error is the only way tokio's traits can report it. Every
    /// [`ConnError`](crate::stdlib::network::ConnError) converts the same way, with
    /// the matching I/O error kind, such as `ConnectionReset`, by
    /// `ConnError`'s `From` impl for `std::io::Error`.
    fn into_tokio(self, fcx: &Cx) -> Compat<Self> {
        Compat {
            inner: self,
            fcx: fcx.clone(),
        }
    }
}

impl<C: RunConnection> ConnectionTokioExt for C {}

/// A [`RunConnection`] with tokio's `AsyncRead` and `AsyncWrite`. Made by
/// [`into_tokio`](ConnectionTokioExt::into_tokio).
pub struct Compat<C> {
    inner: C,
    fcx: Cx,
}

impl<C> Compat<C> {
    /// Borrows the underlying simulated connection.
    pub fn get_ref(&self) -> &C {
        &self.inner
    }

    /// Unwraps the connection inside.
    pub fn into_inner(self) -> C {
        self.inner
    }
}

impl<C: RunConnection + Unpin> ::tokio::io::AsyncRead for Compat<C> {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ::tokio::io::ReadBuf<'_>,
    ) -> Poll<std::io::Result<()>> {
        let this = self.get_mut();
        let (inner, fcx) = (&mut this.inner, &this.fcx);
        let unfilled = buf.initialize_unfilled();
        match fcx.poll_unless_cancelled(cx, |env| inner.poll_read(env, unfilled)) {
            Poll::Ready(Ok(n)) => {
                buf.advance(n);
                Poll::Ready(Ok(()))
            }
            Poll::Ready(Err(e)) => Poll::Ready(Err(e.into())),
            Poll::Pending => Poll::Pending,
        }
    }
}

impl<C: RunConnection + Unpin> ::tokio::io::AsyncWrite for Compat<C> {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        data: &[u8],
    ) -> Poll<std::io::Result<usize>> {
        let this = self.get_mut();
        let (inner, fcx) = (&mut this.inner, &this.fcx);
        fcx.poll_unless_cancelled(cx, |env| inner.poll_write(env, data))
            .map_err(std::io::Error::from)
    }

    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        let this = self.get_mut();
        let (inner, fcx) = (&mut this.inner, &this.fcx);
        fcx.poll_unless_cancelled(cx, |env| inner.poll_flush(env))
            .map_err(std::io::Error::from)
    }

    fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        let this = self.get_mut();
        let (inner, fcx) = (&mut this.inner, &this.fcx);
        fcx.poll_unless_cancelled(cx, |env| inner.poll_shutdown(env))
            .map_err(std::io::Error::from)
    }
}
