//! Ciphertext delivery for the sandbox TLS client.

use super::ConnectionCommon;
use fictionet::stdlib::network::{ConnError, Connection};
use fictionet::world::Env;
use std::task::Poll;

/// Ciphertext waiting for the connection underneath.
#[derive(Default)]
pub(crate) struct Output {
    /// Encrypted bytes for the connection, not yet taken from `pos` onward.
    pub(crate) bytes: Vec<u8>,
    pos: usize,
}

impl Output {
    /// Moves what rustls wants to send into `bytes`.
    pub(crate) fn take_output<Data: simulated_rustls::SideData>(
        &mut self,
        tls: &mut ConnectionCommon<Data>,
    ) -> Result<(), ConnError> {
        while tls.wants_write() {
            tls.write_tls(&mut self.bytes)
                .map_err(|_| ConnError::Broken)?;
        }
        Ok(())
    }

    /// Hands all queued ciphertext to the connection underneath, and
    /// flushes it.
    #[must_use = "transport failures and backpressure must be handled"]
    pub(crate) fn poll_flush<S, P, C: Connection<S, P>>(
        &mut self,
        conn: &mut C,
        env: &mut Env<'_, S, P>,
    ) -> Poll<Result<(), ConnError>> {
        while self.pos < self.bytes.len() {
            match conn.poll_write(env, &self.bytes[self.pos..]) {
                Poll::Ready(Ok(0)) => return Poll::Ready(Err(ConnError::Closed)),
                Poll::Ready(Ok(n)) => self.pos += n,
                Poll::Ready(Err(e)) => return Poll::Ready(Err(e)),
                Poll::Pending => return Poll::Pending,
            }
        }
        self.bytes.clear();
        self.pos = 0;
        conn.poll_flush(env)
    }

    /// A read can defer output when there is no room, but must report failure.
    #[must_use = "a read must report transport output failures"]
    pub(crate) fn flush_for_read<S, P, C: Connection<S, P>>(
        &mut self,
        conn: &mut C,
        env: &mut Env<'_, S, P>,
    ) -> Result<(), ConnError> {
        match self.poll_flush(conn, env) {
            Poll::Ready(Err(e)) => Err(e),
            Poll::Ready(Ok(())) | Poll::Pending => Ok(()),
        }
    }
}
