//! A form or JSON document received in bounded pieces.

use alloc::vec::Vec;
use fictionet_interface_http::{Bytes, Reply};

/// A private upload, discarded if the request stops before the site commits it.
#[derive(Clone, Debug)]
pub struct FormBody {
    bytes: Vec<u8>,
    limit: usize,
}

impl FormBody {
    /// Start a form without allocating for a length supplied by the sender.
    ///
    /// # Errors
    /// Returns 413 when the declared length exceeds the limit in octets.
    pub fn new(length: Option<u64>, limit: usize) -> Result<Self, Reply<Bytes>> {
        if length.is_some_and(|n| n > limit as u64) {
            return Err(Reply::empty(413));
        }
        Ok(Self {
            bytes: Vec::new(),
            limit,
        })
    }

    /// Append the next part in its entirety.
    ///
    /// # Errors
    /// Returns 413 when the form would exceed its limit, or 503 on allocation
    /// failure. Neither changes the bytes already received.
    pub fn receive(&mut self, bytes: &[u8]) -> Result<usize, Reply<Bytes>> {
        let room = self.limit - self.bytes.len();
        if bytes.len() > room {
            return Err(Reply::empty(413));
        }
        if self.bytes.capacity() - self.bytes.len() < bytes.len() {
            let extra = self.bytes.len().max(bytes.len()).min(room);
            self.bytes
                .try_reserve_exact(extra)
                .map_err(|_| Reply::empty(503))?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }
}

impl AsRef<[u8]> for FormBody {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}
