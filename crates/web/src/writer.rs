//! The writer advances the producer only when HTTP has room for the result.
use crate::{Body, Bytes, Error, PIECE, connection::Connection};
use core::num::NonZeroUsize;
use fictionet_core::Time;
use fictionet_engine_http1::Command;
use fictionet_proto_http1::http1::BodyKind;

#[derive(Clone)]
pub struct Writer<B> {
    body: B,
    left: Option<u64>,
    sent: u64,
}
impl<B: Body> Writer<B> {
    pub const fn new(body: B, kind: BodyKind) -> Self {
        let left = match kind {
            BodyKind::Length(n) => Some(n),
            BodyKind::Chunked => None,
            _ => Some(0),
        };
        Self {
            body,
            left,
            sent: 0,
        }
    }
    pub const fn done(&self) -> bool {
        matches!(self.left, Some(0))
    }
    pub fn drive(&mut self, now: Time, c: &mut Connection) -> Result<bool, Error> {
        if self.done() || !c.engine.room_above() {
            return Ok(false);
        }
        if !c.engine.live() {
            return Err(Error::Closed);
        }
        let limit = NonZeroUsize::new(self.left.unwrap_or(u64::MAX).min(PIECE as u64) as usize)
            .ok_or(Error::Body)?;
        if let Some(mut piece) = self.body.next(limit) {
            if piece.is_empty() || piece.len() > limit.get() {
                return Err(Error::Body);
            }
            let n = piece.len() as u64;
            self.sent = self.sent.checked_add(n).ok_or(Error::Limit)?;
            if self.sent > c.limits.max_body {
                return Err(Error::Limit);
            }
            if piece.backing_len() > PIECE {
                piece = Bytes::new(piece.bytes().to_vec().into());
            }
            c.send(now, Command::Content(piece))?;
            if let Some(left) = &mut self.left {
                *left -= n;
            }
        } else {
            if self.left.is_some() {
                return Err(Error::Body);
            }
            c.send(now, Command::Finish)?;
            self.left = Some(0);
        }
        Ok(true)
    }
}
