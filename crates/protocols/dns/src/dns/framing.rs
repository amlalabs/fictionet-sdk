//! DNS stream lengths, under RFC 1035 section 4.2.2 and RFC 7766 section 8.
//!
//! A message on a stream follows a two-octet length that excludes itself. A
//! datagram needs no framing: the transport ends it, so the whole UDP payload
//! is the message.

use fictionet_codec::error::Flaw;
use fictionet_pz::byteorder::U16;
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned, take};

/// The two-octet length before each message on a stream, in network order.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct StreamLength {
    /// Octets of the message after the length.
    pub length: U16,
}

/// A DNS stream message: its octets after the two-octet length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamMessage<'a> {
    /// The message after the length.
    pub message: &'a [u8],
}

impl<'a> StreamMessage<'a> {
    /// The first whole frame of `source`, and the rest, which holds every
    /// following frame. `None` while the length or the message is not all
    /// in.
    #[inline]
    #[must_use]
    pub fn parse(source: &'a [u8]) -> Option<(Self, &'a [u8])> {
        let Ok((head, rest)) = StreamLength::read_from_prefix(source) else {
            return None;
        };
        let Some((message, rest)) = take(rest, usize::from(head.length.get())) else {
            return None;
        };
        Some((Self { message }, rest))
    }

    /// The length that goes before the message.
    ///
    /// # Errors
    ///
    /// [`Flaw::Size`] when the message is longer than 65535 octets.
    #[inline]
    pub fn length(&self) -> Result<StreamLength, Flaw> {
        if self.message.len() > usize::from(u16::MAX) {
            return Err(Flaw::Size);
        }
        Ok(StreamLength {
            length: U16::new(self.message.len() as u16),
        })
    }

    /// Writes the length and the message to the front of `out`; returns the
    /// count of octets written. `out` is unchanged on an error.
    ///
    /// # Errors
    ///
    /// [`Flaw::Size`] when the message is longer than 65535 octets, and
    /// [`Flaw::Cut`] when `out` is shorter than the frame.
    #[inline]
    pub fn write_to_prefix(&self, out: &mut [u8]) -> Result<usize, Flaw> {
        let head = self.length()?;
        let size = self.message.len().saturating_add(2);
        if out.len() < size {
            return Err(Flaw::Cut);
        }
        let (frame, _) = out.split_at_mut(size);
        let (length, message) = frame.split_at_mut(2);
        length.copy_from_slice(&head.pz_write());
        message.copy_from_slice(self.message);
        Ok(size)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frame(message: &[u8]) -> Result<std::vec::Vec<u8>, Flaw> {
        let mut out = vec![0; message.len().saturating_add(2)];
        let written = StreamMessage { message }.write_to_prefix(&mut out)?;
        assert_eq!(written, out.len());
        Ok(out)
    }

    #[test]
    fn stream_lengths_roundtrip_and_wait_for_the_whole_frame() -> Result<(), Flaw> {
        for length in [0, 1, 7, 255, 256, 4096, usize::from(u16::MAX)] {
            let backing = vec![13; length];
            let wire = frame(&backing)?;
            assert_eq!(usize::from(u16::from_be_bytes([wire[0], wire[1]])), length);
            assert_eq!(
                StreamMessage::parse(&wire),
                Some((StreamMessage { message: &backing }, &[][..]))
            );
            for cut in [0, 1, 2, wire.len().saturating_sub(1)] {
                if cut < wire.len() {
                    assert_eq!(StreamMessage::parse(&wire[..cut]), None);
                }
            }
            let mut short = vec![0; wire.len().saturating_sub(1)];
            assert_eq!(
                StreamMessage { message: &backing }.write_to_prefix(&mut short),
                Err(Flaw::Cut)
            );
            assert!(short.iter().all(|&b| b == 0));
        }
        Ok(())
    }

    #[test]
    fn a_finished_frame_leaves_the_following_frames_unread() -> Result<(), Flaw> {
        let mut wire = std::vec::Vec::new();
        let messages = [vec![], vec![3; 3], vec![17; 17]];
        for message in &messages {
            wire.extend(frame(message)?);
        }
        let mut rest = wire.as_slice();
        for message in &messages {
            let Some((found, after)) = StreamMessage::parse(rest) else {
                return Err(Flaw::Cut);
            };
            assert_eq!(found.message, message.as_slice());
            rest = after;
        }
        assert_eq!(rest, &[] as &[u8]);
        Ok(())
    }

    #[test]
    fn lengths_must_be_representable() {
        let backing = vec![0; usize::from(u16::MAX).saturating_add(1)];
        let mut out = vec![0; backing.len().saturating_add(2)];
        let message = StreamMessage { message: &backing };
        assert_eq!(message.length(), Err(Flaw::Size));
        assert_eq!(message.write_to_prefix(&mut out), Err(Flaw::Size));
    }
}
