//! Delivery of authenticated packet verdicts to stream ownership.

use crate::{Aead, Connection, PacketSpace, ReceiveError, Received, SENT_SLOTS, STREAMS, Time};

/// The final verdict observed for a sent packet during one receive call.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StreamVerdict {
    /// The peer acknowledged this packet for the first time.
    Acknowledged,
    /// Recovery declared this outstanding packet lost.
    Lost,
}

/// One sent STREAM frame affected by packet recovery.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StreamRecovery {
    /// Application packet number carrying the frame.
    pub packet_number: u64,
    /// Stable stream slot used by the packet sender.
    pub stream_row: usize,
    /// Start of the sent range relative to the beginning of the stream.
    pub offset_bytes: u64,
    /// Number of STREAM data bytes, excluding all packet overhead.
    pub length_bytes: u64,
    /// Whether the frame carried the stream's final offset.
    pub fin: bool,
    /// The packet's new disposition.
    pub verdict: StreamVerdict,
}

/// The owner of the stream stores to which packet verdicts are delivered.
pub trait StreamRecoverySink {
    /// Apply one verdict to the indicated stream slot.
    fn stream_recovery(&mut self, event: StreamRecovery);
}

struct SentStatuses {
    base: u64,
    head: usize,
    len: usize,
    outstanding: [bool; SENT_SLOTS],
    acknowledged: [bool; SENT_SLOTS],
}

impl SentStatuses {
    fn snapshot(space: &PacketSpace) -> Self {
        Self {
            base: space.base,
            head: space.head,
            len: space.len,
            outstanding: space.sent_outstanding,
            acknowledged: space.sent_acknowledged,
        }
    }

    fn change(&self, space: &PacketSpace, row: usize) -> Option<StreamVerdict> {
        if space.sent_acknowledged[row] {
            if self.acknowledged[row] {
                return None;
            }
            return Some(StreamVerdict::Acknowledged);
        }
        if self.outstanding[row] {
            if !space.sent_outstanding[row] {
                return Some(StreamVerdict::Lost);
            }
        }
        None
    }

    fn event(&self, space: &PacketSpace, position: usize) -> Option<StreamRecovery> {
        let row = (self.head + position) % SENT_SLOTS;
        let verdict = match self.change(space, row) {
            Some(verdict) => verdict,
            None => return None,
        };
        let stream = space.sent_stream[row];
        if stream >= STREAMS as u64 {
            return None;
        }
        Some(StreamRecovery {
            packet_number: self.base + position as u64,
            stream_row: stream as usize,
            offset_bytes: space.sent_offset[row],
            length_bytes: space.sent_stream_bytes[row],
            fin: space.sent_fin[row],
            verdict,
        })
    }

    fn deliver<R: StreamRecoverySink>(&self, space: &PacketSpace, sink: &mut R) {
        let mut position = 0;
        while position < self.len {
            match self.event(space, position) {
                Some(event) => sink.stream_recovery(event),
                None => {}
            }
            position += 1;
        }
    }
}

impl<A: Aead> Connection<A> {
    /// Receives one protected 1-RTT packet and delivers its STREAM verdicts
    /// in sent packet number order. The sink runs after the entire received
    /// frame sequence succeeds. This includes a first late ACK of any lost
    /// record that is still in the sent ring when the call starts.
    pub fn receive_with_recovery<R: StreamRecoverySink>(
        &mut self,
        packet: &mut [u8],
        now: Time,
        sink: &mut R,
    ) -> Result<Received, ReceiveError> {
        let sent = SentStatuses::snapshot(&self.application);
        let received = match self.receive(packet, now) {
            Ok(received) => received,
            Err(error) => return Err(error),
        };
        if received.summary.ranges != 0 {
            // Frame processing may retire rows, but never reuses their
            // storage. Use the entry positions from before frame processing.
            sent.deliver(&self.application, sink);
        }
        Ok(received)
    }
}
