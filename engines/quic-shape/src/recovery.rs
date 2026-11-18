//! Delivery of authenticated packet verdicts to stream ownership.

use crate::stream::send::SendBuffer;
use crate::{
    Aead, Connection, PacketSpace, RECOVERY_GROUP, ReceiveError, Received, SENT_SLOTS, STREAMS,
    SendRefusal, SentStream, Streams, Time,
};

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

/// Progress when a lost STREAM frame is repaired in a new packet.
pub struct RepairSent {
    /// Number of datagram bytes produced, including packet protection.
    pub packet_bytes: usize,
    /// Resume the same loss at this byte offset if more data remains.
    pub next_offset_bytes: u64,
}

enum RepairEnd {
    Data,
    FinalOffset,
}

struct RepairWindow {
    row: usize,
    cursor_bytes: u64,
    end_bytes: u64,
    terminal: RepairEnd,
}

struct RepairFrame<'a> {
    stream: SentStream,
    data: &'a [u8],
}

impl Streams {
    fn repair_window(&self, loss: &StreamRecovery, cursor_bytes: u64) -> Option<RepairWindow> {
        if let StreamVerdict::Acknowledged = loss.verdict {
            return None;
        }
        let row = loss.stream_row;
        let end_bytes = loss.offset_bytes.saturating_add(loss.length_bytes);
        let high = self.send_high[row];
        if (cursor_bytes < loss.offset_bytes) | (cursor_bytes > end_bytes) | (end_bytes > high) {
            return None;
        }
        let terminal = if loss.fin & self.send_fin_pending[row] & (end_bytes == high) {
            RepairEnd::FinalOffset
        } else {
            RepairEnd::Data
        };
        Some(RepairWindow {
            row,
            cursor_bytes,
            end_bytes,
            terminal,
        })
    }
}

impl RepairWindow {
    fn frame<'a, B: AsRef<[u8]>>(
        &self,
        owners: &'a SendBuffer<B>,
        budget_bytes: usize,
    ) -> Option<RepairFrame<'a>> {
        match owners.repair_next(self.cursor_bytes, self.end_bytes, budget_bytes) {
            Some((offset, data)) => {
                let length_bytes = data.len() as u64;
                let fin = match self.terminal {
                    RepairEnd::Data => false,
                    RepairEnd::FinalOffset => offset + length_bytes == self.end_bytes,
                };
                Some(RepairFrame {
                    stream: SentStream {
                        row: self.row as u64,
                        offset,
                        length_bytes,
                        fin,
                    },
                    data,
                })
            }
            None => match self.terminal {
                RepairEnd::Data => None,
                RepairEnd::FinalOffset => Some(RepairFrame {
                    stream: SentStream {
                        row: self.row as u64,
                        offset: self.end_bytes,
                        length_bytes: 0,
                        fin: true,
                    },
                    data: &[],
                }),
            },
        }
    }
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

    fn same_status(&self, space: &PacketSpace, row: usize) -> bool {
        (self.acknowledged[row] == space.sent_acknowledged[row])
            & (self.outstanding[row] == space.sent_outstanding[row])
    }

    /// Compare adjacent status bytes before decoding individual verdicts.
    /// The scalar path handles changes and the end of each ring span.
    fn unchanged_group(&self, space: &PacketSpace, position: usize) -> bool {
        if self.len - position < RECOVERY_GROUP {
            return false;
        }
        let row = (self.head + position) % SENT_SLOTS;
        if row > SENT_SLOTS - RECOVERY_GROUP {
            return false;
        }
        self.same_status(space, row)
            & self.same_status(space, row + 1)
            & self.same_status(space, row + 2)
            & self.same_status(space, row + 3)
            & self.same_status(space, row + 4)
            & self.same_status(space, row + 5)
            & self.same_status(space, row + 6)
            & self.same_status(space, row + 7)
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
            if self.unchanged_group(space, position) {
                position += RECOVERY_GROUP;
                continue;
            }
            match self.event(space, position) {
                Some(event) => sink.stream_recovery(event),
                None => {}
            }
            position += 1;
        }
    }
}

impl<A: Aead> Connection<A> {
    /// Sends the next eligible part of an authenticated loss verdict in a
    /// new 1-RTT packet. Supply the send buffer for the same stream slot and
    /// apply acknowledgement verdicts to it before selecting a repair.
    /// Start at the loss offset and resume from the returned offset.
    pub fn send_stream_repair<B: AsRef<[u8]>>(
        &mut self,
        packet: &mut [u8],
        owners: &SendBuffer<B>,
        loss: &StreamRecovery,
        cursor_bytes: u64,
        now: Time,
    ) -> Result<RepairSent, SendRefusal> {
        let layout = match self.short_packet(loss.stream_row, packet.len()) {
            Ok(layout) => layout,
            Err(reason) => return Err(reason),
        };
        let window = match self.streams.repair_window(loss, cursor_bytes) {
            Some(window) => window,
            None => return Err(SendRefusal::Blocked),
        };
        let frame = match window.frame(owners, layout.stream_budget_bytes) {
            Some(frame) => frame,
            None => return Err(SendRefusal::Blocked),
        };
        match self.transmit_stream(packet, &layout, &frame.stream, frame.data, now) {
            Ok(packet_bytes) => Ok(RepairSent {
                packet_bytes,
                next_offset_bytes: frame.stream.offset + frame.stream.length_bytes,
            }),
            Err(reason) => Err(reason),
        }
    }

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
