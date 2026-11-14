//! A byte stream carrying whole packets with a four-byte big-endian length.

use core::convert::Infallible;
use fictionet::Packet;
use fictionet::stdlib::layer::{
    Admit, ByteStream, ChargedBytes, Chunk, Env, Layer, PacketCommand, PacketEvent, Packets,
    StreamCommand, StreamEvent,
};
use fictionet_buf::Audit;

/// A stream tunnel's packet boundaries. It hands up raw packets for the
/// tunnel's own endpoint, so the tunnel's network gets an IP layer of its
/// own; nothing about where a packet came from is read from the peer's
/// bytes. The payload kind is raw IP, without a link header; the inner
/// [`super::IpLayer`] validates the packet. This format does not imply
/// another tunnel protocol.
///
/// Holds at most one packet in each direction, plus a partial length prefix.
/// Packets may be empty. Lengths above 65,575 bytes (a full IPv6 packet)
/// and truncated frames fail the tunnel. Buffered bytes are budgeted before
/// allocation. A refused reservation returns the offered input or output
/// unchanged as [`Admit::Blocked`]. Backpressure retains input ownership,
/// including when a read contains several frames.
#[derive(Audit, Default)]
pub struct Framed {
    prefix: [u8; 4],
    prefix_len: usize,
    /// The packet being read, in room for exactly the length its prefix
    /// gave, paid for before it was allocated.
    body: Option<ChargedBytes>,
    packet: Option<PacketEvent<Packet>>,
    output: Option<StreamCommand>,
    ended: bool,
    output_end: bool,
}

/// Why a packet stream could not continue.
#[derive(Debug, PartialEq, Eq)]
pub enum FrameError {
    /// The length exceeds the largest supported IP packet.
    TooLong,
    /// Input ended inside a length prefix or packet.
    Truncated,
}

impl core::fmt::Display for FrameError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::TooLong => "packet frame is too long",
            Self::Truncated => "packet frame is truncated",
        })
    }
}
impl core::error::Error for FrameError {}

impl Framed {
    /// Frames raw IP packets for the tunnel owner's input path.
    pub fn new() -> Self {
        Self::default()
    }
}

impl Layer for Framed {
    type Lower = ByteStream;
    type Upper = Packets<Packet, Packet>;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = FrameError;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, FrameError> {
        if matches!(event, StreamEvent::Written(_)) {
            return Ok(Admit::Taken);
        }
        if matches!(event, StreamEvent::Reset) {
            self.body = None;
            self.prefix_len = 0;
            // The packets above end once: a reset after the stream's end,
            // which a peer may send, ends nothing more.
            if !self.ended {
                self.packet = Some(PacketEvent::Ended);
            }
            self.output = None;
            self.ended = true;
            self.output_end = true;
            return Ok(Admit::Taken);
        }
        if self.ended {
            return Ok(Admit::Closed(event));
        }
        if self.packet.is_some() {
            return Ok(Admit::Blocked(event));
        }
        let StreamEvent::Data(mut bytes) = event else {
            if self.prefix_len > 0 || self.body.is_some() {
                return Err(FrameError::Truncated);
            }
            self.ended = true;
            self.packet = Some(PacketEvent::Ended);
            return Ok(Admit::Taken);
        };
        let count = (4 - self.prefix_len).min(bytes.len());
        let mut prefix = self.prefix;
        prefix[self.prefix_len..self.prefix_len + count].copy_from_slice(&bytes[..count]);
        if self.prefix_len + count < 4 {
            self.prefix = prefix;
            self.prefix_len += count;
            return Ok(Admit::Taken);
        }
        let size = u32::from_be_bytes(prefix) as usize;
        if size > 65_575 {
            return Err(FrameError::TooLong);
        }
        let body = match &mut self.body {
            Some(body) => body,
            None => {
                let Some(body) = ChargedBytes::with_capacity(env.budget(), size) else {
                    return Ok(Admit::Blocked(StreamEvent::Data(bytes)));
                };
                self.body.insert(body)
            }
        };
        self.prefix = prefix;
        self.prefix_len = 4;
        bytes.advance(count);
        let count = body.room().min(bytes.len());
        body.extend_within(&bytes[..count])
            .expect("the input fits in the reserved body");
        bytes.advance(count);
        if body.room() == 0
            && let Some(body) = self.body.take()
        {
            self.packet = Some(PacketEvent::Packet(Packet::from_chunk(Chunk::from(body))));
            self.prefix_len = 0;
        }
        Ok(if bytes.is_empty() {
            Admit::Taken
        } else {
            Admit::Partial(StreamEvent::Data(bytes))
        })
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Infallible>,
        command: PacketCommand<Packet>,
    ) -> Result<Admit<PacketCommand<Packet>>, FrameError> {
        if self.output_end {
            return Ok(Admit::Closed(command));
        }
        if self.output.is_some() {
            return Ok(Admit::Blocked(command));
        }
        self.output = Some(match command {
            PacketCommand::Send(packet) => {
                if packet.len() > 65_575 {
                    return Err(FrameError::TooLong);
                }
                let Some(mut frame) = ChargedBytes::with_capacity(env.budget(), packet.len() + 4)
                else {
                    return Ok(Admit::Blocked(PacketCommand::Send(packet)));
                };
                frame
                    .extend_within(&(packet.len() as u32).to_be_bytes())
                    .and_then(|()| frame.extend_within(&packet))
                    .expect("the prefix and packet fit in the reserved frame");
                StreamCommand::Write(Chunk::from(frame))
            }
            PacketCommand::End => {
                self.output_end = true;
                StreamCommand::End
            }
        });
        Ok(Admit::Taken)
    }
    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        self.output.take()
    }
    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<PacketEvent<Packet>> {
        self.packet.take()
    }
}

