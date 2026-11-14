//! MDP 3.0 packets and message framing, written by hand around the
//! generated messages of the parent module.

use super::{Error, Message};

/// Bytes in the binary packet header: `MsgSeqNum` and `SendingTime`.
pub const PACKET_HEADER: usize = 12;
/// Bytes in the `MsgSize` field before each message.
pub const MESSAGE_SIZE: usize = 2;
/// Largest packet: the largest UDP payload over IPv4.
pub const MAX_PACKET: usize = 65_507;
/// Most messages in one packet. A message takes at least ten bytes, its
/// size field and the eight-byte SBE message header.
pub const MAX_PACKET_MESSAGES: usize = (MAX_PACKET - PACKET_HEADER) / 10;

// Packets and messages share the generated `Error`. A packet or message
// past a limit is `Error::Limit`, input that ends within a packet header,
// a size field, or a message is `Error::Truncated`, and a `MsgSize` below
// two, which cannot hold the field itself, is `Error::Layout`. The stream
// decoder [`Messages`] yields a refused message as an `Error` item and
// goes on; only a size below two ends it, as [`FrameError::Size`].

/// Why [`Messages`] stopped: the fault that leaves no next message to read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// A `MsgSize` below two, which cannot hold the field itself.
    Size,
}
impl std::fmt::Display for FrameError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Size => f.write_str("MsgSize below two"),
        }
    }
}
impl std::error::Error for FrameError {}

/// The binary packet header that starts every MDP 3.0 UDP packet.
/// Both fields are little-endian.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PacketHeader {
    /// `MsgSeqNum`: the packet's sequence number on its channel and feed.
    pub sequence: u32,
    /// `SendingTime`: nanoseconds since the Unix epoch when the packet was sent.
    pub sending_time: u64,
}

/// One MDP 3.0 UDP packet: the binary packet header, then messages, each
/// after a little-endian `MsgSize` that counts the size field itself.
#[derive(Clone, Debug, PartialEq)]
pub struct Packet {
    /// Sequence number and sending time.
    pub header: PacketHeader,
    /// Messages in packet order. At most [`MAX_PACKET_MESSAGES`].
    pub messages: Vec<Message>,
}

impl fictionet::stdlib::codec::Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one whole datagram. Refuses packets over [`MAX_PACKET`], a
    /// truncated header or message, sizes below two, and every message the
    /// generated [`Message`] refuses.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        use fictionet::stdlib::codec::{Decode, Step};
        if bytes.len() > MAX_PACKET {
            return Err(Error::Limit);
        }
        let header = bytes.get(..PACKET_HEADER).ok_or(Error::Truncated)?;
        let (sequence, sending_time) = header.split_at(4);
        let header = PacketHeader {
            sequence: u32::from_le_bytes(sequence.try_into().map_err(|_| Error::Truncated)?),
            sending_time: u64::from_le_bytes(
                sending_time.try_into().map_err(|_| Error::Truncated)?,
            ),
        };
        let mut rest = bytes.get(PACKET_HEADER..).unwrap_or_default();
        let mut messages = Vec::new();
        while !rest.is_empty() {
            if messages.len() >= MAX_PACKET_MESSAGES {
                return Err(Error::Limit);
            }
            let step = Messages
                .decode(rest, true)
                .map_err(|FrameError::Size| Error::Layout)?;
            let Step::Item(message, used) = step else {
                return Err(Error::Truncated);
            };
            messages.push(message?);
            rest = rest.get(used..).ok_or(Error::Truncated)?;
        }
        Ok(Self { header, messages })
    }

    /// Appends the packet. Refuses more than [`MAX_PACKET_MESSAGES`]
    /// messages, packets over [`MAX_PACKET`], and every message the
    /// generated [`Message`] refuses. Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.messages.len() > MAX_PACKET_MESSAGES {
            return Err(Error::Limit);
        }
        let mut packet = Vec::new();
        packet.extend_from_slice(&self.header.sequence.to_le_bytes());
        packet.extend_from_slice(&self.header.sending_time.to_le_bytes());
        for message in &self.messages {
            Messages::write(message, &mut packet)?;
            if packet.len() > MAX_PACKET {
                return Err(Error::Limit);
            }
        }
        out.try_reserve(packet.len()).map_err(|_| Error::Limit)?;
        out.extend_from_slice(&packet);
        Ok(())
    }
}

/// Size-prefixed messages, the layout of a packet after its header.
/// Each `MsgSize` counts its own two bytes.
#[derive(Clone, Copy, Debug, Default)]
pub struct Messages;
impl Messages {
    /// Appends a size and a message. Refuses messages that do not fit a
    /// two-byte size and every message [`Message`] refuses. Errors leave
    /// `out` unchanged.
    pub fn write(message: &Message, out: &mut Vec<u8>) -> Result<(), Error> {
        use fictionet::stdlib::codec::Wire;
        let body = message.to_bytes()?;
        let size = body
            .len()
            .checked_add(MESSAGE_SIZE)
            .and_then(|n| u16::try_from(n).ok())
            .ok_or(Error::Limit)?;
        out.try_reserve(usize::from(size))
            .map_err(|_| Error::Limit)?;
        out.extend_from_slice(&size.to_le_bytes());
        out.extend_from_slice(&body);
        Ok(())
    }
}
impl fictionet::stdlib::codec::Decode for Messages {
    type Item = Result<Message, Error>;
    type Error = FrameError;
    const NAME: &'static str = "CME MDP 3.0";

    fn capacity(&self) -> usize {
        usize::from(u16::MAX)
    }

    /// Reads one message. A message the generated [`Message`] refuses is
    /// an `Err` item, and reading goes on after it, since `MsgSize` frames
    /// the next one. Only a size below two ends the stream. Partial
    /// messages return `Need`, including at EOF. Holds no input.
    fn decode(
        &mut self,
        input: &[u8],
        _eof: bool,
    ) -> Result<fictionet::stdlib::codec::Step<Self::Item>, FrameError> {
        use fictionet::stdlib::codec::{Step, Wire};
        let Some(&[low, high]) = input.get(..MESSAGE_SIZE) else {
            return Ok(Step::Need);
        };
        let size = usize::from(u16::from_le_bytes([low, high]));
        if size < MESSAGE_SIZE {
            return Err(FrameError::Size);
        }
        let Some(body) = input.get(MESSAGE_SIZE..size) else {
            return Ok(Step::Need);
        };
        Ok(Step::Item(Message::parse(body), size))
    }
}

