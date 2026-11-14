//! Wake-on-LAN: finding and writing magic packets, with no I/O.
//!
//! `MagicPacket` implements `Wire`, and `MagicPackets` searches a bounded
//! payload ending at EOF. These helpers do not send packets, change host power
//! state, or provide a server layer. World code acts on a match.
//!
//! A machine that is asleep or switched off can keep its network card
//! powered and listening. When the card sees a "magic packet" for its own
//! address, it wakes the machine. The magic packet is a sync stream of six
//! 0xFF bytes followed by the card's 6-byte MAC address repeated sixteen
//! times: 102 bytes in all. The card does not parse any header to find it.
//! It scans the frame, and the sync stream may start anywhere in it. This
//! module follows the AMD Magic Packet Technology white paper.
//!
//! Senders usually put the packet in a UDP datagram sent to a broadcast
//! address. The port is most often 9 ([`PORT`]), sometimes 7
//! ([`ALT_PORT`]) or 0. Some senders put the packet straight in an
//! Ethernet frame with EtherType 0x0842 ([`ETHERTYPE`]). Some cards also
//! take a SecureOn password: 4 or 6 bytes placed right after the sixteenth
//! repeat of the address. A card with a password set wakes only when the
//! bytes there match it.
//!
//! Nothing here reads a socket. A world that plays a sleeping host passes
//! each payload it receives to [`wakes`] with the host's MAC address and
//! password, and wakes the host when that returns true. A world that plays
//! a tool or a router reads exact packets with [`MagicPacket::parse`],
//! searches payloads with [`MagicPacket::find`], or uses
//! [`Stream<MagicPackets>`](fictionet::stdlib::codec::Stream) for a payload ending at EOF,
//! and writes packets with [`MagicPacket::write`].
//!
//! A payload longer than [`MAX_PAYLOAD`] is refused. What the
//! writer produces, the reader reads back the same.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::wake_on_lan::{wakes, MagicPacket, Password, PACKET_LEN, PORT};
//!
//! let mac = [0x00, 0x11, 0x22, 0x33, 0x44, 0x55];
//! let packet = MagicPacket::new(mac);
//! let bytes = packet.to_bytes().unwrap();
//! assert_eq!(bytes.len(), PACKET_LEN);
//! assert_eq!(&bytes[..6], &[0xff; 6]);
//! assert_eq!(&bytes[6..12], &mac);
//! assert_eq!(MagicPacket::parse(&bytes), Ok(packet));
//!
//! // The packet may sit anywhere in a datagram sent to port 9.
//! assert_eq!(PORT, 9);
//! let mut datagram = b"hello".to_vec();
//! datagram.extend_from_slice(&bytes);
//! datagram.extend_from_slice(b"bye");
//! assert_eq!(MagicPacket::find(&datagram), Ok((5, packet)));
//!
//! // A host with a SecureOn password wakes only when the password follows.
//! let password = Password::Four([1, 2, 3, 4]);
//! assert!(!wakes(&bytes, mac, Some(&password)));
//! let locked = MagicPacket::with_password(mac, password).to_bytes().unwrap();
//! assert!(wakes(&locked, mac, Some(&password)));
//! // A host with no password ignores the bytes that follow.
//! assert!(wakes(&locked, mac, None));
//! assert!(!wakes(&locked, [0x00, 0x11, 0x22, 0x33, 0x44, 0x56], None));
//! ```

extern crate alloc;

use alloc::vec::Vec;
use fictionet::stdlib::codec::{self, Decode, Wire};

/// The UDP port senders use most often, the discard port.
pub const PORT: u16 = 9;
/// The other UDP port senders use, the echo port.
pub const ALT_PORT: u16 = 7;
/// The EtherType of a magic packet sent straight in an Ethernet frame.
pub const ETHERTYPE: u16 = 0x0842;
/// The length of a MAC address.
pub const MAC_LEN: usize = 6;
/// The length of the sync stream of 0xFF bytes that starts a packet.
pub const SYNC_LEN: usize = 6;
/// How many times the MAC address follows the sync stream.
pub const REPEATS: usize = 16;
/// The length of a magic packet without a password: 102 bytes.
pub const PACKET_LEN: usize = SYNC_LEN + REPEATS * MAC_LEN;
/// The longest SecureOn password.
pub const MAX_PASSWORD: usize = 6;
/// The length of the longest magic packet, with a 6-byte password.
pub const MAX_PACKET_LEN: usize = PACKET_LEN + MAX_PASSWORD;
/// The longest payload the readers take: the largest value of the 16-bit
/// length fields in IP and UDP headers. No UDP datagram or Ethernet frame
/// carries more. Longer payloads are refused.
pub const MAX_PAYLOAD: usize = 65_535;

/// The byte the sync stream is made of.
const SYNC: u8 = 0xff;

/// A 6-byte MAC address, in the order it goes on the wire.
pub type Mac = [u8; MAC_LEN];

/// A SecureOn password: the 4 or 6 bytes that follow the sixteenth repeat
/// of the MAC address.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Password {
    /// A 4-byte password, often written like an IPv4 address.
    Four([u8; 4]),
    /// A 6-byte password, often written like a MAC address.
    Six([u8; 6]),
}

impl Password {
    /// The password made of `bytes`, if there are 4 or 6 of them.
    pub fn from_bytes(bytes: &[u8]) -> Option<Password> {
        match bytes.len() {
            4 => Some(Password::Four(bytes.try_into().ok()?)),
            6 => Some(Password::Six(bytes.try_into().ok()?)),
            _ => None,
        }
    }

    /// The password's bytes, as they go on the wire.
    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Password::Four(b) => b,
            Password::Six(b) => b,
        }
    }
}

/// One magic packet: the MAC address of the card it wakes, and the
/// SecureOn password that follows it, if there is one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MagicPacket {
    /// The MAC address repeated sixteen times.
    pub mac: Mac,
    /// The password after the last repeat, if any.
    pub password: Option<Password>,
}

/// Why a payload holds no magic packet a reader could take, or why bytes
/// are not exactly one magic packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The payload is longer than [`MAX_PAYLOAD`].
    TooLong,
    /// No sync stream followed by sixteen repeats of one address appears
    /// anywhere in the payload.
    NotFound,
    /// The length of an exact packet is not 102, 106, or 108 bytes.
    Length,
    /// The sync bytes or repeated addresses of an exact packet do not match.
    SyncOrAddress,
}

fictionet::error_display!(Error, f, {
    Error::TooLong => write!(f, "payload longer than {MAX_PAYLOAD} bytes"),
    Error::NotFound => write!(f, "no magic packet in the payload"),
    Error::Length => f.write_str("magic packet length must be 102, 106, or 108 bytes"),
    Error::SyncOrAddress => f.write_str("invalid magic packet sync or address repeats"),
});

/// The address of the magic packet that starts at `bytes[0]`, if one does.
/// The packet must be whole: `bytes` holds at least [`PACKET_LEN`] bytes.
fn packet_at(bytes: &[u8]) -> Option<Mac> {
    let packet = bytes.get(..PACKET_LEN)?;
    let (sync, repeats) = packet.split_at(SYNC_LEN);
    if sync.iter().any(|&b| b != SYNC) {
        return None;
    }
    let mac: Mac = repeats.get(..MAC_LEN)?.try_into().ok()?;
    if repeats.as_chunks::<MAC_LEN>().0.iter().all(|c| *c == mac) {
        Some(mac)
    } else {
        None
    }
}

/// The offset and address of each magic packet in `payload`, first to
/// last. MagicPackets may overlap, as in a run of 0xFF bytes.
fn packets(payload: &[u8]) -> impl Iterator<Item = (usize, Mac)> + '_ {
    let last = payload.len().checked_sub(PACKET_LEN);
    (0..last.map_or(0, |l| l.saturating_add(1)))
        .filter_map(move |i| payload.get(i..).and_then(packet_at).map(|mac| (i, mac)))
}

impl MagicPacket {
    /// A packet for `mac` with no password.
    pub fn new(mac: Mac) -> MagicPacket {
        MagicPacket {
            mac,
            password: None,
        }
    }

    /// A packet for `mac` followed by `password`.
    pub fn with_password(mac: Mac, password: Password) -> MagicPacket {
        MagicPacket {
            mac,
            password: Some(password),
        }
    }

    /// The length of the packet's bytes: 102, 106 or 108.
    pub fn len(&self) -> usize {
        PACKET_LEN + self.password.map_or(0, |p| p.as_bytes().len())
    }

    /// Always false: a packet is never empty. Here because `len` is.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// The first magic packet in `payload`, and the offset its sync stream
    /// starts at.
    ///
    /// The packet may start anywhere. The bytes after its last repeat are
    /// read as a password only when exactly 4 or 6 of them end the payload.
    /// Otherwise the packet has no password, since a reader cannot tell a
    /// password from other data. So pass the payload alone: the UDP data,
    /// or the Ethernet data without the frame check sequence. A host that
    /// knows its own password should call [`wakes`] instead, which checks
    /// the bytes after the packet whatever follows them.
    pub fn find(payload: &[u8]) -> Result<(usize, MagicPacket), Error> {
        if payload.len() > MAX_PAYLOAD {
            return Err(Error::TooLong);
        }
        let (offset, mac) = packets(payload).next().ok_or(Error::NotFound)?;
        let rest = offset
            .checked_add(PACKET_LEN)
            .and_then(|end| payload.get(end..))
            .unwrap_or(&[]);
        Ok((
            offset,
            MagicPacket {
                mac,
                password: Password::from_bytes(rest),
            },
        ))
    }
}

impl Wire for MagicPacket {
    type ParseError = Error;
    type WriteError = core::convert::Infallible;

    /// Reads one packet at offset zero, with an optional 4 or 6 byte password.
    /// Refuses any other length, invalid sync bytes, or unequal address repeats.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let tail = bytes.get(PACKET_LEN..).ok_or(Error::Length)?;
        let password = if tail.is_empty() {
            None
        } else {
            Some(Password::from_bytes(tail).ok_or(Error::Length)?)
        };
        let mac = packet_at(bytes).ok_or(Error::SyncOrAddress)?;
        Ok(Self { mac, password })
    }

    /// Appends the sync stream, sixteen address repeats, and any password.
    /// Produces at most [`MAX_PACKET_LEN`] bytes. No packet value is refused.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Self::WriteError> {
        out.extend_from_slice(&[SYNC; SYNC_LEN]);
        for _ in 0..REPEATS {
            out.extend_from_slice(&self.mac);
        }
        if let Some(password) = &self.password {
            out.extend_from_slice(password.as_bytes());
        }
        Ok(())
    }
}

/// Finds the first magic packet in one payload ending at EOF.
///
/// Use a fresh [`codec::Stream`] for each datagram. The item contains its
/// offset and packet, as [`MagicPacket::find`] returns them. Passwords are
/// determined at EOF. Missing packets and oversized payloads are terminal
/// [`Error`]s. No input is retained outside the stream's buffer.
/// Capacity is [`MAX_PAYLOAD`] plus one byte to detect an oversized payload.
#[derive(Clone, Copy, Debug, Default)]
pub struct MagicPackets {
    done: bool,
}

impl MagicPackets {
    /// Creates a decoder for one datagram payload.
    pub fn new() -> Self {
        Self::default()
    }
}

impl Decode for MagicPackets {
    type Item = (usize, MagicPacket);
    type Error = Error;
    const NAME: &'static str = "Wake-on-LAN";

    fn capacity(&self) -> usize {
        MAX_PAYLOAD + 1
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<codec::Step<Self::Item>, Error> {
        if self.done {
            return Ok(codec::Step::End);
        }
        if input.len() > MAX_PAYLOAD {
            return Err(Error::TooLong);
        }
        if !eof {
            return Ok(codec::Step::Need);
        }
        let packet = MagicPacket::find(input)?;
        self.done = true;
        Ok(codec::Step::Item(packet, input.len()))
    }
}

/// Whether `payload` wakes a card with address `mac` and, if it has one
/// set, SecureOn `password`, as the card itself decides.
///
/// It does if a magic packet for `mac` appears anywhere in the payload and,
/// when the card has a password, the password's bytes follow that packet
/// directly. Bytes after those do not matter. A payload longer than
/// [`MAX_PAYLOAD`] never wakes a card. A card also checks that the frame
/// is one it would receive: sent to its own address, to a broadcast
/// address or to a multicast address. That check is left to the world,
/// since only the payload is passed here.
pub fn wakes(payload: &[u8], mac: Mac, password: Option<&Password>) -> bool {
    if payload.len() > MAX_PAYLOAD {
        return false;
    }
    packets(payload).any(|(offset, found)| {
        if found != mac {
            return false;
        }
        let Some(p) = password else { return true };
        let pw = p.as_bytes();
        let start = offset.saturating_add(PACKET_LEN);
        start
            .checked_add(pw.len())
            .and_then(|end| payload.get(start..end))
            == Some(pw)
    })
}

