//! The IPv4 options of a datagram that this host sends (RFC 791 3.1, RFC 1122 3.2.1.8).
//!
//! They are the first octets of the unit that IP takes (`Leading`), so they lie where the header
//! needs them. Hardly any datagram has some: all of this stands beside the path of the others.

use fictionet_codec::emit::Emit;
use fictionet_codec::parse::Span;
use fictionet_interface_datagrams::{Leading, Options4};
use fictionet_proto_ip::ip::{
    Direction, Ipv4, PutIpv4, check_v4_option_contents, check_v4_options,
};
use fictionet_proto_ip::ipv4::HEADER_MAX;

use crate::v4::HEADER;

/// The type of the Internet Timestamp option (RFC 791 3.1).
const TIMESTAMP: u8 = 68;

/// IPv4 options that a datagram of this host may carry, padded with zeros to a 32-bit boundary
/// (RFC 791 section 3.1). There are none that it may not: [`new`](Self::new) refuses those.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SendOptions {
    options: Options4,
    count: Leading,
}

/// Why no datagram may carry some IPv4 options.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionsError {
    /// They are longer than 40 bytes, the most that a header holds.
    TooLong,
    /// One of them is not whole, breaks a rule of its kind, or may stand there only once and
    /// stands there twice, or something other than zeros stands behind the End of Option List.
    Invalid,
    /// A Timestamp option has no room for the time that this host records, nor can it count one
    /// more host that found no room.
    NoRoomForTime,
}

impl SendOptions {
    /// No options.
    pub const NONE: Self = Self {
        options: Options4::NONE,
        count: Leading::NONE,
    };

    /// The options `octets`, as they are to stand in the header.
    ///
    /// # Errors
    ///
    /// Why no datagram may carry them.
    pub fn new(octets: &[u8]) -> Result<Self, OptionsError> {
        let Some((options, count)) = Options4::padded(octets) else {
            return Err(OptionsError::TooLong);
        };
        match header_of(options.bytes(), [0; 4], 0) {
            Ok(_) => Ok(Self { options, count }),
            Err(why) => Err(why),
        }
    }

    /// The options, with their padding.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        self.options.bytes()
    }

    /// How many bytes of the header they take.
    #[must_use]
    pub const fn count(&self) -> Leading {
        self.count
    }
}

/// Takes the first `options` octets behind the IPv4 header that `out` begins with into it.
/// Options that no datagram may carry become zeros, the End of Option List, so the header is
/// whole and the datagram goes without them. Nothing changes when `out` ends before they do.
#[cold]
#[inline(never)]
pub fn take_in(out: &mut [u8], options: usize, now: u64) {
    let length = HEADER + options;
    if (out.len() < length) || (out[0] != 0x45) {
        return;
    }
    let source = [out[12], out[13], out[14], out[15]];
    let held = match header_of(&out[HEADER..length], source, now) {
        Ok(held) => held,
        Err(_) => [0; HEADER_MAX],
    };
    let header = Ipv4 {
        traffic_class: out[1],
        payload_length: (out.len() - length) as u16,
        identification: u16::from_be_bytes([out[4], out[5]]),
        dont_fragment: out[6] & 0x40 != 0,
        more_fragments: false,
        fragment_offset: 0,
        ttl: out[8],
        protocol: out[9],
        source,
        destination: [out[16], out[17], out[18], out[19]],
        options: Span {
            start: HEADER,
            end: length,
        },
    };
    if let Ok(mut put) = PutIpv4::new(header, &held) {
        let _ = put.emit(out);
    }
}

/// `options`, on a 32-bit boundary, where they stand in a header, its other
/// octets zero, as the host at `source` sends them at `now`.
fn header_of(options: &[u8], source: [u8; 4], now: u64) -> Result<[u8; HEADER_MAX], OptionsError> {
    let mut header = [0; HEADER_MAX];
    let length = HEADER + options.len();
    let Some(area) = header.get_mut(HEADER..length) else {
        return Err(OptionsError::TooLong);
    };
    area.copy_from_slice(options);
    let Ok(()) = check_v4_options(options) else {
        return Err(OptionsError::Invalid);
    };
    let Ok(()) = check_v4_option_contents(&header, length, Direction::Send) else {
        return Err(OptionsError::Invalid);
    };
    let mut at = HEADER;
    while at < length && header[at] != 0 {
        if header[at] == 1 {
            at += 1;
        } else if header[at] == TIMESTAMP && header[at + 2] == 5 {
            return if stamp(&mut header, at, source, now) {
                Ok(header)
            } else {
                Err(OptionsError::NoRoomForTime)
            };
        } else {
            at += header[at + 1] as usize;
        }
    }
    Ok(header)
}

/// Records the time in the Timestamp option at `at`, in which nothing is recorded yet: "The
/// originating host MUST record a timestamp in a Timestamp option whose Internet address
/// fields are not pre-specified or whose first pre-specified address is the host's interface
/// address" (RFC 1122 3.2.1.8 (e)). Without room the overflow count grows (RFC 791 3.1). Answers
/// false when the option has room for neither.
fn stamp(header: &mut [u8; HEADER_MAX], at: usize, me: [u8; 4], now: u64) -> bool {
    let size = header[at + 1];
    let flags = header[at + 3];
    let kind = flags & 15;
    if size == 4 {
        if flags >> 4 == 15 {
            return false;
        }
        header[at + 3] = flags + 16;
        return true;
    }
    // "any time may be inserted as a timestamp provided the high order bit of the timestamp
    // field is set to one to indicate the use of a non-standard value" (RFC 791 3.1).
    let time = (now as u32 | 0x8000_0000).to_be_bytes();
    if kind == 0 {
        if size < 8 {
            return false;
        }
        header[at + 4..at + 8].copy_from_slice(&time);
        header[at + 2] = 9;
        return true;
    }
    if size < 12 {
        return false;
    }
    if kind == 1 {
        header[at + 4..at + 8].copy_from_slice(&me);
    } else {
        let first = [
            header[at + 4],
            header[at + 5],
            header[at + 6],
            header[at + 7],
        ];
        if u32::from_be_bytes(first) != u32::from_be_bytes(me) {
            return true;
        }
    }
    header[at + 8..at + 12].copy_from_slice(&time);
    header[at + 2] = 13;
    true
}
