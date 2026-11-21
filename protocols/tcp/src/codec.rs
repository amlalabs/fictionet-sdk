//! The TCP codec as a machine, to stack under a TCP connection.
//!
//! From below it takes what IP hands one connection: a segment's octets
//! with IP's facts about it, or anything else IP says (an ICMP error, a path
//! report), which it passes up as it is. Each segment goes up once, decoded
//! (`segment::decode`) or with the error that stops its decoding; the
//! octets go up with it, read in place. Dropping or resetting for an error
//! is the connection's call (RFC 9293 section 3.1, MUST-7). From above it
//! takes what the connection gives IP: a segment to send, which it encodes
//! (`segment::encode`) into a header that goes down before the payload, or
//! anything else, which it passes down as it is.
//!
//! It holds at most one item each way. It has no timers.

use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up, Wake};

use crate::segment::{DecodeError, Decoded, Header, Network, Outgoing, Summary, decode, encode};

/// What IP hands the connection.
pub enum FromIp<B, F, O> {
    /// A segment's octets and IP's facts about it.
    Segment {
        /// The octets.
        bytes: B,
        /// IP's facts about them.
        facts: F,
    },
    /// Anything else IP says.
    Other(O),
}

/// What the codec hands the connection.
pub enum Arrived<B, F, O> {
    /// A segment that decodes.
    Segment {
        /// Its octets.
        bytes: B,
        /// IP's facts about them.
        facts: F,
        /// What they decode to.
        decoded: Decoded,
    },
    /// Octets that are not a segment, with the first error `decode` finds.
    Malformed {
        /// The octets.
        bytes: B,
        /// IP's facts about them.
        facts: F,
        /// Why they are not a segment.
        error: DecodeError,
    },
    /// Anything else IP said.
    Other(O),
}

/// A segment's fields for the codec to send; ports come from the codec's
/// socket pair.
#[derive(Copy, Debug)]
pub struct Segment {
    /// Sequence Number.
    pub sequence: u32,
    /// Acknowledgment Number.
    pub acknowledgment: u32,
    /// The eight control bits.
    pub flags: u8,
    /// Window.
    pub window: u16,
    /// Urgent Pointer.
    pub urgent: u16,
    /// The options.
    pub options: Summary,
}

/// What the connection gives IP.
pub enum ToIp<P, M, O> {
    /// A segment to send, with what IP needs to send it.
    Segment {
        /// The fields.
        segment: Segment,
        /// The payload.
        payload: P,
        /// What IP needs besides the octets.
        more: M,
    },
    /// Anything else for IP.
    Other(O),
}

/// What the codec gives IP.
pub enum Sent<P, M, O> {
    /// A segment's octets: `header`, then `payload`.
    Segment {
        /// The header and option area, checksum included.
        header: Header,
        /// The payload.
        payload: P,
        /// What IP needs besides the octets.
        more: M,
    },
    /// Anything else for IP.
    Other(O),
}

/// The connection's network and ports: what a sent segment's ports and
/// every checksum need.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pair {
    /// The network, with the addresses of the pseudo-header.
    pub network: Network,
    /// This side's port.
    pub local_port: u16,
    /// The peer's port.
    pub remote_port: u16,
}

/// The codec for one connection.
///
/// `B` is a received segment's octets, `F` IP's facts about them, `I`
/// anything else IP says; `P` a sent payload, `M` what IP needs to send it,
/// `O` anything else the connection asks of IP.
pub struct Codec<B, F, I, P, M, O> {
    pair: Pair,
    up: Option<Up<Arrived<B, F, I>>>,
    down: Option<Down<Sent<P, M, O>>>,
}

impl<B, F, I, P, M, O> Codec<B, F, I, P, M, O> {
    /// A codec for the connection between `pair`'s addresses and ports.
    #[must_use]
    pub const fn new(pair: Pair) -> Self {
        Self {
            pair,
            up: None,
            down: None,
        }
    }
}

/// What a segment's octets go up as.
fn arrived<B: AsRef<[u8]>, F, I>(network: &Network, bytes: B, facts: F) -> Arrived<B, F, I> {
    match decode(network, bytes.as_ref()) {
        Ok(decoded) => Arrived::Segment {
            bytes,
            facts,
            decoded,
        },
        Err(error) => Arrived::Malformed {
            bytes,
            facts,
            error,
        },
    }
}

/// What a segment to send goes down as, or `None` when it has no encoding.
fn sent<P: AsRef<[u8]>, M, O>(
    pair: &Pair,
    segment: &Segment,
    payload: P,
    more: M,
) -> Option<Sent<P, M, O>> {
    let outgoing = Outgoing {
        source_port: pair.local_port,
        destination_port: pair.remote_port,
        sequence: segment.sequence,
        acknowledgment: segment.acknowledgment,
        flags: segment.flags,
        window: segment.window,
        urgent: segment.urgent,
        options: segment.options,
    };
    match encode(&pair.network, &outgoing, payload.as_ref()) {
        Some(header) => Some(Sent::Segment {
            header,
            payload,
            more,
        }),
        None => None,
    }
}

/// From below: one item, when the upward place is empty.
impl<B: AsRef<[u8]>, F, I, P, M, O> SM<Up<FromIp<B, F, I>>> for Codec<B, F, I, P, M, O> {
    fn step<S: Source<Up<FromIp<B, F, I>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        if self.up.is_some() {
            return None;
        }
        let Some(Up(item)) = inputs.next() else {
            return None;
        };
        let up = match item {
            FromIp::Segment { bytes, facts } => arrived(&self.pair.network, bytes, facts),
            FromIp::Other(other) => Arrived::Other(other),
        };
        self.up = Some(Up(up));
        Some(now)
    }
}

/// From above: one item, when the downward place is empty. A segment with
/// no encoding is taken and nothing goes down for it.
impl<B, F, I, P: AsRef<[u8]>, M, O> SM<Down<ToIp<P, M, O>>> for Codec<B, F, I, P, M, O> {
    fn step<S: Source<Down<ToIp<P, M, O>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        let Some(Down(item)) = inputs.next() else {
            return None;
        };
        let down = match item {
            ToIp::Segment {
                segment,
                payload,
                more,
            } => sent(&self.pair, &segment, payload, more),
            ToIp::Other(other) => Some(Sent::Other(other)),
        };
        if let Some(item) = down {
            self.down = Some(Down(item));
        }
        Some(now)
    }
}

impl<B, F, I, P, M, O> Source<Up<Arrived<B, F, I>>> for Codec<B, F, I, P, M, O> {
    fn next(&mut self) -> Option<Up<Arrived<B, F, I>>> {
        self.up.take()
    }

    fn front(&self) -> Option<&Up<Arrived<B, F, I>>> {
        // `Option::as_ref` is an axiom in Aeneas's library.
        match &self.up {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.up = None;
    }
}

impl<B, F, I, P, M, O> Source<Down<Sent<P, M, O>>> for Codec<B, F, I, P, M, O> {
    fn next(&mut self) -> Option<Down<Sent<P, M, O>>> {
        self.down.take()
    }

    fn front(&self) -> Option<&Down<Sent<P, M, O>>> {
        match &self.down {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.down = None;
    }
}

impl<B, F, I, P, M, O> Room<Up<FromIp<B, F, I>>> for Codec<B, F, I, P, M, O> {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl<B, F, I, P, M, O> Room<Down<ToIp<P, M, O>>> for Codec<B, F, I, P, M, O> {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl<B, F, I, P, M, O> Holds<Up<Arrived<B, F, I>>> for Codec<B, F, I, P, M, O> {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl<B, F, I, P, M, O> Holds<Down<Sent<P, M, O>>> for Codec<B, F, I, P, M, O> {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

/// It has no timers.
impl<B, F, I, P, M, O> Wake for Codec<B, F, I, P, M, O> {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// The header of a segment `segment::encode` wrote, as a slice.
#[must_use]
pub fn header_bytes(header: &Header) -> &[u8] {
    &header.bytes[..header.len as usize]
}

// A derived clone would call `Option`'s clone, which Aeneas's library
// leaves as an axiom.
impl Clone for Segment {
    fn clone(&self) -> Self {
        *self
    }
}
