//! IPv4 transmit fragmentation (RFC 791 section 3.2).
//!
//! Splits an outbound IPv4 datagram whose payload exceeds the link MTU into
//! 8-octet-aligned fragments sharing one `Identification`, with `MF = 1` on
//! every non-final fragment and `MF = 0` on the final fragment. Refuses to
//! fragment when `DF = 1` (`dont_fragment = true`), when `mtu < 68` (RFC 791
//! section 3.2 minimum MTU), or when the original datagram would exceed
//! 65,535 octets (`payload_len > 65,515`).

use fictionet_core::Address;
use fictionet_interface_datagrams::{SendRefusal, length};
use fictionet_interface_packets::Frame;
use fictionet_proto_ip::ipv4;

/// Minimum IPv4 link MTU (RFC 791 section 3.2: 60-octet max header + 8-octet
/// minimum fragment payload).
pub const MIN_MTU: usize = 68;

/// Maximum payload of a single IPv4 datagram with a 20-octet header
/// (`65,535 - 20 = 65,515`).
pub const MAX_PAYLOAD: usize = ipv4::TOTAL_MAX - ipv4::HEADER_MIN;

/// Maximum payload octets in a non-final IPv4 fragment for link `mtu`:
/// the largest multiple of 8 at most `mtu - 20` (and at most `65,512`), or
/// `0` when `mtu < 68`.
#[must_use]
pub const fn max_fragment_payload(mtu: usize) -> usize {
    if mtu < MIN_MTU {
        return 0;
    }
    let capped = if mtu > ipv4::TOTAL_MAX {
        ipv4::TOTAL_MAX
    } else {
        mtu
    };
    ((capped - ipv4::HEADER_MIN) / 8) * 8
}

/// Number of IPv4 fragments needed to send `payload_len` octets over `mtu`,
/// or `0` when `mtu < 68` or `payload_len > MAX_PAYLOAD`.
#[must_use]
pub const fn fragment_count(payload_len: usize, mtu: usize) -> usize {
    if (mtu < MIN_MTU) | (payload_len > MAX_PAYLOAD) {
        return 0;
    }
    if payload_len == 0 {
        return 1;
    }
    let chunk = max_fragment_payload(mtu);
    let q = payload_len / chunk;
    let r = payload_len % chunk;
    if r == 0 { q } else { q + 1 }
}

/// Planned slice and header metadata for one IPv4 TX fragment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FragmentPlan {
    /// Fragment Offset field in 8-octet units (13 bits, `<= 0x1fff`).
    pub offset_units: u16,
    /// Byte offset into the original datagram payload (`offset_units * 8`).
    pub data_start: usize,
    /// Number of payload octets carried in this fragment.
    pub data_len: usize,
    /// More Fragments (`MF`) flag: `true` for every non-final fragment.
    pub more_fragments: bool,
}

/// Computes the `index`-th fragment plan for an IPv4 datagram of
/// `payload_len` payload octets over link `mtu`.
///
/// Returns `None` when `mtu < 68`, `payload_len > MAX_PAYLOAD`, or `index`
/// is past the last fragment.
#[must_use]
pub const fn plan_fragment(payload_len: usize, mtu: usize, index: usize) -> Option<FragmentPlan> {
    if (mtu < MIN_MTU) | (payload_len > MAX_PAYLOAD) {
        return None;
    }
    if payload_len == 0 {
        if index == 0 {
            return Some(FragmentPlan {
                offset_units: 0,
                data_start: 0,
                data_len: 0,
                more_fragments: false,
            });
        }
        return None;
    }
    let chunk = max_fragment_payload(mtu);
    let count = fragment_count(payload_len, mtu);
    if index >= count {
        return None;
    }
    let start = index * chunk;
    let rem = payload_len - start;
    let (data_len, more_fragments) = if rem > chunk {
        (chunk, true)
    } else {
        (rem, false)
    };
    Some(FragmentPlan {
        offset_units: (start / 8) as u16,
        data_start: start,
        data_len,
        more_fragments,
    })
}

/// Writes the `index`-th IPv4 fragment of `(header, payload)` for link `mtu`
/// into the front of `out`, returning the fragment's total wire length
/// (`20 + data_len`).
///
/// Returns `None` without writing a valid fragment when `header.dont_fragment`
/// is set (RFC 791 section 3.2), `mtu < 68`, `payload.len() > MAX_PAYLOAD`,
/// `index` is out of range, or `out` is too short for the fragment.
pub fn write_fragment_at(
    out: &mut [u8],
    header: &ipv4::Outgoing,
    payload: &[u8],
    mtu: usize,
    index: usize,
) -> Option<usize> {
    if header.dont_fragment {
        return None;
    }
    let Some(plan) = plan_fragment(payload.len(), mtu, index) else {
        return None;
    };
    let total = ipv4::HEADER_MIN + plan.data_len;
    if out.len() < total {
        return None;
    }
    let end = plan.data_start + plan.data_len;
    out[ipv4::HEADER_MIN..total].copy_from_slice(&payload[plan.data_start..end]);
    if !ipv4::write_fragment(
        &mut out[..total],
        header,
        plan.more_fragments,
        plan.offset_units,
    ) {
        return None;
    }
    Some(total)
}

/// Caller-arena staging buffer for one outbound fragmented IPv4 datagram.
pub struct TxFrag<B> {
    buf: B,
    active: bool,
    header: ipv4::Outgoing,
    next_hop: Address,
    payload_len: usize,
    mtu: usize,
    next_index: usize,
    total_frags: usize,
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> TxFrag<B> {
    /// Creates an idle TX fragmentation staging buffer over caller arena `buf`.
    #[must_use]
    pub const fn new(buf: B) -> Self {
        Self {
            buf,
            active: false,
            header: ipv4::Outgoing {
                tos: 0,
                identification: 0,
                dont_fragment: false,
                ttl: 0,
                protocol: 0,
                source: 0,
                destination: 0,
            },
            next_hop: Address::V4([0, 0, 0, 0]),
            payload_len: 0,
            mtu: 0,
            next_index: 0,
            total_frags: 0,
        }
    }

    /// Whether a fragmented IPv4 datagram still has fragments queued to emit.
    #[must_use]
    pub const fn is_active(&self) -> bool {
        self.active
    }

    /// Number of fragments remaining to be emitted.
    #[must_use]
    pub const fn remaining(&self) -> usize {
        if self.active {
            self.total_frags - self.next_index
        } else {
            0
        }
    }

    /// Stages `(header, payload)` for fragmented transmission over `mtu` to
    /// `next_hop`, returning the number of fragments queued.
    ///
    /// # Errors
    ///
    /// Returns [`SendRefusal::TooLarge`] if `header.dont_fragment` is set,
    /// `mtu < 68`, `payload.len() > MAX_PAYLOAD`, or `payload` does not fit
    /// in the caller's staging buffer.
    pub fn stage(
        &mut self,
        header: ipv4::Outgoing,
        next_hop: Address,
        mtu: usize,
        payload: &[u8],
    ) -> Result<usize, SendRefusal> {
        if header.dont_fragment | (mtu < MIN_MTU) | (payload.len() > MAX_PAYLOAD) {
            return Err(SendRefusal::TooLarge);
        }
        if payload.len() > self.buf.as_ref().len() {
            return Err(SendRefusal::TooLarge);
        }
        let count = fragment_count(payload.len(), mtu);
        if count == 0 {
            return Err(SendRefusal::TooLarge);
        }
        self.buf.as_mut()[..payload.len()].copy_from_slice(payload);
        self.header = header;
        self.next_hop = next_hop;
        self.payload_len = payload.len();
        self.mtu = mtu;
        self.next_index = 0;
        self.total_frags = count;
        self.active = true;
        Ok(count)
    }

    /// Link-layer frame request for the next pending fragment, or `None`
    /// when idle.
    #[must_use]
    pub const fn next_frame(&self) -> Option<Frame<u32>> {
        if !self.active {
            return None;
        }
        let Some(plan) = plan_fragment(self.payload_len, self.mtu, self.next_index) else {
            return None;
        };
        let total = ipv4::HEADER_MIN + plan.data_len;
        Some(Frame {
            next_hop: self.next_hop,
            bytes: length(total),
            tos: self.header.tos,
        })
    }

    /// Writes the next pending fragment into `out` and advances to the
    /// following fragment, returning the wire length written.
    pub fn emit_next(&mut self, out: &mut [u8]) -> Option<usize> {
        if !self.active {
            return None;
        }
        let payload = &self.buf.as_ref()[..self.payload_len];
        let Some(written) =
            write_fragment_at(out, &self.header, payload, self.mtu, self.next_index)
        else {
            return None;
        };
        self.next_index += 1;
        if self.next_index >= self.total_frags {
            self.active = false;
        }
        Some(written)
    }

    /// Cancels any pending fragmented datagram.
    pub const fn cancel(&mut self) {
        self.active = false;
        self.next_index = 0;
        self.total_frags = 0;
    }
}
