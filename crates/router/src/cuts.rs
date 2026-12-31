//! A packet written out whole or in fragments (RFC 1812 sections 4.2.2.7 and
//! 5.3.1).

use fictionet_codec::checksum::internet;

use crate::header::ipv4_header_len;
use crate::options::end_of;

/// More Fragments.
const MORE: u16 = 0x2000;

/// What goes out of a packet at once: its header, and the `data` octets from
/// `start`.
pub struct Piece {
    pub header: usize,
    pub start: usize,
    pub data: usize,
    /// Whether more of the packet is to go after it.
    pub more: bool,
}

/// The next piece of the packet `octets`, `sent` data octets of which went,
/// on a link that takes `mtu` octets. Only IPv4 is ever cut.
pub const fn piece(octets: &[u8], sent: usize, mtu: u32) -> Piece {
    let is_v4 = octets[0] >> 4 == 4;
    let header = if is_v4 { ipv4_header_len(octets) } else { 0 };
    let start = header + sent;
    let left = octets.len() - start;
    let room = (mtu as usize).saturating_sub(header);
    let more = is_v4 & (left > room);
    Piece {
        header,
        start,
        data: if more { room & !7 } else { left },
        more,
    }
}

/// Whether each part that [`piece`] makes of the IPv4 packet `octets`, which
/// is longer than `mtu`, has a Fragment Offset: its 13 bits have none past
/// 8,191 (RFC 791 section 3.1).
///
/// A device takes at least 68 octets and a header has at most 60, so a part
/// has room for at least one block of eight.
pub const fn have_offsets(octets: &[u8], mtu: u32) -> bool {
    let mtu = mtu as usize;
    let blocks = (mtu - ipv4_header_len(octets)) / 8;
    let before_last = (octets.len() - mtu - 1) / (blocks * 8) + 1;
    let first = u16::from_be_bytes([octets[6], octets[7]]) & 0x1fff;
    first as usize + before_last * blocks <= 0x1fff
}

/// Writes `piece` of the packet `octets` into `out`, which it fills.
pub fn write(octets: &[u8], piece: &Piece, out: &mut [u8]) {
    let header = piece.header;
    out[..header].copy_from_slice(&octets[..header]);
    out[header..].copy_from_slice(&octets[piece.start..piece.start + piece.data]);
    let sent = piece.start - header;
    if (sent == 0) & !piece.more {
        return;
    }
    let header = &mut out[..header];
    if sent > 0 {
        blank_options(header);
    }
    let total = (piece.header + piece.data) as u16;
    // Without the reserved flag, as Linux.
    let mut place = u16::from_be_bytes([octets[6] & 0x7f, octets[7]]) + (sent / 8) as u16;
    if piece.more {
        place |= MORE;
    }
    header[2..4].copy_from_slice(&total.to_be_bytes());
    header[6..8].copy_from_slice(&place.to_be_bytes());
    seal(header);
}

/// Writes the checksum of the IPv4 header `header`.
pub fn seal(header: &mut [u8]) {
    header[10..12].copy_from_slice(&[0, 0]);
    let sum = internet(header);
    header[10..12].copy_from_slice(&sum.to_be_bytes());
}

/// Puts No Operation in place of each option of the IPv4 header `header`
/// that is not copied into later fragments (RFC 791 section 3.1).
fn blank_options(header: &mut [u8]) {
    let mut at = 20;
    while at < header.len() {
        let end = end_of(header, at);
        if (header[at] != 0) & (header[at] & 0x80 == 0) {
            header[at..end].fill(1);
        }
        at = end;
    }
}
