//! The MP_CAPABLE check that precedes TCP processing.

use fictionet_proto_mptcp::mptcp::{KIND, MAX_LEN};
use fictionet_proto_tcp::tcp::TcpOption;

#[inline]
fn ignore_option(option: &TcpOption, wire: &[u8]) -> bool {
    let TcpOption::Other { kind, data } = option else {
        return false;
    };
    if *kind != KIND {
        return false;
    }
    let Some(body) = data.of(wire) else {
        return false;
    };
    if (body.len() < 2) | (body.len() > MAX_LEN - 2) {
        return false;
    }
    (body[0] == 0) & ((body[1] / 64) % 2 == 1)
}

/// Whether to ignore the whole segment before TCP processes it.
///
/// `options` is the TCP codec's ordered option list. Its spans address `wire`,
/// the backing bytes supplied to that codec. RFC 6824 §3.1 ignores a SYN
/// carrying version-zero MP_CAPABLE with the B bit set. For version one,
/// RFC 8684 §3.1 instead leaves the segment to TCP and ignores the option.
#[inline]
pub fn ignore_segment(syn: bool, options: &[TcpOption], wire: &[u8]) -> bool {
    if !syn {
        return false;
    }
    let mut index = 0;
    while index < options.len() {
        if ignore_option(&options[index], wire) {
            return true;
        }
        index += 1;
    }
    false
}
