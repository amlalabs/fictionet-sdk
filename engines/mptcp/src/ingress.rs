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

#[cfg(test)]
mod tests {
    use fictionet_codec::parse::{Bytewise, Parse};
    use fictionet_proto_tcp::tcp::{Error, OptionEvent, Options};

    use super::*;

    fn check(wire: &[u8], syn: bool) -> bool {
        fn next(parser: &mut impl Parse<Out = OptionEvent, Error = Error>) -> Option<OptionEvent> {
            parser.next().map(|out| out.unwrap().found())
        }

        let mut parser = Options::new();
        let mut options = [TcpOption::End; 40];
        let mut count = 0;
        for &byte in wire {
            parser.byte(byte);
            if let Some(OptionEvent::Option(option)) = next(&mut parser) {
                options[count] = option;
                count += 1;
            }
        }
        parser.end().unwrap();
        assert_eq!(next(&mut parser), Some(OptionEvent::End));
        ignore_segment(syn, &options[..count], wire)
    }

    #[test]
    fn v0_extensibility_is_checked_before_tcp_processing() {
        let mut wire = [2, 4, 5, 180, 1, 1, 30, 4, 1, 0x41, 30, 4, 0, 0xc0, 0, 0];
        assert!(check(&wire, true));
        assert!(!check(&wire, false));
        wire[12] = 1;
        assert!(!check(&wire, true));
        wire[12] = 0;
        wire[13] = 0x21;
        assert!(!check(&wire, true));
    }

    #[test]
    fn short_non_capable_and_non_mptcp_options_do_not_drop_the_syn() {
        assert!(!check(&[30, 2, 0, 0], true));
        assert!(!check(&[30, 3, 0, 0], true));
        assert!(!check(&[30, 4, 0x10, 0x40], true));
        assert!(!check(&[31, 4, 0, 0x40], true));
    }
}
