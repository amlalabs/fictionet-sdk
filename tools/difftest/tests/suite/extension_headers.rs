//! A host that answers a packet with extension headers wrongly is found.

use fictionet_difftest::extension_headers::problems;
use fictionet_difftest::ours;
use fictionet_difftest::scenarios::peer_host;

use super::planted::{Fault, Planted, Sound};

/// Where the kind, the code, the checksum's last octet and the pointer's last
/// octet of an `ICMPv6` message are in a frame.
const KIND: usize = 54;
const CODE: usize = 55;
const CHECKSUM: usize = 57;
const POINTER: usize = 61;

/// Changes the octet at `.0` of each Parameter Problem from even to odd or back,
/// and its checksum with it.
struct Misled(usize);

impl Fault for Misled {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in sent {
            if is_icmp(frame) && frame[KIND] == 4 {
                let was = frame[self.0];
                frame[self.0] ^= 1;
                let check = [frame[CHECKSUM - 1], frame[CHECKSUM]];
                // The changed octet is the low one of its 16-bit word.
                let sum = u32::from(!u16::from_be_bytes(check)) + 0xffff + u32::from(was ^ 1)
                    - u32::from(was);
                let sum = (sum & 0xffff) + (sum >> 16);
                frame[CHECKSUM - 1..=CHECKSUM].copy_from_slice(&(!(sum as u16)).to_be_bytes());
            }
        }
    }
}

/// Sends no Echo Reply and no error.
struct Mute;

impl Fault for Mute {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        sent.retain(|frame| !(is_icmp(frame) && matches!(frame[KIND], 4 | 129)));
    }
}

fn is_icmp(frame: &[u8]) -> bool {
    frame[12..14] == [0x86, 0xdd] && frame[20] == 58
}

/// How many steps of the case `name` Fictionet with `fault` takes wrongly.
fn wrong(name: &str, fault: impl Fault + 'static) -> usize {
    let stack = Box::new(ours::Host::new(&peer_host(1), 0));
    let found = problems(name, Box::new(Planted { stack, fault }));
    found.expect("a case of this name").len()
}

#[test]
fn a_wrong_answer_to_extension_headers_is_found() {
    assert_eq!(wrong("extension-headers-refused-v6", Misled(CODE)), 11);
    assert_eq!(wrong("extension-headers-refused-v6", Misled(POINTER)), 11);
    assert_eq!(wrong("extension-headers-refused-v6", Mute), 11);
    assert_eq!(wrong("extension-headers-taken-v6", Mute), 6);
    for case in ["taken", "refused", "dropped"] {
        let case = format!("extension-headers-{case}-v6");
        assert_eq!(wrong(&case, Sound), 0, "control: {case}");
    }
}
