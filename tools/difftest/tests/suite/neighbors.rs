//! A host that takes the wrong Ethernet address for a neighbor, or answers a
//! solicitation wrongly, is found.

use fictionet_difftest::neighbors::problems;
use fictionet_difftest::ours;
use fictionet_difftest::scenarios::peer_host;

use super::planted::{Fault, Planted, Sound};

/// Where the kind and the flags of an `ICMPv6` message are in a frame.
const KIND: usize = 54;
const FLAGS: usize = 58;
const SOLICITED: u8 = 0x40;
const OVERRIDE: u8 = 0x20;

/// Sends each Echo Reply to the first station, whatever it was told.
struct Deaf;

impl Fault for Deaf {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in sent {
            if is_icmp(frame, 129) {
                frame[5] = 21;
            }
        }
    }
}

/// Never sets this flag in an advertisement.
struct Without(u8);

impl Fault for Without {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in sent {
            if is_icmp(frame, 136) {
                frame[FLAGS] &= !self.0;
            }
        }
    }
}

fn is_icmp(frame: &[u8], kind: u8) -> bool {
    frame[12..14] == [0x86, 0xdd] && frame[20] == 58 && frame[KIND] == kind
}

/// How many steps of the case `name` Fictionet with `fault` takes wrongly.
fn wrong(name: &str, fault: impl Fault + 'static) -> usize {
    let stack = Box::new(ours::Host::new(&peer_host(1), 0));
    let found = problems(name, Box::new(Planted { stack, fault }));
    found.expect("a case of this name").len()
}

#[test]
fn a_wrong_neighbor_or_advertisement_is_found() {
    assert_eq!(wrong("neighbor-advertised-v6", Deaf), 1);
    assert_eq!(wrong("neighbor-solicited-v6", Deaf), 1);
    assert_eq!(wrong("neighbor-solicited-v6", Without(SOLICITED)), 2);
    assert_eq!(wrong("neighbor-solicited-v6", Without(OVERRIDE)), 3);
    for case in ["neighbor-advertised-v6", "neighbor-solicited-v6"] {
        assert_eq!(wrong(case, Sound), 0, "control: {case}");
    }
}
