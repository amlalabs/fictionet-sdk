//! A host that takes the wrong route or the wrong source address is found.

use fictionet_difftest::ours;
use fictionet_difftest::route_choice::{host, problems};

use super::planted::{Fault, Planted, Sound};

/// The octets of a frame where the router's number and the IPv6 source are.
const STATION: usize = 5;
const SOURCE: std::ops::Range<usize> = 22..38;

/// The Ethernet types of IPv4 and IPv6.
const IP: [[u8; 2]; 2] = [[8, 0], [0x86, 0xdd]];

/// Gives every packet to the first router.
struct Lazy;

impl Fault for Lazy {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in sent {
            if IP.iter().any(|kind| frame[12..14] == *kind) {
                frame[STATION] = 11;
            }
        }
    }
}

/// Sends each UDP datagram from the first address it sent one from.
#[derive(Default)]
struct Loyal(Option<Vec<u8>>);

impl Fault for Loyal {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in sent {
            if frame[12..14] == IP[1] && frame[20] == 17 {
                let first = self.0.get_or_insert_with(|| frame[SOURCE].to_vec());
                frame[SOURCE].copy_from_slice(first);
            }
        }
    }
}

/// How many steps of the case `name` Fictionet with `fault` takes wrongly.
fn wrong(name: &str, fault: impl Fault + 'static) -> usize {
    let stack = Box::new(ours::Host::new(&host(1), 0));
    let found = problems(name, Box::new(Planted { stack, fault }));
    found.expect("a case of this name").len()
}

#[test]
fn a_wrong_route_or_source_is_found() {
    // All but those the first router has.
    assert_eq!(wrong("route-prefix", Lazy), 4);
    assert_eq!(wrong("route-prefix-v6", Lazy), 4);
    // All but the two that a link-local source is right for.
    assert_eq!(wrong("source-address-v6", Loyal::default()), 7);
    for case in ["route-prefix", "route-prefix-v6", "source-address-v6"] {
        assert_eq!(wrong(case, Sound), 0, "control: {case}");
    }
}
