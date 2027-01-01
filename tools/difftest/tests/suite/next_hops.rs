//! A host that takes a router's message wrongly is found.

use fictionet_difftest::next_hops::{host, problems};
use fictionet_difftest::ours;

use super::planted::{Fault, Planted, Sound};

/// The octets of the frame where the IPv6 hop limit, the `ICMPv6` type and the
/// Router Lifetime are.
const HOP_LIMIT: usize = 21;
const KIND: usize = 54;
const LIFETIME: std::ops::Range<usize> = 60..62;

fn is_advertisement(frame: &[u8]) -> bool {
    frame[12..14] == [0x86, 0xdd] && frame.get(KIND) == Some(&134)
}

/// Takes an advertisement that a router may have forwarded.
struct Credulous;

impl Fault for Credulous {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        if is_advertisement(frame) {
            frame[HOP_LIMIT] = 255;
        }
    }
}

/// Keeps a router that says it is none any more.
struct Loyal;

impl Fault for Loyal {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        if is_advertisement(frame) && frame[LIFETIME] == [0, 0] {
            frame.truncate(14);
        }
    }
}

/// Follows no IPv4 Redirect.
struct Stubborn;

impl Fault for Stubborn {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        if frame[12..14] == [8, 0] && (frame[23], frame[34]) == (1, 5) {
            frame.truncate(14);
        }
    }
}

/// Sends its first datagram with the router's hop limit, and then its own.
struct Forgetful(u8);

impl Fault for Forgetful {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in sent {
            if frame[12..14] == [0x86, 0xdd] && frame[20] == 17 {
                frame[HOP_LIMIT] = std::mem::replace(&mut self.0, 64);
            }
        }
    }
}

/// How many MUSTs Fictionet with `fault` breaks in the case `name`.
fn broken(name: &str, fault: impl Fault + 'static) -> usize {
    let stack = Box::new(ours::Host::new(&host(1), 0));
    let found = problems(name, Box::new(Planted { stack, fault }));
    found.expect("a case of this name").len()
}

#[test]
fn a_router_s_message_taken_wrongly_is_found() {
    assert!(broken("next-hop-advertisement-v6", Credulous) > 0);
    assert!(broken("next-hop-routers-go-v6", Loyal) > 0);
    assert!(broken("next-hop-redirect", Stubborn) > 0);
    assert_eq!(broken("next-hop-hop-limit-v6", Forgetful(33)), 1);
    for case in [
        "next-hop-advertisement-v6",
        "next-hop-routers-go-v6",
        "next-hop-redirect",
        "next-hop-hop-limit-v6",
    ] {
        assert_eq!(broken(case, Sound), 0, "control: {case}");
    }
}
