//! Which Ethernet address a host sends to after a neighbour's ARP packets
//! name another one.
//!
//! The harness is one neighbour after another. Each asks for the host by ARP,
//! which the host remembers (RFC 826), and then sends ARP packets that name
//! the same Ethernet address or another. An Echo Request at the end shows the
//! address the host has: its reply goes there. RFC 826 lets the newest packet
//! win at once. Linux and Fictionet hold a pair for a second against some
//! packets: `rfc/link/DEVIATIONS.md` says which, under "ARP merge lock time",
//! and where the two still differ. A choice that is not Linux's
//! fails unless the case says that it differs, and then Linux's choice fails.

use std::net::IpAddr;

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4};

use crate::dst::frames::{self, Ip4};
use crate::probe::{self, LinuxTarget, Role, SimTarget, Target};
use crate::scenarios::peer_host;
use crate::suite::{Cell, Options, Pairing, boot_failure};
use crate::vm::{Vm, VmConfig};
use crate::wire;

/// The neighbour's Ethernet addresses.
const FIRST: [u8; 6] = [2, 0, 0, 0, 0xa, 1];
const OTHER: [u8; 6] = [2, 0, 0, 0, 0xb, 1];

/// The choice of a host that sent the Echo Reply to neither, or none.
const NONE: &str = "no Echo Reply to the neighbour";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Arp {
    /// Asks for the host.
    Request,
    /// Answers the host.
    Reply,
    /// A request for the neighbour's own IPv4 address.
    OwnRequest,
    /// A reply to the neighbour's own IPv4 address at its own Ethernet one.
    OwnReply,
    /// A reply to the neighbour's own IPv4 address at the host's Ethernet one.
    OwnReplyToHost,
    /// No ARP packet: an Echo Request, which the host answers.
    Echo,
}

struct Case {
    name: &'static str,
    /// When each packet goes, in milliseconds from the first.
    packets: &'static [(u64, Arp, [u8; 6])],
    /// Whether Fictionet's choice is known to be the other one than Linux's.
    differs: bool,
}

const CASES: &[Case] = &[
    Case {
        name: "arp-reply-soon",
        packets: &[
            (0, Arp::Request, FIRST),
            (100, Arp::Reply, FIRST),
            (500, Arp::Reply, OTHER),
        ],
        differs: false,
    },
    Case {
        name: "arp-reply-late",
        packets: &[
            (0, Arp::Request, FIRST),
            (100, Arp::Reply, FIRST),
            (2000, Arp::Reply, OTHER),
        ],
        differs: false,
    },
    Case {
        name: "arp-reply-after-first-reply",
        packets: &[
            (0, Arp::Request, FIRST),
            (900, Arp::Reply, FIRST),
            (1400, Arp::Reply, OTHER),
        ],
        differs: false,
    },
    Case {
        name: "arp-reply-after-same-reply",
        packets: &[
            (0, Arp::Request, FIRST),
            (100, Arp::Reply, FIRST),
            (1600, Arp::Reply, FIRST),
            (2000, Arp::Reply, OTHER),
        ],
        differs: false,
    },
    Case {
        name: "arp-reply-after-same-request",
        packets: &[
            (0, Arp::Request, FIRST),
            (1600, Arp::Request, FIRST),
            (2000, Arp::Reply, OTHER),
        ],
        differs: false,
    },
    Case {
        name: "arp-request-soon",
        packets: &[(0, Arp::Request, FIRST), (400, Arp::Request, OTHER)],
        differs: false,
    },
    Case {
        name: "arp-request-after-same-request",
        packets: &[
            (0, Arp::Request, FIRST),
            (1600, Arp::Request, FIRST),
            (2000, Arp::Request, OTHER),
        ],
        differs: false,
    },
    Case {
        name: "arp-own-request-soon",
        packets: &[(0, Arp::Request, FIRST), (400, Arp::OwnRequest, OTHER)],
        differs: false,
    },
    Case {
        name: "arp-own-reply-soon",
        packets: &[(0, Arp::Request, FIRST), (400, Arp::OwnReply, OTHER)],
        differs: false,
    },
    Case {
        name: "arp-own-reply-to-host-soon",
        packets: &[(0, Arp::Request, FIRST), (400, Arp::OwnReplyToHost, OTHER)],
        differs: false,
    },
    Case {
        name: "arp-reply-after-new-address",
        packets: &[
            (0, Arp::Request, FIRST),
            (100, Arp::Reply, FIRST),
            (1500, Arp::Request, OTHER),
            (2300, Arp::Reply, OTHER),
            (2900, Arp::Reply, FIRST),
        ],
        differs: false,
    },
    Case {
        name: "arp-reply-after-announced-address",
        packets: &[
            (0, Arp::Request, FIRST),
            (100, Arp::Reply, FIRST),
            (1500, Arp::OwnRequest, OTHER),
            (2300, Arp::Reply, OTHER),
            (2900, Arp::Reply, FIRST),
        ],
        differs: false,
    },
    Case {
        name: "arp-reply-after-confirmed-request",
        packets: &[
            (0, Arp::Request, FIRST),
            (100, Arp::Reply, FIRST),
            (1500, Arp::Request, FIRST),
            (1700, Arp::Reply, FIRST),
            (2200, Arp::Reply, OTHER),
        ],
        differs: false,
    },
    Case {
        name: "arp-reply-after-use",
        packets: &[
            (0, Arp::Request, FIRST),
            (1600, Arp::Echo, FIRST),
            (2000, Arp::Reply, OTHER),
        ],
        differs: true,
    },
];

fn frame(kind: Arp, mac: [u8; 6], ip: [u8; 4]) -> Vec<u8> {
    let (to_mac, to) = match kind {
        Arp::Request => ([0; 6], GUEST_V4),
        Arp::Reply => (GUEST_MAC, GUEST_V4),
        Arp::OwnRequest => ([0; 6], ip),
        Arp::OwnReply => (mac, ip),
        Arp::OwnReplyToHost => (GUEST_MAC, ip),
        Arp::Echo => return echo(mac, ip),
    };
    let mut frame = wire::build_arp_reply(mac, ip, to_mac, to);
    frame[..6].copy_from_slice(&GUEST_MAC);
    if matches!(kind, Arp::Request | Arp::OwnRequest) {
        frame[21] = 1;
    }
    frame
}

fn echo(mac: [u8; 6], ip: [u8; 4]) -> Vec<u8> {
    let (us, host) = (IpAddr::from(ip), IpAddr::from(GUEST_V4));
    let echo = frames::icmp(us, host, (8, 0), 1, b"where do you send this?");
    let header = Ip4 {
        id: 1,
        df: false,
        ttl: 64,
    };
    let packet = frames::ip_packet(us, host, 1, &echo, header);
    frames::ethernet(mac, GUEST_MAC, &packet)
}

/// Runs `case` as the neighbour `ip`: where the host's Echo Reply goes.
fn choice(case: &Case, ip: [u8; 4], target: &mut dyn Target) -> &'static str {
    let mut at = 0;
    for &(due, kind, mac) in case.packets {
        let _ = target.frames(due - at);
        at = due;
        target.send(frame(kind, mac, ip));
    }
    let _ = target.frames(50);
    target.send(echo(FIRST, ip));
    target
        .frames(300)
        .iter()
        .find(|f| f[12..14] == [8, 0] && f[23] == 1 && f[30..34] == ip)
        .map_or(NONE, |f| {
            if f[..6] == FIRST {
                "the first address"
            } else if f[..6] == OTHER {
                "the other address"
            } else {
                NONE
            }
        })
}

/// Every case on each in-process stack, and on Linux when `vm` is given.
#[must_use]
pub fn run(options: &Options, vm: Option<&VmConfig>) -> Vec<Cell> {
    let wanted = || {
        CASES.iter().enumerate().filter(|(_, c)| {
            let only = options.only.as_ref();
            only.is_none_or(|o| c.name.contains(o.as_str()))
        })
    };
    // One neighbour for each case: a guest remembers the ones before.
    let neighbour = |i: usize| [10, 0, 0, 101 + i as u8];
    let mut cells = Vec::new();
    let mut linux = vec![None; CASES.len()];
    if wanted().next().is_none() {
        return cells;
    }
    if let Some(config) = vm {
        let mut config = config.clone();
        config.dir = config.dir.join("arp");
        match Vm::boot(&config) {
            Ok(mut vm) => {
                for (i, case) in wanted() {
                    let mut target = LinuxTarget::new(&mut vm);
                    let chosen = choice(case, neighbour(i), &mut target);
                    linux[i] = Some(chosen);
                    let events = target.take_events();
                    cells.push(probe::cell(
                        case.name,
                        Pairing::Linux,
                        vec![chosen.into()],
                        Vec::new(),
                        events,
                        options,
                    ));
                }
            }
            Err(e) => cells.push(boot_failure(Pairing::Linux, &e.to_string())),
        }
    }
    for pairing in Pairing::each_subject() {
        for (i, case) in wanted() {
            let stack = pairing
                .subject()
                .make(&peer_host(options.seed), &options.turns);
            let mut target = SimTarget::new(stack, Role::Closed, 9, 5000);
            let chosen = choice(case, neighbour(i), &mut target);
            let problems = match linux[i] {
                Some(linux)
                    if pairing == Pairing::OursSmol
                        && ([linux, chosen].contains(&NONE)
                            || (linux != chosen) != case.differs) =>
                {
                    vec![format!("{chosen}, and Linux: {linux}")]
                }
                _ => Vec::new(),
            };
            let events = target.take_events();
            cells.push(probe::cell(
                case.name,
                pairing,
                vec![chosen.into()],
                problems,
                events,
                options,
            ));
        }
    }
    cells
}
