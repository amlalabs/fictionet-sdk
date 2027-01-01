//! What a host does with the extension headers of an IPv6 packet.
//!
//! The harness sends an Echo Request behind extension headers. The host answers
//! it, or discards it, with a Parameter Problem that names the octet in error or
//! without one. Each step is judged by the sentence of the RFC that it names, and
//! Fictionet and Linux go through the same steps. RFC 8200 writes its own "must"
//! in small letters; RFC 4443 section 3.4 says with MUST that a packet with such
//! a problem is discarded, and with SHOULD that the message is sent.

use std::net::{IpAddr, Ipv6Addr};
use std::time::Duration;

use fictionet_difftest_guest::GUEST_MAC;

use crate::dst::frames::{self, Ip4};
use crate::probe::{self, LinuxTarget, Role, SimTarget, Target};
use crate::scenarios::{SUBJECT_MAC, peer_host, peer_ip, subject_ip};
use crate::stack::Stack;
use crate::suite::{Cell, Options, Pairing, boot_failure};
use crate::vm::{Vm, VmConfig};
use crate::wire::{pseudo, sum};

/// The values of a Next Header field.
const HOP_BY_HOP: u8 = 0;
const ROUTING: u8 = 43;
const FRAGMENT: u8 = 44;
const ICMP: u8 = 58;
const NOTHING: u8 = 59;
const OPTIONS: u8 = 60;
/// For experiments (RFC 3692), as a protocol and as a Routing Type.
const UNKNOWN: u8 = 253;

/// An extension header: its Next Header value, and its octets after the field
/// that names the next one.
type Header = (u8, &'static [u8]);

/// Padding alone.
const PADDING: &[u8] = &[0, 1, 4, 0, 0, 0, 0];
/// The same in a header of 16 octets, with an unknown option that is skipped.
const LONGER: &[u8] = &[1, 0x1e, 2, 0, 0, 0x1e, 2, 0, 0, 1, 4, 0, 0, 0, 0];

/// An unknown option whose first two bits say what to do with the packet.
const SKIP: &[u8] = &[0, 0x1e, 2, 0, 0, 1, 0];
const DISCARD: &[u8] = &[0, 0x5e, 2, 0, 0, 1, 0];
const REPORT: &[u8] = &[0, 0x9e, 2, 0, 0, 1, 0];
const REPORT_UNLESS_GROUP: &[u8] = &[0, 0xde, 2, 0, 0, 1, 0];

/// A Routing header of an unknown type, with no segment left and with one.
const ROUTED: &[u8] = &[0, UNKNOWN, 0, 0, 0, 0, 0];
const UNROUTED: &[u8] = &[0, UNKNOWN, 1, 0, 0, 0, 0];

/// A Fragment header: of a whole packet, of a piece with more after it, and of
/// a piece that ends past 65,535 octets.
const WHOLE: &[u8] = &[0, 0, 0, 0, 0, 0, 1];
const PIECE: &[u8] = &[0, 0, 1, 0, 0, 0, 2];
const PAST_THE_END: &[u8] = &[0, 0xff, 0xf8, 0, 0, 0, 3];

/// What the host has to do with a packet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Want {
    Reply,
    /// A Parameter Problem of this code that points to this octet.
    Problem(u8, u32),
    Silence,
}

struct Step {
    what: &'static str,
    headers: &'static [Header],
    /// What the last header says comes next.
    last: u8,
    /// Octets of data in the request.
    data: usize,
    to_group: bool,
    want: Want,
    rule: &'static str,
}

const fn step(
    what: &'static str,
    headers: &'static [Header],
    want: Want,
    rule: &'static str,
) -> Step {
    Step {
        what,
        headers,
        last: ICMP,
        data: 8,
        to_group: false,
        want,
        rule,
    }
}

const ANY_ORDER: &str = "RFC 8200 4.1, in any order and any number of times";
const OPTION: &str = "RFC 8200 4.2, the first two bits";
const ROUTE: &str = "RFC 8200 4.4";
const NEXT: &str = "RFC 8200 4, RFC 4443 3.4";
const PIECES: &str = "RFC 8200 4.5";

use Want::{Problem, Reply, Silence};

const CASES: &[(&str, &[Step])] = &[
    (
        "extension-headers-taken-v6",
        &[
            step("no header", &[], Reply, "RFC 4443 4.2 MUST"),
            step(
                "the recommended order",
                &[
                    (HOP_BY_HOP, PADDING),
                    (OPTIONS, PADDING),
                    (ROUTING, ROUTED),
                    (FRAGMENT, WHOLE),
                    (OPTIONS, PADDING),
                ],
                Reply,
                "RFC 8200 4.1",
            ),
            step(
                "the order turned around",
                &[
                    (OPTIONS, PADDING),
                    (FRAGMENT, WHOLE),
                    (ROUTING, ROUTED),
                    (OPTIONS, PADDING),
                ],
                Reply,
                ANY_ORDER,
            ),
            step(
                "Destination Options four times",
                &[
                    (OPTIONS, PADDING),
                    (OPTIONS, LONGER),
                    (OPTIONS, PADDING),
                    (OPTIONS, SKIP),
                ],
                Reply,
                ANY_ORDER,
            ),
            step(
                "two Routing headers with no segment left",
                &[(ROUTING, ROUTED), (ROUTING, ROUTED)],
                Reply,
                ROUTE,
            ),
            step(
                "an unknown option to skip, hop by hop",
                &[(HOP_BY_HOP, SKIP)],
                Reply,
                OPTION,
            ),
        ],
    ),
    (
        "extension-headers-refused-v6",
        &[
            Step {
                last: UNKNOWN,
                ..step("an unknown protocol", &[], Problem(1, 6), NEXT)
            },
            Step {
                last: UNKNOWN,
                ..step(
                    "an unknown protocol behind two headers",
                    &[(OPTIONS, LONGER), (ROUTING, ROUTED)],
                    Problem(1, 56),
                    NEXT,
                )
            },
            step(
                "Hop-by-Hop Options behind another header",
                &[(OPTIONS, PADDING), (HOP_BY_HOP, PADDING)],
                Problem(1, 40),
                NEXT,
            ),
            step(
                "a Routing header with a segment left",
                &[(ROUTING, UNROUTED)],
                Problem(0, 42),
                ROUTE,
            ),
            step(
                "the same behind options",
                &[(OPTIONS, PADDING), (ROUTING, UNROUTED)],
                Problem(0, 50),
                ROUTE,
            ),
            step(
                "an unknown option to report",
                &[(OPTIONS, REPORT)],
                Problem(2, 42),
                OPTION,
            ),
            step(
                "the same, hop by hop",
                &[(HOP_BY_HOP, REPORT)],
                Problem(2, 42),
                OPTION,
            ),
            step(
                "one to report unless to a group",
                &[(OPTIONS, REPORT_UNLESS_GROUP)],
                Problem(2, 42),
                OPTION,
            ),
            Step {
                to_group: true,
                ..step(
                    "an unknown option to report, to all nodes",
                    &[(OPTIONS, REPORT)],
                    Problem(2, 42),
                    OPTION,
                )
            },
            Step {
                data: 5,
                ..step(
                    "a piece of 13 octets with more after it",
                    &[(FRAGMENT, PIECE)],
                    Problem(0, 4),
                    PIECES,
                )
            },
            step(
                "a piece past 65,535 octets",
                &[(FRAGMENT, PAST_THE_END)],
                Problem(0, 42),
                PIECES,
            ),
        ],
    ),
    (
        "extension-headers-dropped-v6",
        &[
            step(
                "an unknown option to discard for",
                &[(OPTIONS, DISCARD)],
                Silence,
                OPTION,
            ),
            step(
                "the same, hop by hop",
                &[(HOP_BY_HOP, DISCARD)],
                Silence,
                OPTION,
            ),
            Step {
                to_group: true,
                ..step(
                    "one to report unless to a group, to all nodes",
                    &[(OPTIONS, REPORT_UNLESS_GROUP)],
                    Silence,
                    OPTION,
                )
            },
            Step {
                last: NOTHING,
                ..step(
                    "no next header",
                    &[(OPTIONS, PADDING)],
                    Silence,
                    "RFC 8200 4.7",
                )
            },
        ],
    ),
];

impl Step {
    /// The packet, with an Echo Request numbered `k` behind its headers.
    fn packet(&self, k: u16) -> Vec<u8> {
        let src = subject_ip(true);
        let dst = if self.to_group {
            IpAddr::V6(Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 1))
        } else {
            peer_ip(true)
        };
        let mut payload = Vec::new();
        for (i, (_, octets)) in self.headers.iter().enumerate() {
            payload.push(self.headers.get(i + 1).map_or(self.last, |next| next.0));
            payload.extend_from_slice(octets);
        }
        let first = self.headers.first().map_or(self.last, |header| header.0);
        let data = vec![k as u8; self.data];
        payload.extend(frames::icmp(src, dst, (128, 0), request(k), &data));
        frames::ip_packet(src, dst, first, &payload, Ip4::default())
    }

    /// What the host did with `packet`, by the ICMP message it sent, if any.
    fn outcome(&self, k: u16, packet: &[u8], sent: &[Vec<u8>]) -> Result<Want, String> {
        let sent = sent.iter().map(|f| &f[..]);
        let messages = frames::icmp_messages(sent, peer_ip(true), subject_ip(true));
        let mut answers = messages
            .iter()
            .filter(|m| matches!(m.octets[0], 1..=4 | 129));
        let Some(answer) = answers.next() else {
            return Ok(Silence);
        };
        if answers.next().is_some() {
            return Err("more than one answer".into());
        }
        let octets = &answer.octets;
        let rest = octets.get(4..8).and_then(|r| r.try_into().ok());
        let rest = rest.map(u32::from_be_bytes).ok_or("a cut message")?;
        let base = pseudo(peer_ip(true), subject_ip(true), 58, octets.len());
        if sum(base, octets) as u16 != 0xffff {
            return Err("a wrong checksum".into());
        }
        match octets[..2] {
            [129, 0] if rest == request(k) && octets[8..] == vec![k as u8; self.data] => Ok(Reply),
            [4, code] if &octets[8..] == packet => Ok(Problem(code, rest)),
            [4, _] => Err("a Parameter Problem that does not quote the packet".into()),
            [kind, code] => Err(format!("type {kind} code {code}")),
            _ => Err("a cut message".into()),
        }
    }
}

/// The Identifier and Sequence Number of request `k`.
fn request(k: u16) -> u32 {
    0x4d3_0000 | u32::from(k)
}

/// Takes `target` through `steps`: what it did, and what of it is wrong.
fn walk(steps: &[Step], target: &mut dyn Target) -> (Vec<String>, Vec<String>) {
    let (mut lines, mut problems) = (Vec::new(), Vec::new());
    // Its addresses are under their duplicate test at first. Then it asks for
    // the harness's Ethernet address, for a request that is not judged.
    let _ = target.frames(2000);
    let first = step("", &[], Reply, "").packet(0);
    target.send(frames::ethernet(SUBJECT_MAC, GUEST_MAC, &first));
    let _ = target.frames(200);
    for (k, step) in (1..).zip(steps) {
        let packet = step.packet(k);
        let to = if step.to_group {
            [0x33, 0x33, 0, 0, 0, 1]
        } else {
            GUEST_MAC
        };
        target.send(frames::ethernet(SUBJECT_MAC, to, &packet));
        // One error a second is all a host owes (RFC 4443 2.4(f)).
        let did = step.outcome(k, &packet, &target.frames(1100));
        let line = format!("{}: {did:?}", step.what);
        if did != Ok(step.want) {
            problems.push(format!("{line}, not {:?} ({})", step.want, step.rule));
        }
        lines.push(line);
    }
    (lines, problems)
}

fn target(stack: Box<dyn Stack>) -> SimTarget {
    SimTarget::new(stack, Role::Closed, 24_120, 5000)
}

/// What `stack`, set up as [`peer_host`], does wrong in the case `name`. `None`:
/// no such case.
#[must_use]
pub fn problems(name: &str, stack: Box<dyn Stack>) -> Option<Vec<String>> {
    let case = CASES.iter().find(|case| case.0 == name)?;
    Some(walk(case.1, &mut target(stack)).1)
}

/// Every case on Fictionet, and on Linux when `vm` is given.
#[must_use]
pub fn run(options: &Options, vm: Option<&VmConfig>) -> Vec<Cell> {
    let wanted: Vec<_> = (CASES.iter())
        .filter(|(name, _)| options.only.as_ref().is_none_or(|o| name.contains(&**o)))
        .collect();
    let mut cells = Vec::new();
    if wanted.is_empty() {
        return cells;
    }
    let mut ask = |case: &(&'static str, &[Step]), target: &mut dyn Target, pairing| {
        let (lines, problems) = walk(case.1, target);
        let events = target.take_events();
        cells.push(probe::cell(
            case.0, pairing, lines, problems, events, options,
        ));
    };
    let mut failed = None;
    if let Some(config) = vm {
        let mut config = config.clone();
        config.dir = config.dir.join("extension-headers");
        match Vm::boot(&config) {
            Ok(mut vm) => {
                let _ = vm.run(
                    "sysctl key=net/ipv6/icmp/ratelimit value=0",
                    Duration::from_secs(5),
                );
                for case in &wanted {
                    vm.flush_frames();
                    ask(case, &mut LinuxTarget::new(&mut vm), Pairing::Linux);
                }
            }
            Err(e) => failed = Some(boot_failure(Pairing::Linux, &e.to_string())),
        }
    }
    if options.sim || vm.is_some() {
        for case in &wanted {
            let pairing = Pairing::OursSmol;
            let config = peer_host(options.seed + 700);
            let stack = pairing.subject().make(&config, &options.turns);
            ask(case, &mut target(stack), pairing);
        }
    }
    cells.extend(failed);
    cells
}
