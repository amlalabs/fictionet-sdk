//! Which route a host takes of several that lead to an address, and which of
//! its IPv6 addresses it sends from.
//!
//! The host has three routers on its link and routes of different lengths
//! through them. It sends one datagram to each address. The Ethernet address
//! the datagram goes to names the station it was given to, and its IP header
//! names the address it is from. The routes and the addresses are the same on
//! Fictionet and on Linux.
//!
//! What is on the link of an IPv4 host RFC 1122 says with MUST, and a host that
//! does otherwise fails. Linux does: it prefers a longer route to the link. The
//! other rules have no such word, and there Fictionet has to do what Linux
//! does. Where Linux does not do what RFC 4861 describes, a note says so.

use std::net::{IpAddr, Ipv6Addr, SocketAddr};
use std::time::Duration;

use fictionet_difftest_guest::GUEST_V6;

use crate::link::Direction;
use crate::monitor::Violation;
use crate::next_hops::{A, B, C, answer, near};
use crate::probe::{self, LinuxTarget, Role, SimTarget, Target};
use crate::scenarios::peer_host;
use crate::stack::{HostConfig, Stack, Way};
use crate::suite::{Cell, Options, Pairing, boot_failure};
use crate::vm::{Vm, VmConfig};
use crate::wire::{self, Ip, Packet, Transport};

const PORT: u16 = 24_110;
/// The prefix length of each of the host's IPv6 addresses.
const ON_LINK: u8 = 64;

/// The host's IPv6 addresses beside the guest's own: two global ones, and a
/// link-local one.
const FIRST: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 1, 0, 0, 0, 0, 2);
const SECOND: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 2, 0, 0, 0, 0, 2);
const LINK_LOCAL: Ipv6Addr = Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, 2);

/// The routes, neither longest nor shortest first: the net, its length, the
/// router.
const ROUTES: &[(&str, u8, u8)] = &[
    ("192.0.2.0", 24, B),
    ("0.0.0.0", 0, A),
    ("192.0.2.200", 32, A),
    ("192.0.2.128", 25, C),
    ("10.0.0.128", 25, B),
    ("2001:db8:8::", 48, B),
    ("::", 0, A),
    ("2001:db8:8:1::c8", 128, A),
    ("2001:db8:8:1::", 64, C),
    ("2001:db8:8:1:8000::", 65, B),
    ("2001:db8:1:0:8000::", 65, B),
];

/// What a datagram has to show.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Want {
    /// The last octet of the address of the station it is given to.
    Station(u8),
    /// The same, as RFC 4861 describes it; Linux does otherwise.
    Described(u8),
    /// One of these is its source.
    From(&'static [Ipv6Addr]),
    /// Its source is link-local.
    FromLinkLocal,
}

/// A destination, what it shows, and the rule.
type Step = (&'static str, Want, &'static str);

const LONGEST: &str = "RFC 1812 5.2.4.3, longest match";
const ON_LINK_V4: &str = "RFC 1122 3.3.1.1 Must";
const ON_LINK_V6: &str = "RFC 4861 5.2";
const SCOPE: &str = "RFC 6724 5, rule 2";
const LABEL: &str = "RFC 6724 5, rule 6";
const PREFIX: &str = "RFC 6724 5, rule 8";

use Want::{Described, From, FromLinkLocal, Station};

const CASES: &[(&str, &[Step])] = &[
    (
        "route-prefix",
        &[
            ("198.51.100.7", Station(A), LONGEST),
            ("192.0.2.9", Station(B), LONGEST),
            ("192.0.2.130", Station(C), LONGEST),
            ("192.0.2.200", Station(A), LONGEST),
            ("10.0.0.77", Station(77), ON_LINK_V4),
            // On the link, with a longer route that leads to it as well: the
            // RFC's algorithm asks for the link first. Linux takes the longer
            // route and fails here; Fictionet keeps to the RFC
            // (rfc/ip/DEVIATIONS.md, "An address on the link is reached
            // directly, whatever routes there are").
            ("10.0.0.177", Station(177), ON_LINK_V4),
        ],
    ),
    (
        "route-prefix-v6",
        &[
            ("2001:db8:9::7", Station(A), LONGEST),
            ("2001:db8:8:2::9", Station(B), LONGEST),
            ("2001:db8:8:1::82", Station(C), LONGEST),
            ("2001:db8:8:1:8000::82", Station(B), LONGEST),
            ("2001:db8:8:1::c8", Station(A), LONGEST),
            ("2001:db8:1::4d", Station(77), ON_LINK_V6),
            ("2001:db8:1:0:8000::b1", Described(177), ON_LINK_V6),
        ],
    ),
    (
        "source-address-v6",
        &[
            ("fe80::4d", FromLinkLocal, SCOPE),
            ("ff02::4d", FromLinkLocal, SCOPE),
            // The unique local address has more bits in common with these two.
            ("ff05::4d", From(&[FIRST, SECOND]), LABEL),
            ("ff0e::4d", From(&[FIRST, SECOND]), LABEL),
            ("fd12::1", From(&[Ipv6Addr::from_octets(GUEST_V6)]), LABEL),
            ("2001:db8:1::4d", From(&[FIRST]), PREFIX),
            ("2001:db8:0:1::1", From(&[FIRST]), PREFIX),
            ("2001:db8:3::1", From(&[SECOND]), PREFIX),
            // Teredo has a label that no address of the host has.
            ("2001:0:1::1", From(&[FIRST, SECOND]), PREFIX),
        ],
    ),
];

fn address(text: &str) -> IpAddr {
    text.parse().expect("an address")
}

/// How the host is set up.
#[must_use]
pub fn host(seed: u64) -> HostConfig {
    let mut config = peer_host(seed);
    let more = [FIRST, SECOND, LINK_LOCAL];
    (config.addresses).extend(more.map(|ip| (IpAddr::V6(ip), ON_LINK)));
    config
}

/// The routes of one family.
fn ways(v6: bool) -> Vec<Way> {
    (ROUTES.iter())
        .map(|&(to, prefix, router)| Way {
            to: address(to),
            prefix,
            via: near(v6, router),
        })
        .filter(|way| way.to.is_ipv6() == v6)
        .collect()
}

/// The first datagram `target` sends to `to`: the last octet of the Ethernet
/// address it goes to, and its IP packet. Every neighbor it asks for answers.
fn sent(target: &mut dyn Target, to: IpAddr) -> Option<(u8, Ip)> {
    target.say(SocketAddr::new(to, 5000));
    for _ in 0..30 {
        for frame in target.frames(10) {
            if let Some(answer) = answer(&frame, |ip| {
                Some([A, B, C].map(|r| near(true, r)).contains(&ip))
            }) {
                target.send(answer);
            }
            if let Some(Packet::Ip(ip)) = wire::parse(&frame).map(|f| f.packet)
                && ip.dst == to
                && matches!(ip.transport, Transport::Udp { .. })
            {
                return Some((frame[5], ip));
            }
        }
    }
    None
}

/// The lines, the problems and the notes of `steps`.
fn walk(steps: &[Step], target: &mut dyn Target) -> [Vec<String>; 3] {
    // Its IPv6 addresses are under their duplicate test at first.
    let _ = target.frames(2000);
    let [mut lines, mut problems, mut notes] = [const { Vec::new() }; 3];
    for &(to, want, rule) in steps {
        let Some((station, ip)) = sent(target, address(to)) else {
            problems.push(format!("to {to}: nothing went"));
            continue;
        };
        let line = format!("to {to}: to station {station} from {}", ip.src);
        let is_right = match want {
            Station(wanted) | Described(wanted) => station == wanted,
            From(wanted) => wanted.iter().any(|a| ip.src == IpAddr::V6(*a)),
            FromLinkLocal => matches!(ip.src, IpAddr::V6(a) if a.is_unicast_link_local()),
        };
        if !is_right {
            let line = format!("{line}, not {want:?} ({rule})");
            if matches!(want, Described(_)) {
                notes.push(line);
            } else {
                problems.push(line);
            }
        }
        lines.push(line);
    }
    [lines, problems, notes]
}

fn target(mut stack: Box<dyn Stack>, steps: &[Step]) -> SimTarget {
    let v6 = address(steps[0].0).is_ipv6();
    stack.set_routes(&ways(v6));
    SimTarget::new(stack, Role::UdpEcho { v6 }, PORT, 5000)
}

fn run_case(
    &(name, steps): &(&'static str, &[Step]),
    target: &mut dyn Target,
    pairing: Pairing,
    options: &Options,
) -> Cell {
    let [lines, problems, notes] = walk(steps, target);
    let note = |what| Violation::new("route-choice", Direction::Out, 0, what);
    Cell {
        violations: notes.into_iter().map(note).collect(),
        ..probe::cell(
            name,
            pairing,
            lines,
            problems,
            target.take_events(),
            options,
        )
    }
}

/// What `stack`, set up as [`host`], did wrong in the case `name`. `None`: no
/// such case.
#[must_use]
pub fn problems(name: &str, stack: Box<dyn Stack>) -> Option<Vec<String>> {
    let (_, steps) = CASES.iter().find(|case| case.0 == name)?;
    let [_, problems, _] = walk(steps, &mut target(stack, steps));
    Some(problems)
}

/// Gives the guest the host's addresses and routes.
fn set_up(vm: &mut Vm) -> Result<(), String> {
    let addresses =
        [FIRST, SECOND, LINK_LOCAL].map(|ip| format!("address dev=eth0 ip={ip} prefix={ON_LINK}"));
    let routes = (ways(false).into_iter().chain(ways(true))).map(|w| {
        format!(
            "route dev=eth0 to={} prefix={} via={}",
            w.to, w.prefix, w.via
        )
    });
    for command in addresses.into_iter().chain(routes) {
        let answer = vm.run(&command, Duration::from_secs(2));
        if answer.as_deref() != Some("") {
            return Err(format!("{command}: {answer:?}"));
        }
    }
    Ok(())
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
    if let Some(config) = vm {
        let mut config = config.clone();
        config.dir = config.dir.join("route-choice");
        let booted = Vm::boot(&config).map_err(|e| e.to_string());
        match booted.and_then(|mut vm| set_up(&mut vm).map(|()| vm)) {
            Ok(mut vm) => {
                for case in &wanted {
                    vm.flush_frames();
                    let mut target = LinuxTarget::new(&mut vm);
                    cells.push(run_case(case, &mut target, Pairing::Linux, options));
                }
            }
            Err(e) => cells.push(boot_failure(Pairing::Linux, &e)),
        }
    }
    if options.sim || vm.is_some() {
        for case in wanted {
            let pairing = Pairing::OursSmol;
            let config = host(options.seed + 600);
            let stack = pairing.subject().make(&config, &options.turns);
            cells.push(run_case(case, &mut target(stack, case.1), pairing, options));
        }
    }
    cells
}
