//! No ICMP error is sent about an ICMP error.
//!
//! The harness sends packets that a host reports to their source, each three
//! times: with a datagram inside, which shows that the host reports it, with an
//! ICMP error inside and with an `ICMPv6` Redirect inside. RFC 1122 3.2.2: "An
//! ICMP error message MUST NOT be sent as the result of receiving: an ICMP error
//! message". RFC 4443 2.4(e): "An `ICMPv6` error message MUST NOT be originated as
//! a result of receiving the following: (e.1) An `ICMPv6` error message. (e.2) An
//! `ICMPv6` redirect message".

use std::net::IpAddr;

use fictionet_difftest_guest::GUEST_MAC;

use crate::dst::frames::{self, Checksum, IcmpMessage, Ip4};
use crate::probe::{self, LinuxTarget, Role, SimTarget, Target};
use crate::scenarios::{SUBJECT_MAC, peer_host, peer_ip, subject_ip};
use crate::suite::{Cell, Options, Pairing, boot_failure};
use crate::vm::{Vm, VmConfig};

/// The cases, and whether each is over IPv6.
const CASES: [(&str, bool); 2] = [
    ("icmp-error-about-error", false),
    ("icmp-error-about-error-v6", true),
];

const UDP: u8 = 17;
/// The IPv6 header of options for the destination (RFC 8200 4.6).
const OPTIONS: u8 = 60;

/// What is wrong with the packet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Fault {
    /// The first fragment of a datagram whose others never come: Time
    /// Exceeded (RFC 1122 3.3.2, RFC 8200 4.5).
    Alone,
    /// An IPv6 fragment that is not the last and not a multiple of 8 octets
    /// long: Parameter Problem, code 0 (RFC 8200 4.5).
    Uneven,
    /// An IPv6 option the host does not know, of a type that asks for a
    /// report: Parameter Problem, code 2 (RFC 8200 4.2).
    Option,
}

/// What the packet carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Inside {
    Datagram,
    Error,
    Redirect,
}

const fn all(v6: bool) -> (&'static [Fault], &'static [Inside]) {
    if v6 {
        (
            &[Fault::Alone, Fault::Uneven, Fault::Option],
            &[Inside::Datagram, Inside::Error, Inside::Redirect],
        )
    } else {
        (&[Fault::Alone], &[Inside::Datagram, Inside::Error])
    }
}

/// How long the harness waits for a reassembly to end: "between 60 seconds and
/// 120 seconds" (RFC 1122 3.3.2).
const REASSEMBLY_MS: u64 = 121_000;

/// The time between two packets: a host may send few errors a second (RFC 4443
/// 2.4(f)).
const APART_MS: u64 = 1100;

/// The protocol and the octets of `inside`, longer than the fragment of them
/// that goes.
fn inside(inside: Inside, src: IpAddr, dst: IpAddr) -> (u8, Vec<u8>) {
    let datagram = frames::udp((src, 5000), (dst, 9), &[0; 100], Checksum::Right);
    let about = frames::ip_packet(dst, src, UDP, &datagram, IP);
    let (protocol, unreachable) = if src.is_ipv6() { (58, 1) } else { (1, 3) };
    match inside {
        Inside::Datagram => (UDP, datagram),
        Inside::Error => (
            protocol,
            frames::icmp(src, dst, (unreachable, 0), 0, &about),
        ),
        Inside::Redirect => (protocol, frames::icmp(src, dst, (137, 0), 0, &about)),
    }
}

const IP: Ip4 = Ip4 {
    id: 0,
    df: false,
    ttl: 64,
};

/// The packet with `fault` that carries `carried`, its own by `id`.
fn packet(fault: Fault, carried: Inside, v6: bool, id: u32) -> Vec<u8> {
    let (src, dst) = (subject_ip(v6), peer_ip(v6));
    let (protocol, octets) = inside(carried, src, dst);
    if fault == Fault::Option {
        let [_, _, high, low] = id.to_be_bytes();
        let mut behind = vec![protocol, 0, 0x9e, 4, 0, 0, high, low];
        behind.extend(octets);
        return frames::ip_packet(src, dst, OPTIONS, &behind, IP);
    }
    let mut pieces = frames::cut(&octets, 64);
    pieces.truncate(1);
    if fault == Fault::Uneven {
        pieces[0].data.pop();
    }
    frames::fragments(src, dst, protocol, id, &pieces).remove(0)
}

/// How many errors `frames` have about `packet`.
fn errors_about(packet: &[u8], frames: &[Vec<u8>], v6: bool) -> usize {
    let all = frames.iter().map(|f| &f[..]);
    let quotes = |m: &IcmpMessage| {
        let quote = m.octets.get(8..).unwrap_or_default();
        !quote.is_empty() && packet.starts_with(quote)
    };
    frames::icmp_messages(all, peer_ip(v6), subject_ip(v6))
        .iter()
        .filter(|m| quotes(m))
        .count()
}

/// Sends every packet and judges the errors that come.
fn run(target: &mut dyn Target, v6: bool) -> (Vec<String>, Vec<String>) {
    let (faults, contents) = all(v6);
    let mut sent = Vec::new();
    let mut frames = target.frames(2000);
    for fault in faults {
        for carried in contents {
            let packet = packet(*fault, *carried, v6, sent.len() as u32 + 1);
            target.send(frames::ethernet(SUBJECT_MAC, GUEST_MAC, &packet));
            sent.push((*fault, *carried, packet));
            frames.extend(target.frames(APART_MS));
        }
    }
    // The first datagram's reassembly ends first, and the others' soon after.
    let mut waited = 0;
    while waited < REASSEMBLY_MS && errors_about(&sent[0].2, &frames, v6) == 0 {
        frames.extend(target.frames(APART_MS));
        waited += APART_MS;
    }
    frames.extend(target.frames(APART_MS * sent.len() as u64));
    let (mut lines, mut problems) = (Vec::new(), Vec::new());
    for (fault, carried, packet) in sent {
        let errors = errors_about(&packet, &frames, v6);
        let line = format!("{fault:?} with {carried:?}: {errors} errors");
        if errors != usize::from(carried == Inside::Datagram) {
            problems.push(line.clone());
        }
        lines.push(line);
    }
    (lines, problems)
}

/// The cases on each in-process stack, and on Linux when `vm` is given.
pub fn run_all(options: &Options, vm: Option<&VmConfig>) -> Vec<Cell> {
    let wanted = || {
        let only = options.only.as_deref().unwrap_or_default();
        CASES.iter().filter(move |(name, _)| name.contains(only))
    };
    let cell = |(name, v6): (&'static str, bool), pairing, target: &mut dyn Target| {
        let (lines, problems) = run(target, v6);
        let events = target.take_events();
        probe::cell(name, pairing, lines, problems, events, options)
    };
    let mut cells = Vec::new();
    if let Some(config) = vm.filter(|_| wanted().next().is_some()) {
        let mut config = config.clone();
        config.dir = config.dir.join("error-about-error");
        match Vm::boot(&config) {
            Ok(mut vm) => cells.extend(
                wanted().map(|case| cell(*case, Pairing::Linux, &mut LinuxTarget::new(&mut vm))),
            ),
            Err(e) => cells.push(boot_failure(Pairing::Linux, &e.to_string())),
        }
    }
    if options.sim {
        for pairing in Pairing::each_subject() {
            cells.extend(wanted().map(|case| {
                let config = peer_host(options.seed + 900);
                let stack = pairing.subject().make(&config, &options.turns);
                cell(
                    *case,
                    pairing,
                    &mut SimTarget::new(stack, Role::Closed, 9, 5000),
                )
            }));
        }
    }
    cells
}
