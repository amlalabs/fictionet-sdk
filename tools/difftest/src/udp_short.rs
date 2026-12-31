//! A datagram read into a buffer shorter than it.
//!
//! The harness sends `abcdef`, then `next`, to a UDP socket, which reads once
//! into four octets and then into more. Linux cuts the first datagram short
//! and loses the rest, so its second read gives `next`. Fictionet differs on
//! purpose: a call that is refused changes nothing, so its first read gives
//! `Truncated` and the second the whole `abcdef`. Each is checked for its own
//! behavior, and the difference is a note.

use std::net::IpAddr;
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4, GUEST_V6};
use fictionet_net::Error;
use fictionet_net::error::UdpRecvError;
use fictionet_net::socket::udp::UdpOptions;
use fictionet_net::time::Instant as Moment;

use crate::dst::frames::{self, Checksum, Ip4};
use crate::link::Direction;
use crate::monitor::Violation;
use crate::run::parse_report;
use crate::scenarios::SUBJECT_MAC;
use crate::suite::{Cell, Options, Pairing};
use crate::udp_close::{UDP, network};
use crate::vm::Vm;

/// The octets the first read has room for.
const SHORT: usize = 4;

/// The runs: name, the sender's address, the subject's, and the port.
fn cases() -> [(&'static str, IpAddr, IpAddr, u16); 2] {
    [
        (
            "udp-short-buffer",
            IpAddr::from([10, 0, 0, 73]),
            IpAddr::from(GUEST_V4),
            5110,
        ),
        (
            "udp-short-buffer-v6",
            IpAddr::from([0xfd00, 0, 0, 0, 0, 0, 0, 0x73]),
            IpAddr::from(GUEST_V6),
            5111,
        ),
    ]
}

/// What the two reads gave: the octets of the first, zero when it was
/// refused, and of the second.
type Reads = (u64, u64);

/// The frames of the two datagrams.
fn datagrams(from: IpAddr, to: IpAddr, port: u16) -> [Vec<u8>; 2] {
    [&b"abcdef"[..], b"next"].map(|data| {
        let datagram = frames::udp((from, 9), (to, port), data, Checksum::Right);
        let packet = frames::ip_packet(from, to, 17, &datagram, Ip4::default());
        frames::ethernet(SUBJECT_MAC, GUEST_MAC, &packet)
    })
}

fn ours(from: IpAddr, to: IpAddr, port: u16) -> Result<Reads, String> {
    let run = || -> Result<Reads, Error> {
        let (mut net, mut wire, now_ms) = network(GUEST_MAC, to)?;
        let socket = net.bind_udp(port, UDP, UdpOptions::new())?;
        wire.rx.extend(datagrams(from, to, port));
        net.poll(Moment::from_millis(now_ms), &mut wire);
        let mut udp = net.udp_mut(&socket);
        let first = match udp.recv_from(&mut [0; SHORT]) {
            Ok((n, _)) => n as u64,
            Err(UdpRecvError::Truncated) => 0,
            Err(e) => return Err(e.into()),
        };
        Ok((first, udp.recv_from(&mut [0; 64])?.0 as u64))
    };
    run().map_err(|e| e.to_string())
}

fn linux(vm: &mut Vm, from: IpAddr, to: IpAddr, port: u16) -> Result<Reads, String> {
    vm.flush_frames();
    let v6 = if to.is_ipv6() { " v6" } else { "" };
    let command = vm.command(&format!("udp short port={port} size={SHORT}{v6}"));
    let deadline = Instant::now() + Duration::from_secs(8);
    let mut sent = false;
    while Instant::now() < deadline {
        if !sent && vm.ready(command) {
            for frame in datagrams(from, to, port) {
                vm.send_frame(&frame);
            }
            sent = true;
        }
        if let Some(answer) = vm.done(command) {
            let report = parse_report(&answer);
            return if report.err == "none" {
                Ok((report.tx, report.rx))
            } else {
                Err(report.err)
            };
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    Err("the guest did not answer".into())
}

fn cell(name: &str, pairing: Pairing, got: Result<Reads, String>, expected: Reads) -> Cell {
    let mut problems = Vec::new();
    let mut notes = Vec::new();
    match got {
        Ok(reads) if reads == expected => notes.push(Violation::new(
            "short-buffer",
            Direction::Out,
            0,
            format!(
                "the reads gave {} and {} octets; Linux loses what did not fit, Fictionet \
                 refuses the read and keeps the datagram",
                reads.0, reads.1
            ),
        )),
        Ok(reads) => problems.push(format!("the reads gave {reads:?}, not {expected:?}")),
        Err(e) => problems.push(e),
    }
    Cell {
        scenario: name.into(),
        pairing,
        problems,
        violations: notes,
        peer_violations: Vec::new(),
        peer_failure: Vec::new(),
        peer: None,
        unsettled: Vec::new(),
        is_harness_failure: false,
        elapsed_ms: 0,
        trace: Vec::new(),
        states: String::new(),
    }
}

fn wanted(options: &Options, name: &str) -> bool {
    options
        .only
        .as_ref()
        .is_none_or(|o| name.contains(o.as_str()))
}

/// Fictionet's runs, in-process.
#[must_use]
pub fn run_sim(options: &Options) -> Vec<Cell> {
    cases()
        .into_iter()
        .filter(|(name, ..)| wanted(options, name))
        .map(|(name, from, to, port)| cell(name, Pairing::OursOurs, ours(from, to, port), (0, 6)))
        .collect()
}

/// Linux's runs, in the guest `vm`.
pub fn run_linux(options: &Options, vm: &mut Vm) -> Vec<Cell> {
    cases()
        .into_iter()
        .filter(|(name, ..)| wanted(options, name))
        .map(|(name, from, to, port)| cell(name, Pairing::Linux, linux(vm, from, to, port), (4, 4)))
        .collect()
}
