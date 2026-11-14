//! IP: sorting packets by IP version and by the protocol they carry, and
//! reading, checking and building IP headers.
//!
//! The packet helpers read and build IPv4 and IPv6 headers, `Reassembly` joins
//! fragments, and the split functions run tasks on link ends. This is a packet
//! layer, with no `Wire` or `Decode` implementation, application session, or
//! server layer. TCP and UDP are separate modules.
//!
//! Use this module to build a [machine](fictionet::stdlib#what-you-build-with-it),
//! one IP address on the simulated network. A machine's packets arrive on one
//! [`End`], all mixed together. [`split_protocols`] sorts them into
//! four new ends: TCP, UDP, ICMP and everything else. You then hand
//! each one to the code for that protocol. No protocol layer
//! knows about the others, and each sees only its own packets.
//!
//! [`prepare_split_protocols`] builds the same ends without starting
//! a task. Call [`Prepared::start`] when they are ready to forward packets,
//! or drop the driver and ends to discard the preparation.
//!
//! Here a DNS server's machine at `1.1.1.1` gets TCP and UDP on port 53:
//!
//! ```
//! # use fictionet::{Cx, End, Result};
//! # use fictionet::stdlib::network::{ip, tcp, udp};
//! # fn dns(fcx: Cx, dns_side: End) -> Result {
//! let (tcp, udp, icmp, _other) = ip::split_protocols(&fcx, dns_side);
//!
//! let tcp = tcp::endpoint(&fcx, tcp, "1.1.1.1".parse()?);
//! let mut tcp_listener = tcp.listen(53)?;
//!
//! let udp = udp::endpoint(&fcx, udp, "1.1.1.1".parse()?);
//! let mut socket = udp.bind(53)?;
//!
//! // `icmp` is an end that carries ICMP packets: answer pings on it with
//! // icmp::echo_reply, or drop it and the machine stays silent to ping.
//! # drop((tcp_listener, socket, icmp));
//! # Ok(())
//! # }
//! ```
//!
//! Each step in that wiring is an ordinary end carrying IP packets,
//! so you can put your own code between any two of them.
//!
//! Both splits start a background task and return immediately. A packet
//! sent into any of the returned ends goes out unchanged on the
//! end that was split. The task stops when the caller's
//! [region](fictionet::Cx#regions) is cancelled, when the end it splits
//! closes, or when all of the ends it returned have closed.
//!
//! # Reading and building packets
//!
//! This module is also the stdlib's one IP layer: the TCP, UDP and ICMP
//! modules, the router and `Net` all read and build packets with it, so
//! code of your own between two ends can too.
//!
//! - [`Header`] reads an IPv4 or IPv6 header with every length checked.
//!   [`Header::check`] also checks IPv6 extension headers as a host must
//!   (RFC 8200), and [`parameter_problem`] builds the answer to a packet it
//!   refuses. One walker reads the extension headers for every reader, so
//!   they all agree on the upper-layer protocol.
//! - [`checksum`] is the Internet checksum, [`transport_checksum`] adds the
//!   TCP, UDP or ICMPv6 pseudo-header, and [`set_header_checksum`] redoes an
//!   IPv4 header's. [`pseudo_header_sum`] adds only the pseudo-header when
//!   a protocol chooses its own checksum coverage.
//! - [`packet`] and [`packet_with`] put an IP header in front of a payload.
//!   [`hop`] lowers the TTL as a router does.
//!
//! ```
//! use fictionet::stdlib::network::ip::{self, Header, protocol};
//!
//! let (src, dst) = ("10.0.0.2".parse().unwrap(), "10.0.0.1".parse().unwrap());
//! let mut udp = vec![0, 1, 0, 53, 0, 8, 0, 0];
//! let sum = ip::transport_checksum(src, dst, protocol::UDP, &udp);
//! udp[6..8].copy_from_slice(&sum.to_be_bytes());
//! let packet = ip::packet(src, dst, protocol::UDP, &udp);
//!
//! let header = Header::parse(&packet).unwrap();
//! assert_eq!((header.src, header.protocol), (src, protocol::UDP));
//! assert!(ip::udp_checksum_ok(src, dst, header.payload(&packet)));
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::ops::Range;
use std::task::Poll;

use fictionet::stdlib::layer::{Admit, Chunk, Driver, PacketCommand, PacketEvent};
use fictionet::stdlib::network::Transport;
use fictionet::stdlib::network::icmp;
use fictionet::stdlib::network::packet::{IpLayer, Sort};
use fictionet::time::{Duration, Instant};
use fictionet::{Cx, End, Packet};

/// Typed IPv4 options and their standards-level wire codec.
pub use smoltcp::wire::{
    Ipv4Option, Ipv4Options, Ipv4OptionsError, Ipv4Timestamp, encode_ipv4_options,
};

/// IPv4 header options selected by a listener for its SYN-ACK.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ipv4Reply {
    /// Options in wire order. Packet emission adds zero padding.
    pub options: Vec<Ipv4Option>,
    /// First source-route hop, when different from the peer. This changes only
    /// the IPv4 destination; the TCP pseudoheader still identifies the peer.
    pub destination: Option<Ipv4Addr>,
}

/// Read a complete IPv4 packet's options, preserving unknown and malformed
/// options. This validates header lengths and version, but not the checksum.
pub fn ipv4_options(packet: &[u8]) -> Result<Vec<Ipv4Option>, Ipv4OptionsError> {
    smoltcp::wire::Ipv4Packet::new_unchecked(packet)
        .options_iter()
        .map(Iterator::collect)
}

pub(crate) const RESERVED_RANGES: [super::route::Prefix; 8] = [
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(198, 18, 0, 0)),
        len: 15,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(192, 0, 2, 0)),
        len: 24,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(198, 51, 100, 0)),
        len: 24,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(203, 0, 113, 0)),
        len: 24,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(100, 64, 0, 0)),
        len: 10,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(240, 0, 0, 0)),
        len: 4,
    },
    super::route::Prefix {
        addr: IpAddr::V6(Ipv6Addr::new(0x2001, 2, 0, 0, 0, 0, 0, 0)),
        len: 48,
    },
    super::route::Prefix {
        addr: IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 0)),
        len: 32,
    },
];

const fn block4(a: u8, b: u8, c: u8, d: u8, len: u8) -> super::route::Prefix {
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(a, b, c, d)),
        len,
    }
}

const fn block6(segments: [u16; 8], len: u8) -> super::route::Prefix {
    let [a, b, c, d, e, f, g, h] = segments;
    super::route::Prefix {
        addr: IpAddr::V6(Ipv6Addr::new(a, b, c, d, e, f, g, h)),
        len,
    }
}

/// The IANA IPv4 and IPv6 Special-Purpose Address Registries (RFC 6890),
/// read on 2026-11-01: each block and whether its addresses are globally
/// reachable. The most specific block holding an address decides. Blocks
/// the registry gives no answer for (Teredo, 6to4, and the deprecated
/// 6to4 relay and ORCHID blocks) count as not reachable.
pub(crate) const SPECIAL_PURPOSE: [(super::route::Prefix, bool); 50] = [
    (block4(0, 0, 0, 0, 8), false),
    (block4(10, 0, 0, 0, 8), false),
    (block4(100, 64, 0, 0, 10), false),
    (block4(127, 0, 0, 0, 8), false),
    (block4(169, 254, 0, 0, 16), false),
    (block4(172, 16, 0, 0, 12), false),
    (block4(192, 0, 0, 0, 24), false),
    (block4(192, 0, 0, 9, 32), true),
    (block4(192, 0, 0, 10, 32), true),
    (block4(192, 0, 2, 0, 24), false),
    (block4(192, 31, 196, 0, 24), true),
    (block4(192, 52, 193, 0, 24), true),
    (block4(192, 88, 99, 0, 24), false),
    (block4(192, 168, 0, 0, 16), false),
    (block4(192, 175, 48, 0, 24), true),
    (block4(198, 18, 0, 0, 15), false),
    (block4(198, 51, 100, 0, 24), false),
    (block4(203, 0, 113, 0, 24), false),
    (block4(240, 0, 0, 0, 4), false),
    (block4(255, 255, 255, 255, 32), false),
    (block6([0, 0, 0, 0, 0, 0, 0, 1], 128), false),
    (block6([0, 0, 0, 0, 0, 0, 0, 0], 128), false),
    (block6([0, 0, 0, 0, 0, 0xffff, 0, 0], 96), false),
    (block6([0x64, 0xff9b, 0, 0, 0, 0, 0, 0], 96), true),
    (block6([0x64, 0xff9b, 1, 0, 0, 0, 0, 0], 48), false),
    (block6([0x100, 0, 0, 0, 0, 0, 0, 0], 64), false),
    (block6([0x100, 0, 0, 1, 0, 0, 0, 0], 64), false),
    (block6([0x2001, 0, 0, 0, 0, 0, 0, 0], 23), false),
    (block6([0x2001, 0, 0, 0, 0, 0, 0, 0], 32), false),
    (block6([0x2001, 1, 0, 0, 0, 0, 0, 1], 128), true),
    (block6([0x2001, 1, 0, 0, 0, 0, 0, 2], 128), true),
    (block6([0x2001, 1, 0, 0, 0, 0, 0, 3], 128), true),
    (block6([0x2001, 2, 0, 0, 0, 0, 0, 0], 48), false),
    (block6([0x2001, 3, 0, 0, 0, 0, 0, 0], 32), true),
    (block6([0x2001, 4, 0x112, 0, 0, 0, 0, 0], 48), true),
    (block6([0x2001, 0x10, 0, 0, 0, 0, 0, 0], 28), false),
    (block6([0x2001, 0x20, 0, 0, 0, 0, 0, 0], 28), true),
    (block6([0x2001, 0x30, 0, 0, 0, 0, 0, 0], 28), true),
    (block6([0x2001, 0xdb8, 0, 0, 0, 0, 0, 0], 32), false),
    (block6([0x2002, 0, 0, 0, 0, 0, 0, 0], 16), false),
    (block6([0x2620, 0x4f, 0x8000, 0, 0, 0, 0, 0], 48), true),
    (block6([0x3fff, 0, 0, 0, 0, 0, 0, 0], 20), false),
    (block6([0x5f00, 0, 0, 0, 0, 0, 0, 0], 16), false),
    (block6([0xfc00, 0, 0, 0, 0, 0, 0, 0], 7), false),
    (block6([0xfe80, 0, 0, 0, 0, 0, 0, 0], 10), false),
    // Not in the registries, and no host's unicast address: multicast
    // (RFC 5771, RFC 4291 §2.7) and the rest of the IPv6 space outside
    // global unicast (RFC 4291 §2.4).
    (block4(224, 0, 0, 0, 4), false),
    (block6([0xff00, 0, 0, 0, 0, 0, 0, 0], 8), false),
    (block6([0, 0, 0, 0, 0, 0, 0, 0], 3), false),
    (block6([0x4000, 0, 0, 0, 0, 0, 0, 0], 2), false),
    (block6([0x8000, 0, 0, 0, 0, 0, 0, 0], 1), false),
];

/// Whether an address is in benchmarking, documentation, shared address
/// space or IPv4 future-use space, including IPv6 benchmarking and
/// documentation ranges. These ranges are excluded even on a guest's LAN.
/// Private, loopback, link-local and unique local addresses are allowed.
/// IPv4-mapped addresses use IPv4 rules.
pub fn reserved_address(address: IpAddr) -> bool {
    let address = unmapped(address);
    RESERVED_RANGES.iter().any(|range| range.contains(address))
}

/// Whether an address is one no host on the public internet can have, by
/// the IANA special-purpose registries (RFC 6890): the most specific block
/// holding it is not globally reachable. That takes in the ranges of
/// [`reserved_address`], private, loopback, link-local and unique local
/// space, multicast, and IPv6 outside global unicast. IPv4-mapped
/// addresses use IPv4 rules, and so do addresses under the NAT64
/// Well-Known Prefix, 64:ff9b::/96, which never stands for a non-global
/// IPv4 address (RFC 6052 §3.1).
pub fn non_public_address(address: IpAddr) -> bool {
    let address = match unmapped(address) {
        IpAddr::V6(a) if a.segments()[..6] == [0x64, 0xff9b, 0, 0, 0, 0] => {
            IpAddr::V4(Ipv4Addr::from_bits(a.to_bits() as u32))
        }
        address => address,
    };
    SPECIAL_PURPOSE
        .iter()
        .filter(|(block, _)| block.contains(address))
        .max_by_key(|(block, _)| block.len)
        .is_some_and(|(_, reachable)| !reachable)
}

fn unmapped(address: IpAddr) -> IpAddr {
    match address {
        IpAddr::V6(a) => a.to_ipv4_mapped().map(IpAddr::V4).unwrap_or(address),
        _ => address,
    }
}

/// Each end a split returns holds at most this many bytes of packets
/// each way, counting 64 bytes more for each packet; past that, packets
/// are dropped. A world that keeps an end it never reads, such as
/// the "everything else" one, would otherwise keep every such packet the
/// agent sends.
const QUEUE: usize = 4 << 20;

fn capped() -> (End, End) {
    fictionet::pair_with_limit(QUEUE)
}

/// Splits an end's packets by IP version.
///
/// Starts a background task and returns immediately with three new
/// ends:
///
/// 1. IPv4 packets (version field 4),
/// 2. IPv6 packets (version field 6),
/// 3. everything else: any packet the first two did not take, such as an
///    empty packet or one with another version number.
///
/// A packet sent into any of the three goes out on `inner`. The task stops
/// as the [module docs](self) say. Each of the three holds at most 4 MiB of
/// packets each way that its other end has not read yet, counting 64
/// bytes more for each packet. Past that, packets are dropped, as on a
/// congested link.
#[track_caller]
pub fn split_versions(fcx: &Cx, inner: impl Into<End>) -> (End, End, End) {
    let (v4, v4_mine) = capped();
    let (v6, v6_mine) = capped();
    let (other, other_mine) = capped();
    Prepared {
        step: Split::new(fcx, vec![inner.into(), v4_mine, v6_mine, other_mine], false),
    }
    .start(fcx);
    (v4, v6, other)
}

/// A packet split owns its ends and drives its IP layer in one step.
struct Split {
    setup: Option<(Cx, Vec<End>)>,
    ends: Vec<Option<fictionet::world::LinkEnd>>,
    cursor: usize,
    ip: Option<Driver<IpLayer>>,
    pending: Option<(usize, Packet, fictionet::world::Charge)>,
    ask: Option<fictionet::world::AskId>,
}

impl Split {
    fn new(fcx: &Cx, ends: Vec<End>, protocols: bool) -> Self {
        let ip = protocols.then(|| {
            let mut driver = Driver::new(
                IpLayer::host(),
                fcx.stream(fictionet::Label::Named("ip")),
                fcx.unlimited_budget(),
                fcx.now(),
            );
            driver.keep_observations(0);
            driver
        });
        Self {
            setup: Some((fcx.clone(), ends)),
            ends: Vec::new(),
            cursor: 0,
            ip,
            pending: None,
            ask: None,
        }
    }

    fn drain(
        &mut self,
        env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>,
    ) -> fictionet::Result {
        let Some(ip) = &mut self.ip else {
            return Ok(());
        };
        ip.set_now(env.now());
        ip.run(env.room())
            .map_err(|error| fictionet::Error::boxed(Box::new(error)))?;
        let ends = &self.ends;
        ip.send_below_with(env, |env, command| {
            if let PacketCommand::Send(packet) = command
                && let Some(end) = ends[0]
            {
                let _ = env.send(end, packet);
            }
            Admit::Taken
        });
        while let Some(event) = ip.with_layer(env.room(), |layer, env| {
            fictionet::stdlib::layer::Layer::take_event(layer, env)
        }) {
            if let PacketEvent::Packet(packet) = event {
                let index = match packet.sort() {
                    Sort::Transport(Transport::Tcp) => 1,
                    Sort::Transport(Transport::Udp) => 2,
                    Sort::Icmp => 3,
                    Sort::Other(_) => 4,
                };
                if let Some(end) = ends[index] {
                    let _ = env.send(end, packet.into_packet());
                }
            }
        }
        Ok(())
    }
}

impl fictionet::world::Step<fictionet::AsyncState, fictionet::RunProc> for Split {
    type Output = fictionet::Result;

    fn step(
        &mut self,
        env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>,
    ) -> Poll<Self::Output> {
        if let Some((cx, ends)) = self.setup.take() {
            for end in ends {
                let Poll::Ready(end) = end.into_link(&cx).step(env) else {
                    unreachable!("an end transfers immediately");
                };
                env.take(end);
                self.ends.push(Some(end));
            }
        }
        if let Some(ip) = &mut self.ip {
            let ask = *self.ask.get_or_insert_with(|| env.ask());
            let _ = env.ask_again(ask);
            ip.set_waker(&fictionet::Waking::answering(env.state(), ask));
        }
        if let Err(error) = self.drain(env) {
            return Poll::Ready(Err(error));
        }
        for _ in 0..fictionet::world::TURN {
            if self.pending.is_none() {
                for _ in 0..self.ends.len() {
                    let index = self.cursor;
                    self.cursor = (index + 1) % self.ends.len();
                    let Some(end) = self.ends[index] else {
                        continue;
                    };
                    match env.recv_paid(end) {
                        Ok(Some((packet, charge))) => {
                            self.pending = Some((index, packet, charge));
                            break;
                        }
                        Ok(None) => {}
                        Err(_) => {
                            env.close(end);
                            self.ends[index] = None;
                            if index == 0 || self.ends[1..].iter().all(Option::is_none) {
                                return Poll::Ready(Ok(()));
                            }
                        }
                    }
                }
            }
            let Some((from, packet, charge)) = self.pending.take() else {
                if let Some(at) = self.ip.as_ref().and_then(Driver::deadline) {
                    let _ = env.wake_at(at);
                }
                return Poll::Pending;
            };
            if let Some(ip) = &mut self.ip {
                let refusals = ip.refusals();
                let admitted = if from == 0 {
                    ip.deliver(env.room(), PacketEvent::Packet(packet))
                        .map(|admit| {
                            admit.map(|event| {
                                let PacketEvent::Packet(packet) = event else {
                                    unreachable!("the offered event is a packet");
                                };
                                packet
                            })
                        })
                } else {
                    ip.command(env.room(), PacketCommand::Send(packet))
                        .map(|admit| {
                            admit.map(|command| {
                                let PacketCommand::Send(packet) = command else {
                                    unreachable!("the offered command is a packet");
                                };
                                packet
                            })
                        })
                };
                match admitted {
                    Ok(Admit::Taken | Admit::Closed(_)) => env.release(charge),
                    Ok(Admit::Blocked(packet) | Admit::Partial(packet)) => {
                        self.pending = Some((from, packet, charge));
                        ip.wake_when_freed(refusals);
                        if let Some(at) = ip.deadline() {
                            let _ = env.wake_at(at);
                        }
                        return Poll::Pending;
                    }
                    Err(never) => match never {},
                }
                if let Err(error) = self.drain(env) {
                    return Poll::Ready(Err(error));
                }
            } else {
                let to = if from == 0 {
                    match version(&packet) {
                        Some(4) => 1,
                        Some(6) => 2,
                        _ => 3,
                    }
                } else {
                    0
                };
                if let Some(end) = self.ends[to] {
                    let _ = env.send(end, packet);
                }
                env.release(charge);
            }
        }
        env.again();
        Poll::Pending
    }

    fn cancel(
        mut self,
        env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>,
    ) {
        if let Some((_, _, charge)) = self.pending.take() {
            env.release(charge);
        }
        if let Some(ask) = self.ask.take() {
            env.forget(ask);
        }
    }
}

/// Splits an end's packets by the protocol they carry.
///
/// Starts a background task and returns immediately with four new
/// ends:
///
/// 1. TCP packets (protocol 6),
/// 2. UDP packets (protocol 17),
/// 3. ICMP packets (protocol 1 in IPv4, 58 in IPv6),
/// 4. everything else.
///
/// Works on IPv4 and IPv6 packets.
///
/// **IPv6 extension headers are checked and taken out.** Each packet's
/// Hop-by-Hop Options, Routing and Destination Options headers are checked
/// as RFC 8200 asks of the packet's destination. A packet that passes
/// leaves with them taken out, so the upper-layer header follows the IPv6
/// header and the protocol layers never see them. A packet that fails is
/// dropped. Where RFC 8200 asks for it, it is also answered with ICMPv6
/// "parameter problem", sent back out on `inner`: for a Routing header with
/// segments left (a machine here forwards no source-routed packets), for
/// Hop-by-Hop Options anywhere but first, and for an unknown option whose
/// type says to answer. An unknown option whose type says to discard the
/// packet drops it with no answer. Pad1, PadN and unknown options whose
/// type says to skip them are ignored. An Authentication header is taken
/// out unchecked, since nothing here runs IPsec. The headers in front of
/// every fragment are checked as it arrives, and a first fragment must hold
/// the whole chain and the upper-layer header (RFC 7112), or it is answered
/// with "parameter problem" code 3.
///
/// **ICMP errors go with the packet they are about.** An ICMP error, such as
/// "packet too big" or "port unreachable", carries the start of the packet
/// that caused it. An error about a TCP packet goes to the TCP end, and one
/// about a UDP packet to the UDP end, so code that reads the TCP end sees
/// the errors about its own connections without reading the ICMP
/// end. [`tcp::endpoint`](fictionet::stdlib::network::tcp::endpoint) uses ICMPv4
/// destination-unreachable errors that quote a pending connect's current SYN,
/// except code 4 (fragmentation needed). It drops other ICMP errors.
/// [`udp::endpoint`](fictionet::stdlib::network::udp::endpoint) drops all of them.
/// Pings and other ICMP messages go to the ICMP end.
///
/// **Fragments are put back together first.** A fragmented packet only
/// names its protocol in the first fragment, so fragments are reassembled
/// before they are sorted. Fragments that never complete are dropped after
/// a timeout, as a kernel does.
///
/// A packet sent into any of the four goes out on `inner`. The task stops
/// as the [module docs](self) say. Each of the four holds at most 4 MiB of
/// packets each way that its other end has not read yet, counting 64
/// bytes more for each packet. Past that, packets are dropped, as on a
/// congested link.
///
/// Reassembly follows RFC 791 and RFC 8200. Fragments of one packet are
/// matched by source, destination, identification and, for IPv4, protocol.
/// A packet whose fragments overlap is dropped whole (RFC 5722), and so is
/// one whose fragments disagree on its length. An exact copy of a fragment
/// that is already waiting is ignored, but a fragment at the same place
/// with other bytes is an overlap. A copy whose "more fragments" flag
/// differs is not a copy. Once a packet is dropped this way, its later
/// fragments are dropped too, so they cannot start it again: until the
/// time it would have waited is up, or until the 4 MiB cap below pushes it
/// out as the oldest. Unfinished
/// packets are dropped 30 seconds (IPv4) or 60 seconds (IPv6) after their
/// first fragment arrived. At most 4 MiB of fragments wait at any one time,
/// counting a little bookkeeping for each fragment, so many tiny fragments
/// count for more than their bytes. Past that, the oldest unfinished packet
/// is dropped. Each fragment costs the same small amount of work, however
/// many are waiting.
#[track_caller]
pub fn split_protocols(fcx: &Cx, inner: impl Into<End>) -> (End, End, End, End) {
    let (ends, task) = prepare_split_protocols(fcx, inner);
    task.start(fcx);
    ends
}

/// A protocol split's driver, ready to start with its task name.
/// Dropping it discards the driver without starting a task.
pub struct Prepared {
    step: Split,
}

impl Prepared {
    /// Starts forwarding in the context used to prepare the split.
    #[track_caller]
    pub fn start(self, fcx: &Cx) {
        fcx.spawn_step(move |_| self.step);
    }
}

/// Builds the ends and driver of [`split_protocols`] without starting
/// a task. Call [`Prepared::start`] with `fcx` to start forwarding, or drop
/// the driver and ends to discard the preparation.
pub fn prepare_split_protocols(
    fcx: &Cx,
    inner: impl Into<End>,
) -> ((End, End, End, End), Prepared) {
    let inner = inner.into();
    let (tcp, tcp_mine) = capped();
    let (udp, udp_mine) = capped();
    let (icmp, icmp_mine) = capped();
    let (other, other_mine) = capped();
    let step = Split::new(
        fcx,
        vec![inner, tcp_mine, udp_mine, icmp_mine, other_mine],
        true,
    );
    ((tcp, udp, icmp, other), Prepared { step })
}

/// How long an unfinished IPv4 packet waits for its fragments, as Linux's
/// `ipfrag_time`.
const V4_TIMEOUT: Duration = Duration::from_secs(30);
/// How long an unfinished IPv6 packet waits (RFC 8200, section 4.5).
const V6_TIMEOUT: Duration = Duration::from_secs(60);
/// At most this many bytes of fragments wait at any one time, counting
/// [`PIECE_COST`], [`PARTIAL_COST`] and [`EXPIRED_COST`] for the
/// bookkeeping.
const MAX_WAITING: usize = 4 << 20;
/// What one waiting fragment costs beyond its data: its share of its
/// packet's `BTreeMap` of pieces ([`tree_entry`]). Counted so that a flood
/// of tiny fragments hits the cap as soon as large ones would.
const PIECE_COST: usize = 96;
/// What one unfinished packet costs beyond its fragments: its share of the
/// map of packets and of the deadlines, and the first two nodes of its
/// map of pieces ([`tree_root`]).
const PARTIAL_COST: usize = 1536;
/// What a first fragment kept for its answer costs beyond its bytes: its
/// share of the map that keeps them.
const EXPIRED_COST: usize = 384;

// Each cost covers what it counts, at most. A kept first fragment counts
// its bytes as it came, the fragment header included: never more than its
// packet counted, the fragment's data, PIECE_COST and PARTIAL_COST.
const _: () = {
    assert!(PIECE_COST >= tree_entry(size_of::<(usize, Vec<u8>)>()));
    assert!(
        PARTIAL_COST
            >= tree_entry(size_of::<(Key, Partial)>())
                + tree_entry(size_of::<(Instant, Key)>())
                + tree_root(size_of::<(usize, Vec<u8>)>())
    );
    assert!(EXPIRED_COST >= tree_entry(size_of::<((Instant, Key), First)>()));
    assert!(EXPIRED_COST + 8 <= PARTIAL_COST + PIECE_COST);
};

/// The most bytes a node of std's `BTreeMap` with entries of `kv` bytes
/// takes: a parent pointer, two `u16`s and room for eleven entries (its
/// `CAPACITY`), padded.
const fn tree_leaf(kv: usize) -> usize {
    16 + 11 * kv
}

/// The same for an inner node, with its twelve edges.
const fn tree_inner(kv: usize) -> usize {
    tree_leaf(kv) + 12 * size_of::<usize>()
}

/// What a `BTreeMap` takes besides its entries' shares: a leaf and an
/// inner node. A tree of up to eleven entries is one leaf; past that the
/// root is an inner node.
const fn tree_root(kv: usize) -> usize {
    tree_leaf(kv) + tree_inner(kv)
}

/// Each entry's share of the rest of a `BTreeMap`, rounded up. Every node
/// but the root holds at least five entries (`MIN_LEN`), so a tree of `n`
/// entries has at most `n / 5` leaves, and every inner node but the root
/// at least six children, so at most `(n / 5 + 3) / 5` inner nodes: at
/// most `tree_root(kv)` and `n` times this in all.
const fn tree_entry(kv: usize) -> usize {
    tree_leaf(kv) / 5 + tree_inner(kv) / 25 + 2
}

/// Which packet a fragment belongs to.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Key {
    V4 {
        src: Ipv4Addr,
        dst: Ipv4Addr,
        id: u16,
        proto: u8,
    },
    V6 {
        src: Ipv6Addr,
        dst: Ipv6Addr,
        id: u32,
    },
}

/// One packet being put back together, or dropped.
struct Partial {
    /// The packet was dropped for a bad fragment ([`Reassembly::kill`]).
    /// It stays, with no fragments, until it expires, so that its later
    /// fragments are dropped too.
    dead: bool,
    /// From the first fragment: the headers that go in front of the data.
    /// For IPv6, the "next header" byte that named the fragment header
    /// already names what the fragment header named.
    header: Option<Vec<u8>>,
    /// From an IPv6 first fragment, with `header`: where the "next header"
    /// byte that named the fragment header is, and the fragment header, so
    /// that the first fragment can be quoted as it came
    /// ([`Reassembly::take_expired`]).
    frag6: Option<(usize, [u8; 8])>,
    /// Data by offset. Never overlapping.
    pieces: BTreeMap<usize, Vec<u8>>,
    /// The length of the data, once the last fragment has arrived.
    total: Option<usize>,
    /// Data bytes in `pieces`. Pieces never overlap and never pass
    /// `total`, so the packet is whole when this reaches `total`.
    have: usize,
    /// Bytes counted against [`MAX_WAITING`] for this packet.
    size: usize,
    expires: Instant,
}

/// Fragment reassembly, for the [`IpLayer`] that [`split_protocols`] runs on
/// and for each sandbox's filter in
/// [`net::Net`](fictionet::stdlib::world::net::Net).
///
/// Every step costs at most a logarithm of the number of unfinished
/// packets, since the agent decides how many there are. At most 4 MiB of
/// fragments wait at once; past that, the packets that expire soonest are
/// dropped. IPv4 packets wait at most 30 seconds, IPv6 packets 60.
///
/// A packet whose time runs out after its first fragment came is answered
/// with ICMP Time Exceeded, code 1 (RFC 1122 section 3.3.2; RFC 8200
/// section 4.5 for IPv6): its first fragment, as it came, waits in
/// [`take_expired`](Reassembly::take_expired) for the caller to answer
/// ([`reassembly_time_exceeded`]). It counts against the 4 MiB until
/// taken; it is never bigger than what its packet counted.
///
/// What is counted is what is held: every fragment's bytes, every map's
/// nodes and every kept first fragment, at most, so that the memory held
/// at any moment, a step's included, stays within
/// [`MOST_HELD`](Reassembly::MOST_HELD). Room is made before a fragment is
/// copied in, and the maps are `BTreeMap`s, whose nodes come and go with
/// their entries, so nothing grows past what is counted, not even for a
/// moment.
pub struct Reassembly {
    partial: BTreeMap<Key, Partial>,
    /// Every unfinished packet by when it expires, soonest first.
    by_expiry: BTreeSet<(Instant, Key)>,
    /// The first fragments of the packets that timed out, by when they
    /// timed out, oldest first.
    expired: BTreeMap<(Instant, Key), First>,
    /// The bytes counted against `limit`.
    size: usize,
    /// [`MAX_WAITING`], or less in a proof.
    limit: usize,
    /// Covers retained vector allocations and conservative tree-node storage.
    charge: fictionet::Charge,
}

impl fictionet_buf::Audit for Reassembly {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        held.charge(&self.charge);
    }
}

impl Default for Reassembly {
    fn default() -> Reassembly {
        Self::new(fictionet::Budget::unlimited())
    }
}

impl Reassembly {
    /// Reassembles packets with storage admitted by `budget` before allocation.
    pub fn new(budget: fictionet::Budget) -> Self {
        Self {
            partial: BTreeMap::new(),
            by_expiry: BTreeSet::new(),
            expired: BTreeMap::new(),
            size: 0,
            limit: MAX_WAITING,
            charge: fictionet::Charge::nothing(&budget),
        }
    }

    fn reserve(&mut self, added: usize) -> bool {
        self.charge.grow_to(self.size + added + Self::ROOTS)
    }

    /// Releases payment only after the corresponding allocations have gone.
    fn settle(&mut self) {
        if self.size == 0 {
            self.partial = BTreeMap::new();
            self.by_expiry = BTreeSet::new();
            self.expired = BTreeMap::new();
        }
        self.charge
            .shrink_to(self.size + if self.size == 0 { 0 } else { Self::ROOTS });
    }

    fn answer(&self, packet: &[u8], make: impl FnOnce() -> Option<Packet>) -> Option<Chunk> {
        let header = Header::parse(packet)?;
        let head = header_len(header.src);
        let quote = header
            .payload
            .end
            .min(if head == 20 { 576 - 28 } else { 1280 - 48 });
        let output = self.charge.budget().charge(head + 8 + quote)?;
        let temporary = self.charge.budget().charge(8 + quote)?;
        let packet = make()?;
        drop(temporary);
        Chunk::paid(packet.into_vec(), output).ok()
    }

    /// Builds an ICMP timeout answer, reserving its storage before allocation.
    /// Returns none when the packet cannot be answered or the budget is full.
    pub fn expired_answer(&self, first: &[u8]) -> Option<Chunk> {
        self.answer(first, || reassembly_time_exceeded(first))
    }
}

/// The first fragment of a packet that timed out, kept in the parts its
/// packet kept, with nothing copied: its headers (for IPv6, with the
/// "next header" byte that named the fragment header naming what it
/// named), the fragment header of an IPv6 one and where the byte that
/// named it is, and its data.
struct First {
    header: Vec<u8>,
    frag6: Option<(usize, [u8; 8])>,
    data: Vec<u8>,
}

impl First {
    /// Its bytes as it came.
    fn len(&self) -> usize {
        self.header.len() + self.frag6.map_or(0, |_| 8) + self.data.len()
    }

    /// The fragment as it came, in one allocation of its length.
    fn rebuild(&self) -> Vec<u8> {
        let mut first = Vec::with_capacity(self.len());
        first.extend_from_slice(&self.header);
        if let Some((next_at, frag)) = self.frag6 {
            first[next_at] = protocol::FRAGMENT;
            first.extend_from_slice(&frag);
        }
        first.extend_from_slice(&self.data);
        first
    }
}

impl Reassembly {
    const ROOTS: usize = tree_root(size_of::<(Key, Partial)>())
        + tree_root(size_of::<(Instant, Key)>())
        + tree_root(size_of::<((Instant, Key), First)>());
    /// The retained fragment quota plus the roots of its three maps.
    /// Output packets carry separate payments while handed onward.
    pub const MOST_HELD: usize = MAX_WAITING + Self::ROOTS;
}

/// What [`Reassembly::push`] made of a packet.
#[derive(Debug)]
pub enum Intake {
    /// A whole packet. An IPv6 packet's extension headers are checked and
    /// taken out.
    Whole(Chunk),
    /// A fragment, waiting for the rest of its packet.
    Waiting,
    /// A fragment discarded because it cannot form a valid packet.
    Discarded,
    /// A packet dropped for its IPv6 extension headers: the packet, and the
    /// ICMPv6 "parameter problem" its destination sends back to its source,
    /// if RFC 8200 asks for one.
    Refused {
        /// The packet that was refused.
        packet: Chunk,
        /// The ICMPv6 "parameter problem" to send back, if any.
        answer: Option<Chunk>,
    },
}

/// One fragment, read from a packet.
struct Arrived<'a> {
    key: Key,
    offset: usize,
    more: bool,
    data: &'a [u8],
    /// The headers in front of the data, if this is the first fragment.
    header: Option<Head<'a>>,
    /// See [`Partial::frag6`].
    frag6: Option<(usize, [u8; 8])>,
    timeout: Duration,
}

/// A first fragment's headers in the packet, read but not copied: copied
/// only where they are kept, after room is made for them.
#[derive(Clone, Copy)]
struct Head<'a> {
    bytes: &'a [u8],
    /// For IPv6: where the "next header" byte that named the fragment
    /// header is, and what the fragment header named, which it names in
    /// the headers kept.
    next: Option<(usize, u8)>,
}

impl Head<'_> {
    fn len(&self) -> usize {
        self.bytes.len()
    }

    /// The headers as they are kept.
    fn to_vec(self) -> Vec<u8> {
        let mut header = self.bytes.to_vec();
        if let Some((at, next)) = self.next {
            header[at] = next;
        }
        header
    }
}

impl Reassembly {
    /// Takes a packet from the agent's side, as a host takes it in.
    ///
    /// An IPv6 packet's extension headers are checked as
    /// [`Header::check`] says as it arrives, fragment or not. So the headers
    /// in front of every fragment are checked, not only the first
    /// fragment's (RFC 8200, section 4.5), and a first fragment must hold
    /// the whole chain (RFC 7112). Fragments are then put back together.
    /// A whole IPv6 packet is checked again and its extension headers taken out
    /// ([`strip_extension_headers`]); that also drops a packet whose
    /// fragments held another fragment.
    pub fn push(&mut self, packet: Chunk, now: Instant) -> Intake {
        if version(&packet) == Some(6)
            && let Err(reject) = chain6(&packet, Walk::Check)
        {
            let answer = self.answer(&packet, || parameter_problem(&packet, reject));
            return Intake::Refused { packet, answer };
        }
        let whole = match self.reassemble(packet, now) {
            Ok(Some(whole)) => whole,
            Ok(None) => return Intake::Waiting,
            Err(()) => return Intake::Discarded,
        };
        if version(&whole) != Some(6) {
            return Intake::Whole(whole);
        }
        let chain = match chain6(&whole, Walk::Check) {
            Ok(chain) if chain.frag.is_none() => chain,
            Ok(_) => {
                return Intake::Refused {
                    packet: whole,
                    answer: None,
                };
            }
            Err(reject) => {
                let answer = self.answer(&whole, || parameter_problem(&whole, reject));
                return Intake::Refused {
                    packet: whole,
                    answer,
                };
            }
        };
        if chain.upper == 40 {
            return Intake::Whole(whole);
        }
        let Some(payment) = self.charge.budget().charge(40 + chain.end - chain.upper) else {
            return Intake::Waiting;
        };
        let stripped = strip_extension_headers(&whole)
            .expect("the chain passed validation")
            .expect("extension headers are present");
        Intake::Whole(Chunk::paid(stripped, payment).expect("the allocation was admitted"))
    }

    /// Takes a packet. Returns it if it is not a fragment, the whole packet
    /// if this fragment completed one, `Ok(None)` while waiting, or an error
    /// when the fragment cannot form a valid packet.
    ///
    /// Packets whose time is up are dropped first, so a fragment that comes
    /// after its packet expired never completes it, even when the caller
    /// has not called [`expire`](Reassembly::expire) yet.
    ///
    /// The cap holds after each packet: a fragment that would pass it first
    /// makes room ([`make_room`](Reassembly::make_room)), dropping the
    /// packets that expire soonest, as many as dropping them after it went
    /// in would, so the outcome is the same.
    fn reassemble(&mut self, packet: Chunk, now: Instant) -> Result<Option<Chunk>, ()> {
        self.expire(now);
        let whole = self.push_fragment(packet, now);
        self.settle();
        debug_assert!(self.size <= self.limit, "{} bytes wait", self.size);
        whole
    }

    /// [`reassemble`](Reassembly::reassemble), after the expiry.
    fn push_fragment(&mut self, packet: Chunk, now: Instant) -> Result<Option<Chunk>, ()> {
        let Some(frag) = arrived(&packet) else {
            return Ok(Some(packet));
        };
        // A packet in one fragment needs no waiting (RFC 6946).
        if frag.offset == 0 && !frag.more {
            let header = frag.header.ok_or(())?;
            return finish(header, [frag.data], frag.data.len(), self.charge.budget());
        }
        // Every fragment but the last carries a multiple of 8 bytes, and
        // every fragment carries some.
        if (frag.more && frag.data.len() % 8 != 0) || frag.data.is_empty() {
            return Err(());
        }
        let end = frag.offset + frag.data.len();
        let key = frag.key;
        if end > 65_535 {
            self.kill(&key);
            return Err(());
        }
        // The checks read the packet as it is, adding nothing yet: a
        // packet with no fragments here yet passes every one.
        if let Some(partial) = self.partial.get_mut(&key) {
            if partial.dead {
                return Err(());
            }
            // An exact copy of a fragment that is already here, with the
            // same bytes and the same "more fragments" flag, is ignored.
            // Fragments never overlap and carry data, so the one that ends
            // at the length is the last fragment.
            if let Some((o, d)) = partial.pieces.range(..=frag.offset).next_back()
                && *o == frag.offset
                && d.as_slice() == frag.data
            {
                let was_last = partial.total == Some(end);
                if was_last != frag.more {
                    return Ok(None);
                }
                self.kill(&key);
                return Err(());
            }
            let mut ok = true;
            // The last fragment sets the length. It must agree with the
            // data.
            if !frag.more {
                match partial.total {
                    Some(t) if t != end => ok = false,
                    _ => {}
                }
                if partial
                    .pieces
                    .iter()
                    .next_back()
                    .is_some_and(|(o, d)| o + d.len() > end)
                {
                    ok = false;
                }
                partial.total = Some(end);
            } else if partial.total.is_some_and(|t| end >= t) {
                ok = false;
            }
            // Any other overlap drops the whole packet, including the same
            // place with other bytes (RFC 5722).
            if ok {
                if let Some((o, d)) = partial.pieces.range(..=frag.offset).next_back()
                    && o + d.len() > frag.offset
                {
                    ok = false;
                }
                if let Some((o, _)) = partial.pieces.range(frag.offset + 1..).next()
                    && *o < end
                {
                    ok = false;
                }
            }
            if !ok {
                self.kill(&key);
                return Err(());
            }
            // Complete when the pieces cover the data. They never overlap
            // and never pass the end, so counting their bytes is enough.
            // The last piece is never copied in: the whole packet is built
            // from the pieces and it, and the packet goes.
            let header = partial
                .header
                .as_deref()
                .map(|bytes| Head { bytes, next: None });
            if let Some(header) = header.or(frag.header)
                && partial.total == Some(partial.have + frag.data.len())
            {
                let pieces = partial.pieces.iter().map(|(o, d)| (*o, d.as_slice()));
                let data = with_piece(pieces, frag.offset, frag.data);
                let whole = finish(
                    header,
                    data,
                    partial.have + frag.data.len(),
                    self.charge.budget(),
                );
                self.take(&key);
                return whole;
            }
        }
        // The fragment waits. What it adds is counted, and room made for it,
        // before anything is copied.
        let fresh = !self.partial.contains_key(&key);
        let header_new = self
            .partial
            .get(&key)
            .is_none_or(|partial| partial.header.is_none());
        let header = frag.header.filter(|_| header_new);
        let mut added = frag.data.len() + PIECE_COST + header.map_or(0, |h| h.len());
        if fresh {
            added += PARTIAL_COST;
        }
        let expires = match self.partial.get(&key) {
            Some(partial) => partial.expires,
            None => now + frag.timeout,
        };
        if !self.make_room(key, expires, fresh, added) {
            // Its own packet went to make room: the fragment goes with it,
            // as when it was dropped after going in.
            return Ok(None);
        }
        if !self.reserve(added) {
            return Ok(None);
        }
        let by_expiry = &mut self.by_expiry;
        let partial = self.partial.entry(key).or_insert_with(|| {
            by_expiry.insert((expires, key));
            Partial {
                dead: false,
                header: None,
                frag6: None,
                pieces: BTreeMap::new(),
                total: (!frag.more).then_some(end),
                have: 0,
                size: 0,
                expires,
            }
        });
        if let Some(h) = header {
            partial.header = Some(h.to_vec());
            partial.frag6 = frag.frag6;
        }
        partial.pieces.insert(frag.offset, frag.data.to_vec());
        partial.have += frag.data.len();
        partial.size += added;
        self.size += added;
        Ok(None)
    }

    /// Makes room for `added` more bytes of the packet `key`, which expires
    /// at `expires` and is `fresh` when it is not here yet: drops the
    /// packets that expire soonest, its own by its place among them, until
    /// the count with `added` is within the limit. These are the packets
    /// that dropping after the fragment went in would drop, and in the same
    /// order. Returns whether the packet `key` is still to have the bytes:
    /// `false` when it was dropped, or would have been.
    fn make_room(&mut self, key: Key, expires: Instant, fresh: bool, added: usize) -> bool {
        let own = (expires, key);
        // How many of the soonest go, counting a fresh packet in its place,
        // and whether its own packet is among them.
        let mut left = self.size + added;
        let mut drop = 0;
        let mut own_goes = false;
        let mut waiting = self.by_expiry.iter().peekable();
        while left > self.limit {
            let next = waiting.peek().copied();
            let (at, k) = match next {
                Some(&first) if !fresh || first < own || own_goes => first,
                _ if fresh && !own_goes => own,
                _ => break,
            };
            if (at, k) == own {
                own_goes = true;
                left -= added;
                if !fresh {
                    left -= self.partial[&k].size;
                    waiting.next();
                    drop += 1;
                }
            } else {
                left -= self.partial[&k].size;
                waiting.next();
                drop += 1;
            }
        }
        for _ in 0..drop {
            let Some(&(_, k)) = self.by_expiry.first() else {
                break;
            };
            self.remove(&k);
        }
        !own_goes
    }

    /// Takes an unfinished packet out, with its bookkeeping.
    fn take(&mut self, key: &Key) -> Option<Partial> {
        let p = self.partial.remove(key)?;
        self.size -= p.size;
        self.by_expiry.remove(&(p.expires, *key));
        Some(p)
    }

    fn remove(&mut self, key: &Key) {
        self.take(key);
        self.settle();
    }

    /// Drops a packet for a bad fragment: frees its fragments, and keeps it
    /// as dead until it expires, so its later fragments are dropped too
    /// (RFC 5722).
    fn kill(&mut self, key: &Key) {
        let Some(p) = self.partial.get_mut(key) else {
            return;
        };
        self.size -= p.size - PARTIAL_COST;
        p.size = PARTIAL_COST;
        p.dead = true;
        p.header = None;
        p.pieces = BTreeMap::new();
        p.have = 0;
        self.settle();
    }

    /// The bytes counted against the 4 MiB now: at least what the waiting
    /// fragments and kept first fragments hold, besides the roots of the
    /// maps ([`MOST_HELD`](Reassembly::MOST_HELD)).
    pub fn counted(&self) -> usize {
        self.size
    }

    /// When the next unfinished packet times out.
    pub fn next_expiry(&self) -> Option<Instant> {
        self.by_expiry.first().map(|(t, _)| *t)
    }

    /// Panics if the bookkeeping is wrong: the sizes do not add up, the
    /// cap is passed, the expiry index and the map disagree, or pieces
    /// overlap. For tests and fuzzing.
    #[cfg(any(test, fuzzing))]
    pub fn check(&self) {
        assert!(self.size <= self.limit, "{} bytes wait", self.size);
        assert_eq!(self.partial.len(), self.by_expiry.len());
        let mut size = 0;
        for (key, p) in &self.partial {
            assert!(self.by_expiry.contains(&(p.expires, *key)));
            let mut end = 0;
            let mut have = 0;
            for (o, d) in &p.pieces {
                assert!(*o >= end, "pieces overlap");
                end = o + d.len();
                have += d.len();
            }
            assert_eq!(have, p.have);
            assert!(p.total.is_none_or(|t| end <= t));
            let header = p.header.as_ref().map_or(0, Vec::len);
            assert_eq!(
                p.size,
                PARTIAL_COST + header + have + p.pieces.len() * PIECE_COST
            );
            size += p.size;
        }
        size += self
            .expired
            .values()
            .map(|first| first.len() + EXPIRED_COST)
            .sum::<usize>();
        assert_eq!(size, self.size);
    }

    /// Drops every unfinished packet whose time is up. Each one whose first
    /// fragment came keeps that fragment for
    /// [`take_expired`](Reassembly::take_expired) (RFC 1122 section 3.3.2,
    /// RFC 8200 section 4.5), in the parts its packet kept, copying
    /// nothing. This also runs before every packet
    /// [`push`](Reassembly::push) takes.
    pub fn expire(&mut self, now: Instant) {
        while let Some(&(t, k)) = self.by_expiry.first() {
            if t > now {
                break;
            }
            let Some(mut p) = self.take(&k) else { break };
            let data = p.pieces.remove(&0);
            if let (Some(header), Some(data)) = (p.header.take(), data) {
                let first = First {
                    header,
                    frag6: p.frag6,
                    data,
                };
                // Its other pieces go before the first fragment's entry is
                // made. Never more than the packet counted: the fragment's
                // headers and data, 8 bytes of fragment header, and
                // EXPIRED_COST, which PIECE_COST and PARTIAL_COST cover.
                drop(p);
                self.size += first.len() + EXPIRED_COST;
                self.expired.insert((t, k), first);
            }
        }
        self.settle();
    }

    /// The first fragment, as it came, of a packet whose reassembly timed
    /// out, oldest first. Answer it with [`reassembly_time_exceeded`].
    pub fn take_expired(&mut self) -> Option<Chunk> {
        while let Some((_, first)) = self.expired.pop_first() {
            let rebuilt = self.charge.budget().charge(first.len()).map(|payment| {
                Chunk::paid(first.rebuild(), payment).expect("the allocation was admitted")
            });
            self.size -= first.len() + EXPIRED_COST;
            drop(first);
            self.settle();
            if rebuilt.is_some() {
                return rebuilt;
            }
        }
        None
    }
}

/// The data `pieces` hold by offset, with `data` at `offset` in its place
/// among them.
fn with_piece<'a>(
    pieces: impl Iterator<Item = (usize, &'a [u8])>,
    offset: usize,
    data: &'a [u8],
) -> impl Iterator<Item = &'a [u8]> {
    let mut pieces = pieces.peekable();
    let mut placed = false;
    core::iter::from_fn(move || {
        if !placed && pieces.peek().is_none_or(|(o, _)| *o > offset) {
            placed = true;
            return Some(data);
        }
        pieces.next().map(|(_, d)| d)
    })
}

/// The ICMP or ICMPv6 Time Exceeded answer, code 1 ("fragment reassembly
/// time exceeded"), to `first`, the first fragment of a packet whose
/// reassembly timed out ([`Reassembly::take_expired`]). It comes from the
/// packet's destination and goes to its source (RFC 792; RFC 1122 section
/// 3.3.2; RFC 4443 section 3.3 and RFC 8200 section 4.5 for IPv6), quoting
/// the fragment as [`icmp::error`] quotes. `None` where `icmp::error` sends
/// no answer: about an ICMP error, or from a source that is not one host.
pub fn reassembly_time_exceeded(first: &[u8]) -> Option<Packet> {
    let from = destination(first)?;
    let kind = if from.is_ipv4() { 11 } else { 3 };
    icmp::error(first, from, kind, 1, 0)
}

/// Reads a fragment. `None` if the packet is not a fragment, or cannot be
/// read.
fn arrived(packet: &[u8]) -> Option<Arrived<'_>> {
    match version(packet)? {
        4 => {
            let h = v4_checked(packet)?;
            let f = h.fragment?;
            let (IpAddr::V4(src), IpAddr::V4(dst)) = (h.src, h.dst) else {
                return None;
            };
            Some(Arrived {
                key: Key::V4 {
                    src,
                    dst,
                    id: f.id as u16,
                    proto: h.protocol,
                },
                offset: f.offset,
                more: f.more,
                data: h.payload(packet),
                header: (f.offset == 0).then(|| Head {
                    bytes: &packet[..h.payload.start],
                    next: None,
                }),
                frag6: None,
                timeout: V4_TIMEOUT,
            })
        }
        6 => {
            let chain = chain6(packet, Walk::Check).ok()?;
            let (at, next_at) = chain.frag?;
            let h = v6(packet, &chain);
            let f = h.fragment?;
            let (IpAddr::V6(src), IpAddr::V6(dst)) = (h.src, h.dst) else {
                return None;
            };
            // The headers in front of the fragment header, with the "next
            // header" byte that named it naming what it named.
            let header = (f.offset == 0).then(|| Head {
                bytes: &packet[..at],
                next: Some((next_at, packet[at])),
            });
            Some(Arrived {
                key: Key::V6 { src, dst, id: f.id },
                offset: f.offset,
                more: f.more,
                data: &packet[at + 8..chain.end],
                header,
                frag6: (f.offset == 0).then(|| {
                    let frag: [u8; 8] = packet[at..at + 8].try_into().expect("8 bytes");
                    (next_at, frag)
                }),
                timeout: V6_TIMEOUT,
            })
        }
        _ => None,
    }
}

/// Builds the whole packet from the first fragment's headers and the data.
/// `None` if it would be longer than its header's length field can say:
/// 65,535 bytes for IPv4, and 65,535 bytes after the fixed header for
/// IPv6. The data alone stays within 65,535 bytes, but headers come on top.
/// The packet is made in one allocation of its length.
fn finish<'a>(
    head: Head<'_>,
    pieces: impl IntoIterator<Item = &'a [u8]>,
    total: usize,
    budget: &fictionet::Budget,
) -> Result<Option<Chunk>, ()> {
    let first = *head.bytes.first().ok_or(())?;
    let at = head.len();
    let len = if first >> 4 == 4 {
        at + total
    } else {
        at - 40 + total
    };
    let len = u16::try_from(len).map_err(|_| ())?;
    let Some(payment) = budget.charge(at + total) else {
        return Ok(None);
    };
    let mut header = Vec::with_capacity(at + total);
    header.extend_from_slice(head.bytes);
    if let Some((next_at, next)) = head.next {
        header[next_at] = next;
    }
    for d in pieces {
        header.extend_from_slice(d);
    }
    let head = at;
    if header[0] >> 4 == 4 {
        header[2..4].copy_from_slice(&len.to_be_bytes());
        // No more fragments, offset 0. Keep "don't fragment".
        header[6] &= 0x40;
        header[7] = 0;
        set_header_checksum(&mut header[..head]);
    } else {
        header[4..6].copy_from_slice(&len.to_be_bytes());
    }
    Ok(Some(
        Chunk::paid(header, payment).expect("the allocation was admitted"),
    ))
}

// ---------------------------------------------------------------------------
// Reading and building IP headers

/// IP protocol numbers, and the IPv6 extension headers this module walks.
pub mod protocol {
    /// IPv6 Hop-by-Hop Options.
    pub const HOP_BY_HOP: u8 = 0;
    /// ICMP, over IPv4.
    pub const ICMP: u8 = 1;
    /// TCP.
    pub const TCP: u8 = 6;
    /// UDP.
    pub const UDP: u8 = 17;
    /// IPv6 Routing header.
    pub const ROUTING: u8 = 43;
    /// IPv6 Fragment header.
    pub const FRAGMENT: u8 = 44;
    /// The Authentication header (IPsec AH).
    pub const AUTH: u8 = 51;
    /// ICMPv6.
    pub const ICMPV6: u8 = 58;
    /// IPv6 "no next header".
    pub const NONE: u8 = 59;
    /// IPv6 Destination Options.
    pub const DEST_OPTIONS: u8 = 60;
}

/// The IP version of a packet, from the top four bits of its first byte:
/// 4 or 6 for an IP packet. `None` for an empty packet.
#[inline]
pub fn version(packet: &[u8]) -> Option<u8> {
    packet.first().map(|b| b >> 4)
}

/// The source address of an IPv4 or IPv6 packet, if its fixed header is
/// there.
#[inline]
pub fn source(packet: &[u8]) -> Option<IpAddr> {
    address(packet, 12, 8)
}

/// The destination address of an IPv4 or IPv6 packet, if its fixed header
/// is there.
#[inline]
pub fn destination(packet: &[u8]) -> Option<IpAddr> {
    address(packet, 16, 24)
}

/// The address at byte `v4` of an IPv4 header or `v6` of an IPv6 one.
#[inline]
fn address(packet: &[u8], v4: usize, v6: usize) -> Option<IpAddr> {
    match version(packet)? {
        4 => Some(IpAddr::V4(
            <[u8; 4]>::try_from(packet.get(v4..v4 + 4)?).ok()?.into(),
        )),
        6 if packet.len() >= 40 => Some(IpAddr::V6(
            <[u8; 16]>::try_from(&packet[v6..v6 + 16]).ok()?.into(),
        )),
        _ => None,
    }
}

/// A checked view of an IPv4 or IPv6 header: what a filter, a router or a
/// transport needs to decide where a packet goes.
///
/// Every reader checks lengths, since the agent can send any bytes it
/// likes. For IPv6, one walk over the extension headers finds the
/// upper-layer protocol, for every reader here: Hop-by-Hop Options,
/// Routing, Destination Options, Authentication and Fragment are extension
/// headers, and anything else, such as the mobility header, is the
/// upper-layer protocol, as it is to the world's stack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    /// The source address.
    pub src: IpAddr,
    /// The destination address.
    pub dst: IpAddr,
    /// The upper-layer protocol: [`protocol::TCP`], [`protocol::UDP`],
    /// [`protocol::ICMP`] or [`protocol::ICMPV6`], for example. For IPv6,
    /// the protocol after the extension headers, or [`protocol::NONE`] when
    /// [`Header::parse_truncated`] found them cut short. In a fragment after
    /// the first, what its fragment header names.
    pub protocol: u8,
    /// Where the upper-layer header starts and the packet ends, as byte
    /// offsets into the packet. The end is cut to the bytes present.
    pub payload: Range<usize>,
    /// The packet's length as its header gives it: the IPv4 total length,
    /// or 40 plus the IPv6 payload length. More than the bytes present
    /// only in a header read with [`Header::parse_truncated`] from a
    /// packet cut short.
    pub length: usize,
    /// The fragment this packet is, if it is one.
    pub fragment: Option<Fragment>,
}

/// One fragment of a larger packet: the fragment fields of an IPv4 header,
/// or an IPv6 Fragment header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fragment {
    /// The identification shared by the fragments of one packet: 16 bits
    /// for IPv4, 32 for IPv6.
    pub id: u32,
    /// The fragment's offset in its packet, in bytes. Only the first
    /// fragment, at offset 0, carries the upper-layer header.
    pub offset: usize,
    /// Whether more fragments follow.
    pub more: bool,
}

impl Fragment {
    /// Whether this fragment is the whole packet: offset 0 and no more to
    /// come (an atomic fragment, RFC 6946).
    #[inline]
    pub fn is_atomic(&self) -> bool {
        self.offset == 0 && !self.more
    }
}

/// Why a host must not take in an IPv6 packet, from [`Header::check`], and
/// what RFC 8200 says to do about it. An IPv4 packet or an IPv6 packet that
/// cannot be read at all is [`Reject::Discard`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    /// Drop the packet without an answer: it is not a whole IP packet, a
    /// header runs past it, an option's length runs past its header, or an
    /// option's action bits say to discard it silently.
    Discard,
    /// Drop the packet and answer with ICMPv6 Parameter Problem (type 4)
    /// with this code; [`parameter_problem`] builds the answer. `pointer`
    /// is the offset, from the start of the IPv6 header, of the byte at
    /// fault.
    Problem {
        /// The Parameter Problem code: 0 for an erroneous header field, 1
        /// for an unrecognized next header, 2 for an unrecognized option, 3
        /// for a first fragment that does not hold the whole chain.
        code: u8,
        /// The offset of the byte at fault.
        pointer: u32,
    },
}

impl Header {
    /// Reads the header of a whole packet, whose length fields fit the
    /// bytes present. `None` if it is not IPv4 or IPv6, or is cut short.
    /// Walks IPv6 Hop-by-Hop Options, Destination Options, Routing,
    /// Fragment and Authentication headers. The walk stops after a
    /// non-first fragment or at any other next-header value, including
    /// ESP. It checks header lengths but not their contents. An extension
    /// cut short leaves no upper-layer protocol. See [`Header::check`]
    /// for validation.
    #[inline]
    pub fn parse(packet: &[u8]) -> Option<Header> {
        Header::read(packet, false)
    }

    /// Reads a header that may be followed by fewer bytes than its length
    /// field says, as the copy of a packet inside an ICMP error is, or a
    /// packet a world logs without trusting. Walks the same IPv6 extension
    /// headers as [`Header::parse`], stopping at an incomplete header.
    #[inline]
    pub fn parse_truncated(packet: &[u8]) -> Option<Header> {
        Header::read(packet, true)
    }

    /// Reads the header of a whole packet as a host that is its
    /// destination takes it in, fragment or not. An IPv4 header with a
    /// wrong checksum discards the packet (RFC 1122, section 3.2.1.2), and
    /// so does an IPv4 source that is the limited broadcast address or a
    /// multicast address (section 3.2.1.3).
    /// IPv6 extension headers are checked as RFC 8200 asks (sections 4.1
    /// to 4.6):
    ///
    /// - Hop-by-Hop Options may only come first. Anywhere else, it is
    ///   answered with Parameter Problem code 1, pointing at the "next
    ///   header" byte that names it.
    /// - In Hop-by-Hop and Destination Options, Pad1 and PadN are skipped.
    ///   Any other option is unknown, and its two high bits decide: 00 skip
    ///   it, 01 discard the packet, 10 and 11 discard it and answer with
    ///   Parameter Problem code 2, pointing at the option. (RFC 8200
    ///   answers 10, but not 11, even to a multicast address.
    ///   [`parameter_problem`] answers neither, as it has no address of its
    ///   own to answer from.)
    /// - A Routing header with Segments Left 0 is skipped. Any other is
    ///   answered with Parameter Problem code 0, pointing at its Routing
    ///   Type: a host here forwards no source-routed packets.
    /// - A Fragment header is noted. In a fragment after the first, the
    ///   walk stops there. A second Fragment header discards the packet: no
    ///   stack puts a fragment inside a fragment.
    /// - The Authentication header is read past and asks nothing more: the
    ///   world runs no IPsec, so it checks none.
    /// - Anything else, including ESP and "no next header", is the
    ///   upper-layer protocol.
    ///
    /// A first fragment (offset 0, more to come) must hold the whole chain
    /// and the upper-layer header: 20 bytes of TCP, 8 of UDP, 4 of ICMPv6
    /// (RFC 7112). One that does not is answered with Parameter Problem
    /// code 3, pointer 0. Any other header that runs past the packet
    /// discards it, and so does a packet that is not a whole IP packet.
    pub fn check(packet: &[u8]) -> Result<Header, Reject> {
        match version(packet) {
            Some(4) => v4_checked(packet).ok_or(Reject::Discard),
            Some(6) => Ok(v6(packet, &chain6(packet, Walk::Check)?)),
            _ => Err(Reject::Discard),
        }
    }

    /// Reads the header of a whole packet that a host would take in, as
    /// [`Header::check`] does, and that is not a fragment. This is what the
    /// TCP and UDP endpoints read.
    #[inline]
    pub fn parse_whole(packet: &[u8]) -> Option<Header> {
        Header::check(packet).ok().filter(|h| h.fragment.is_none())
    }

    /// The upper-layer bytes of `packet`, which this header was read from.
    #[inline]
    pub fn payload<'a>(&self, packet: &'a [u8]) -> &'a [u8] {
        packet.get(self.payload.clone()).unwrap_or_default()
    }

    /// The destination port of a TCP or UDP packet, which this header was
    /// read from. `None` for other protocols, for a fragment after the
    /// first, and when the port's bytes are not there.
    pub fn dst_port(&self, packet: &[u8]) -> Option<u16> {
        if self.fragment.is_some_and(|f| f.offset != 0)
            || !matches!(self.protocol, protocol::TCP | protocol::UDP)
        {
            return None;
        }
        let t = self.payload(packet);
        (t.len() >= 4).then(|| u16::from_be_bytes([t[2], t[3]]))
    }

    #[inline]
    fn read(packet: &[u8], truncated: bool) -> Option<Header> {
        match version(packet)? {
            4 => v4(packet, truncated),
            6 => Some(v6(packet, &chain6(packet, Walk::Read { truncated }).ok()?)),
            _ => None,
        }
    }
}

/// Reads an IPv4 header. With `truncated`, the packet may be cut short (as
/// the copy inside an ICMP error is), and only the header must be whole.
#[inline]
fn v4(bytes: &[u8], truncated: bool) -> Option<Header> {
    if bytes.len() < 20 || bytes[0] >> 4 != 4 {
        return None;
    }
    let ihl = (bytes[0] & 0x0f) as usize * 4;
    let total = u16::from_be_bytes([bytes[2], bytes[3]]) as usize;
    if ihl < 20 || bytes.len() < ihl || total < ihl || (!truncated && total > bytes.len()) {
        return None;
    }
    let flags = u16::from_be_bytes([bytes[6], bytes[7]]);
    let fragment = (flags & 0x3fff != 0).then(|| Fragment {
        id: u16::from_be_bytes([bytes[4], bytes[5]]).into(),
        offset: (flags & 0x1fff) as usize * 8,
        more: flags & 0x2000 != 0,
    });
    Some(Header {
        src: IpAddr::V4(<[u8; 4]>::try_from(&bytes[12..16]).ok()?.into()),
        dst: IpAddr::V4(<[u8; 4]>::try_from(&bytes[16..20]).ok()?.into()),
        protocol: bytes[9],
        payload: ihl..total.min(bytes.len()),
        length: total,
        fragment,
    })
}

/// Reads the IPv4 header of a whole packet as a host takes it in: one
/// with a wrong header checksum is discarded (RFC 1122, section 3.2.1.2),
/// and so is one from the limited broadcast address or a multicast
/// address, which no datagram may come from (section 3.2.1.3). A
/// directed broadcast source is not caught here: the reader does not know
/// the subnet.
#[inline]
fn v4_checked(bytes: &[u8]) -> Option<Header> {
    let h = v4(bytes, false)?;
    let IpAddr::V4(src) = h.src else {
        return None;
    };
    (checksum(&bytes[..h.payload.start]) == 0 && !src.is_broadcast() && !src.is_multicast())
        .then_some(h)
}

/// The header of an IPv6 packet whose chain [`chain6`] walked.
#[inline]
fn v6(bytes: &[u8], chain: &Chain) -> Header {
    let fragment = chain.frag.map(|(at, _)| {
        let f = &bytes[at..at + 8];
        let off_m = u16::from_be_bytes([f[2], f[3]]);
        Fragment {
            id: u32::from_be_bytes([f[4], f[5], f[6], f[7]]),
            offset: (off_m & 0xfff8) as usize,
            more: off_m & 1 != 0,
        }
    });
    let addr = |at: usize| {
        IpAddr::V6(
            <[u8; 16]>::try_from(&bytes[at..at + 16])
                .expect("a whole IPv6 header")
                .into(),
        )
    };
    Header {
        src: addr(8),
        dst: addr(24),
        protocol: chain.proto,
        payload: chain.upper..chain.end,
        length: chain.length,
        fragment,
    }
}

// The IPv6 extension-header chain (RFC 8200, section 4)

/// How [`chain6`] walks a chain.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Walk {
    /// Find the upper-layer protocol and check nothing else. With
    /// `truncated`, the packet may be shorter than its length field says,
    /// and a chain that runs past the bytes present gives
    /// [`protocol::NONE`].
    Read { truncated: bool },
    /// As a host takes the packet in: see [`Header::check`].
    Check,
}

/// An IPv6 packet's extension-header chain, walked by [`chain6`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Chain {
    /// The upper-layer protocol. For a fragment after the first, this is
    /// what its fragment header names, since the headers after it are in
    /// the first fragment.
    proto: u8,
    /// Where the upper-layer header starts.
    upper: usize,
    /// Where the "next header" byte that names `proto` is: 6 when there
    /// are no extension headers.
    proto_at: usize,
    /// The first fragment header, if any: where it starts, and where the
    /// "next header" byte that names it is.
    frag: Option<(usize, usize)>,
    /// The packet's length, from its payload length field, cut to the
    /// bytes present.
    end: usize,
    /// The packet's length, from its payload length field, not cut.
    length: usize,
}

/// Walks the extension-header chain of an IPv6 packet: the one walker
/// behind every reader in this module. [`Walk::Check`] checks it as
/// [`Header::check`] says. [`Walk::Read`] walks the same headers and checks
/// only that they fit.
fn chain6(bytes: &[u8], walk: Walk) -> Result<Chain, Reject> {
    use Reject::{Discard, Problem};
    use protocol::{AUTH, DEST_OPTIONS, FRAGMENT, HOP_BY_HOP, ROUTING};
    if bytes.len() < 40 || bytes[0] >> 4 != 6 {
        return Err(Discard);
    }
    let check = walk == Walk::Check;
    let length = 40 + u16::from_be_bytes([bytes[4], bytes[5]]) as usize;
    if length > bytes.len() && walk != (Walk::Read { truncated: true }) {
        return Err(Discard);
    }
    let end = length.min(bytes.len());
    // A first fragment: offset 0, more to come.
    let first = |frag: Option<(usize, usize)>| {
        frag.is_some_and(|(at, _): (usize, usize)| {
            u16::from_be_bytes([bytes[at + 2], bytes[at + 3]]) & 0xfff9 == 1
        })
    };
    let mut next = bytes[6];
    let mut next_at = 6;
    let mut at = 40;
    let mut frag = None;
    loop {
        if check && next == HOP_BY_HOP && next_at != 6 {
            return Err(Problem {
                code: 1,
                pointer: next_at as u32,
            });
        }
        // The header's length, for the headers that say it.
        let len = match next {
            HOP_BY_HOP | DEST_OPTIONS | ROUTING => bytes.get(at + 1).map(|l| (*l as usize + 1) * 8),
            // Its length is in 4-byte units, not counting the first two.
            AUTH => bytes.get(at + 1).map(|l| (*l as usize + 2) * 4),
            FRAGMENT => Some(8),
            _ => break,
        };
        let Some(len) = len.filter(|len| at + len <= end) else {
            // The header runs past the packet.
            if check {
                return Err(if first(frag) && next != FRAGMENT {
                    Problem {
                        code: 3,
                        pointer: 0,
                    }
                } else {
                    Discard
                });
            }
            return Ok(Chain {
                proto: protocol::NONE,
                upper: at.min(end),
                proto_at: next_at,
                frag,
                end,
                length,
            });
        };
        match next {
            HOP_BY_HOP | DEST_OPTIONS if check => check_options(&bytes[at..at + len], at)?,
            ROUTING if check && bytes[at + 3] != 0 => {
                return Err(Problem {
                    code: 0,
                    pointer: (at + 2) as u32,
                });
            }
            FRAGMENT => {
                if frag.is_some() {
                    if check {
                        return Err(Discard);
                    }
                } else {
                    frag = Some((at, next_at));
                }
            }
            _ => {}
        }
        // Only the first fragment carries the headers after a fragment
        // header.
        let later =
            next == FRAGMENT && u16::from_be_bytes([bytes[at + 2], bytes[at + 3]]) & 0xfff8 != 0;
        (next, next_at, at) = (bytes[at], at, at + len);
        if later {
            break;
        }
    }
    let need = match next {
        protocol::TCP => 20,
        protocol::UDP => 8,
        protocol::ICMPV6 => 4,
        _ => 0,
    };
    if check && first(frag) && end - at < need {
        return Err(Problem {
            code: 3,
            pointer: 0,
        });
    }
    Ok(Chain {
        proto: next,
        upper: at,
        proto_at: next_at,
        frag,
        end,
        length,
    })
}

/// Checks the options of one Hop-by-Hop or Destination Options header,
/// `header`, which starts `base` bytes into the packet.
fn check_options(header: &[u8], base: usize) -> Result<(), Reject> {
    let mut i = 2;
    while i < header.len() {
        let kind = header[i];
        // Pad1: one byte, no length.
        if kind == 0 {
            i += 1;
            continue;
        }
        if i + 2 > header.len() || i + 2 + header[i + 1] as usize > header.len() {
            return Err(Reject::Discard);
        }
        // PadN is the only other option a host here knows.
        if kind != 1 {
            let pointer = (base + i) as u32;
            match kind >> 6 {
                0 => {}
                1 => return Err(Reject::Discard),
                _ => return Err(Reject::Problem { code: 2, pointer }),
            }
        }
        i += 2 + header[i + 1] as usize;
    }
    Ok(())
}

/// A whole IPv6 packet with its extension headers checked by
/// [`Header::check`] and taken out, so the upper-layer header follows the
/// IPv6 header. `Ok(None)` if it has none to take out. A packet with a
/// Fragment header is not whole, and is discarded.
///
/// What a header asks of a host is done once the check passes: skipped
/// options and a Routing header with no segments left ask for nothing more.
/// Taking them out lets layers that read only the upper-layer header, such
/// as smoltcp's TCP, accept the packet.
pub fn strip_extension_headers(packet: &[u8]) -> Result<Option<Vec<u8>>, Reject> {
    let chain = chain6(packet, Walk::Check)?;
    if chain.frag.is_some() {
        return Err(Reject::Discard);
    }
    if chain.upper == 40 {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(40 + chain.end - chain.upper);
    out.extend_from_slice(&packet[..40]);
    out.extend_from_slice(&packet[chain.upper..chain.end]);
    out[6] = chain.proto;
    out[4..6].copy_from_slice(&((chain.end - chain.upper) as u16).to_be_bytes());
    Ok(Some(out))
}

/// The ICMPv6 Parameter Problem answer to `packet`, for `reject`, built by
/// [`icmp::error`]. It comes from the packet's destination. `None` for
/// [`Reject::Discard`], and where `icmp::error` sends no answer.
pub fn parameter_problem(packet: &[u8], reject: Reject) -> Option<Packet> {
    let Reject::Problem { code, pointer } = reject else {
        return None;
    };
    let from = destination(packet)?;
    icmp::error(packet, from, 4, code, pointer)
}

mod checksum;
pub use checksum::{checksum, fold, sum};

/// The source and destination addresses in an IP pseudo-header.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Endpoints {
    /// An IPv4 packet.
    V4 {
        /// The source address.
        source: Ipv4Addr,
        /// The destination address.
        destination: Ipv4Addr,
    },
    /// An IPv6 packet.
    V6 {
        /// The source address.
        source: Ipv6Addr,
        /// The destination address.
        destination: Ipv6Addr,
    },
}

impl Endpoints {
    /// The length of one address in this IP family:
    /// 4 for IPv4 and 16 for IPv6.
    pub fn address_len(&self) -> usize {
        match self {
            Endpoints::V4 { .. } => 4,
            Endpoints::V6 { .. } => 16,
        }
    }

    /// The endpoints of a packet from `source` to `destination`, or `None`
    /// if the two are of different families.
    pub fn new(source: IpAddr, destination: IpAddr) -> Option<Endpoints> {
        match (source, destination) {
            (IpAddr::V4(source), IpAddr::V4(destination)) => Some(Endpoints::V4 {
                source,
                destination,
            }),
            (IpAddr::V6(source), IpAddr::V6(destination)) => Some(Endpoints::V6 {
                source,
                destination,
            }),
            _ => None,
        }
    }

    /// The packet's source address.
    pub fn source(&self) -> IpAddr {
        match self {
            Endpoints::V4 { source, .. } => IpAddr::V4(*source),
            Endpoints::V6 { source, .. } => IpAddr::V6(*source),
        }
    }

    /// The packet's destination address.
    pub fn destination(&self) -> IpAddr {
        match self {
            Endpoints::V4 { destination, .. } => IpAddr::V4(*destination),
            Endpoints::V6 { destination, .. } => IpAddr::V6(*destination),
        }
    }
}

/// Adds the IP pseudo-header for `endpoints`, `protocol` and `len` to a
/// one's-complement sum. `len` is the length in bytes covered by the
/// pseudo-header, which need not equal the number of payload bytes summed.
/// Use [`sum`] for those bytes and [`fold`] to finish the checksum.
///
/// The caller chooses whether the protocol includes a pseudo-header and
/// which payload fields to sum. This function neither checks nor truncates
/// `len`: an on-wire IPv4 length must fit in 16 bits, and an IPv6 length in
/// 32 bits. Each contribution starts on a word boundary, as with [`sum`].
/// The caller must leave room in `acc` for `len + 255` plus at most
/// `2 * u32::MAX` for IPv4 or `8 * u32::MAX` for IPv6. The sum must fit in
/// `u64`.
#[inline]
pub fn pseudo_header_sum(acc: u64, endpoints: &Endpoints, protocol: u8, len: usize) -> u64 {
    let acc = match endpoints {
        Endpoints::V4 {
            source,
            destination,
        } => sum(sum(acc, &source.octets()), &destination.octets()),
        Endpoints::V6 {
            source,
            destination,
        } => sum(sum(acc, &source.octets()), &destination.octets()),
    };
    acc + protocol as u64 + len as u64
}

/// The TCP, UDP or ICMPv6 checksum of `data` over the pseudo-header for
/// `src`, `dst` and `protocol` (RFC 9293, RFC 768, RFC 8200 section 8.1).
/// Over data whose checksum field is filled in, a correct checksum gives 0.
/// Addresses of two families have no pseudo-header, and give 1, which is
/// never correct.
#[inline]
pub fn transport_checksum(src: IpAddr, dst: IpAddr, protocol: u8, data: &[u8]) -> u16 {
    let Some(endpoints) = Endpoints::new(src, dst) else {
        return 1;
    };
    fold(sum(
        pseudo_header_sum(0, &endpoints, protocol, data.len()),
        data,
    ))
}

/// Whether a UDP datagram from `src` to `dst` has a good checksum. A zero
/// checksum field means "no checksum" over IPv4. Over IPv6 it is never
/// valid (RFC 8200, section 8.1): a sender whose sum comes out as zero
/// sends `0xffff` instead. Addresses of two families have no pseudo-header,
/// and never have a good checksum.
#[inline]
pub fn udp_checksum_ok(src: IpAddr, dst: IpAddr, udp: &[u8]) -> bool {
    if udp.len() < 8 || src.is_ipv4() != dst.is_ipv4() {
        return false;
    }
    if udp[6..8] == [0, 0] {
        return src.is_ipv4();
    }
    transport_checksum(src, dst, protocol::UDP, udp) == 0
}

/// Recomputes the checksum of an IPv4 header, options included, in place.
///
/// # Panics
///
/// If `header` is shorter than 20 bytes.
#[inline]
pub fn set_header_checksum(header: &mut [u8]) {
    header[10..12].copy_from_slice(&[0, 0]);
    let c = checksum(header);
    header[10..12].copy_from_slice(&c.to_be_bytes());
}

// Building packets

/// The fields of an IP header that [`packet_with`] sets beyond the
/// addresses, the protocol and the length. The default is what
/// [`packet`] uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fields {
    /// The TTL (IPv4) or hop limit (IPv6). 64 by default.
    pub ttl: u8,
    /// The IPv4 type of service or the IPv6 traffic class. 0 by default.
    pub tos: u8,
    /// The IPv4 identification. Unused for IPv6. 0 by default.
    pub id: u16,
    /// The IPv4 "don't fragment" flag. Unused for IPv6. Set by default.
    pub dont_fragment: bool,
}

impl Default for Fields {
    fn default() -> Fields {
        Fields {
            ttl: 64,
            tos: 0,
            id: 0,
            dont_fragment: true,
        }
    }
}

/// Builds an IP packet from `src` to `dst` around `payload`, with a TTL or
/// hop limit of 64. The IPv4 header checksum is filled in. The payload's
/// own checksum must already be done: see [`transport_checksum`].
///
/// # Panics
///
/// If `src` and `dst` are of two families, or `payload` is too long for one
/// packet.
#[inline]
pub fn packet(src: IpAddr, dst: IpAddr, protocol: u8, payload: &[u8]) -> Packet {
    packet_with(src, dst, protocol, Fields::default(), payload)
}

/// [`packet`], with the header's other `fields`.
///
/// # Panics
///
/// As [`packet`].
pub fn packet_with(
    src: IpAddr,
    dst: IpAddr,
    protocol: u8,
    fields: Fields,
    payload: &[u8],
) -> Packet {
    let header = header_len(src);
    let mut p = vec![0; header + payload.len()];
    write_header(src, dst, protocol, fields, payload.len(), &mut p[..header]);
    p[header..].copy_from_slice(payload);
    Packet::new(p)
}

/// The length of the header [`write_header`] writes for a packet from
/// `src`: 20 bytes for IPv4, 40 for IPv6.
pub fn header_len(src: IpAddr) -> usize {
    match src {
        IpAddr::V4(_) => 20,
        IpAddr::V6(_) => 40,
    }
}

/// Writes the header [`packet_with`] puts in front of a payload of
/// `payload` bytes into `out`, which is [`header_len`] bytes long, for a
/// caller that writes the payload after it in place.
///
/// # Panics
///
/// As [`packet`], or if `out` is not the header's length.
pub fn write_header(
    src: IpAddr,
    dst: IpAddr,
    protocol: u8,
    fields: Fields,
    payload: usize,
    out: &mut [u8],
) {
    assert_eq!(out.len(), header_len(src), "room for the header alone");
    match (src, dst) {
        (IpAddr::V4(s), IpAddr::V4(d)) => {
            let total = u16::try_from(20 + payload).expect("a payload that fits one IPv4 packet");
            out[..2].copy_from_slice(&[0x45, fields.tos]);
            out[2..4].copy_from_slice(&total.to_be_bytes());
            out[4..6].copy_from_slice(&fields.id.to_be_bytes());
            out[6..12].copy_from_slice(&[
                if fields.dont_fragment { 0x40 } else { 0 },
                0,
                fields.ttl,
                protocol,
                0,
                0,
            ]);
            out[12..16].copy_from_slice(&s.octets());
            out[16..20].copy_from_slice(&d.octets());
            set_header_checksum(out);
        }
        (IpAddr::V6(s), IpAddr::V6(d)) => {
            let len = u16::try_from(payload).expect("a payload that fits one IPv6 packet");
            out[..4].copy_from_slice(&[0x60 | fields.tos >> 4, fields.tos << 4, 0, 0]);
            out[4..6].copy_from_slice(&len.to_be_bytes());
            out[6..8].copy_from_slice(&[protocol, fields.ttl]);
            out[8..24].copy_from_slice(&s.octets());
            out[24..40].copy_from_slice(&d.octets());
        }
        _ => panic!("an IP packet from {src} to {dst}: the addresses are of two families"),
    }
}

/// Build an IPv4 packet carrying typed options. `dst` is the wire destination;
/// callers constructing transport checksums use the final destination when a
/// source route is present. The header length and checksum include the options.
pub fn packet_with_ipv4_options(
    src: Ipv4Addr,
    dst: Ipv4Addr,
    protocol: u8,
    fields: Fields,
    options: &[Ipv4Option],
    payload: &[u8],
) -> Result<Packet, Ipv4OptionsError> {
    let options = encode_ipv4_options(options)?;
    let header_len = 20 + options.len().div_ceil(4) * 4;
    let total = u16::try_from(header_len + payload.len()).map_err(|_| Ipv4OptionsError::TooLong)?;
    let mut p = vec![0; header_len];
    p[0] = 0x40 | (header_len / 4) as u8;
    p[1] = fields.tos;
    p[2..4].copy_from_slice(&total.to_be_bytes());
    p[4..6].copy_from_slice(&fields.id.to_be_bytes());
    p[6] = if fields.dont_fragment { 0x40 } else { 0 };
    p[8] = fields.ttl;
    p[9] = protocol;
    p[12..16].copy_from_slice(&src.octets());
    p[16..20].copy_from_slice(&dst.octets());
    p[20..20 + options.len()].copy_from_slice(&options);
    set_header_checksum(&mut p);
    p.extend_from_slice(payload);
    Ok(Packet::new(p))
}

/// What a router hop did to a packet's TTL or hop limit, from [`hop`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hop {
    /// Lowered by one: forward the packet.
    Forward,
    /// It was 0 or 1, so the packet must not be forwarded (RFC 1812
    /// 5.3.1, RFC 8200 section 3).
    Expired,
    /// Neither IPv4 nor IPv6, or too short to hold the field.
    NotIp,
}

/// Lowers the TTL (IPv4, updating the header checksum as RFC 1624 does) or
/// the hop limit (IPv6) of `packet` by one, as a router does for each hop.
/// An expired packet is left as it was.
pub fn hop(packet: &mut [u8]) -> Hop {
    match version(packet) {
        Some(4) if packet.len() >= 20 => {
            let ttl = packet[8];
            if ttl <= 1 {
                return Hop::Expired;
            }
            let old = u16::from_be_bytes([ttl, packet[9]]);
            let new = u16::from_be_bytes([ttl - 1, packet[9]]);
            packet[8] = ttl - 1;
            // HC' = ~(~HC + ~m + m')
            let hc = u16::from_be_bytes([packet[10], packet[11]]);
            let c = checksum::update(hc, old, new);
            packet[10..12].copy_from_slice(&c.to_be_bytes());
            Hop::Forward
        }
        Some(6) if packet.len() >= 40 => {
            if packet[7] <= 1 {
                return Hop::Expired;
            }
            packet[7] -= 1;
            Hop::Forward
        }
        _ => Hop::NotIp,
    }
}

#[cfg(kani)]
#[path = "../../../verification/packet-udp/kani/ip_header.rs"]
mod proofs;

/// Bounded proofs that reassembly holds no more than it counts, with every
/// allocation counted, run with `cargo kani -Z stubbing -Z c-ffi -Z mem-predicates`.
#[cfg(kani)]
#[path = "../../../verification/packet-udp/kani/resources.rs"]
mod resource_proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::test_support::rounds;

    #[test]
    fn fragment_storage_is_admitted_before_it_is_copied() {
        use fictionet_buf::Audit;
        let cost = Reassembly::ROOTS + PARTIAL_COST + PIECE_COST + 20 + 16;
        let budget = fictionet::Budget::new(cost - 1);
        let mut reassembly = Reassembly::new(budget.clone());
        assert!(matches!(
            reassembly.push(frag4(1, 0, 16, true), at(0)),
            Intake::Waiting
        ));
        assert!(reassembly.partial.is_empty());
        assert!(reassembly.by_expiry.is_empty());
        assert_eq!(budget.used(), 0);
        let mut held = fictionet_buf::Held::new();
        reassembly.audit(&mut held);
        held.accounts_for(&budget).unwrap();

        let budget = fictionet::Budget::new(cost);
        let mut reassembly = Reassembly::new(budget.clone());
        assert!(matches!(
            reassembly.push(frag4(1, 0, 16, true), at(0)),
            Intake::Waiting
        ));
        assert_eq!(budget.used(), cost);
        let mut held = fictionet_buf::Held::new();
        reassembly.audit(&mut held);
        held.accounts_for(&budget).unwrap();
        // No room remains for another table entry or copied fragment.
        assert!(matches!(
            reassembly.push(frag4(2, 0, 16, true), at(0)),
            Intake::Waiting
        ));
        assert_eq!(reassembly.partial.len(), 1);
        assert_eq!(budget.used(), cost);
        drop(reassembly);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn completed_and_expired_packets_carry_their_own_payments() {
        use fictionet_buf::Audit;
        for complete in [false, true] {
            let budget = fictionet::Budget::new(64 << 10);
            let mut reassembly = Reassembly::new(budget.clone());
            assert!(matches!(
                reassembly.push(frag4(1, 0, 16, true), at(0)),
                Intake::Waiting
            ));
            let output = if complete {
                let Intake::Whole(packet) = reassembly.push(frag4(1, 16, 8, false), at(1)) else {
                    panic!("a complete packet");
                };
                packet
            } else {
                reassembly.expire(at(31));
                let mut held = fictionet_buf::Held::new();
                reassembly.audit(&mut held);
                held.accounts_for(&budget).unwrap();
                reassembly
                    .take_expired()
                    .expect("the first fragment is quoted")
            };
            assert_eq!(reassembly.counted(), 0);
            assert_eq!(budget.used(), output.capacity());
            let mut held = fictionet_buf::Held::new();
            reassembly.audit(&mut held);
            output.audit(&mut held);
            held.accounts_for(&budget).unwrap();
            drop(output);
            assert_eq!(budget.used(), 0);
        }
    }

    /// An IPv4 header with a correct checksum, from `src` to `dst`, for
    /// `payload_len` bytes of `proto` after `options` (a multiple of 4
    /// bytes).
    fn v4_header(
        proto: u8,
        src: Ipv4Addr,
        dst: Ipv4Addr,
        id: u16,
        options: &[u8],
        payload_len: usize,
    ) -> Vec<u8> {
        let fields = Fields {
            id,
            dont_fragment: false,
            ..Fields::default()
        };
        let mut h = packet_with(src.into(), dst.into(), proto, fields, &[]).into_vec();
        h.extend_from_slice(options);
        h[0] = 0x40 | (h.len() / 4) as u8;
        let total = (h.len() + payload_len) as u16;
        h[2..4].copy_from_slice(&total.to_be_bytes());
        set_header_checksum(&mut h);
        h
    }

    /// IPv4 fragment of a packet with identification `id`: `len` data bytes
    /// at `offset`.
    fn frag4(id: u16, offset: usize, len: usize, more: bool) -> Chunk {
        frag4_of(id, offset, &vec![0xab; len], more)
    }

    /// The same, with `data` as the data.
    fn frag4_of(id: u16, offset: usize, data: &[u8], more: bool) -> Chunk {
        let mut h = v4_header(
            protocol::UDP,
            Ipv4Addr::new(10, 0, 0, 2),
            Ipv4Addr::new(1, 1, 1, 1),
            id,
            &[],
            data.len(),
        );
        let flags: u16 = if more { 0x2000 } else { 0 };
        h[6..8].copy_from_slice(&((offset / 8) as u16 | flags).to_be_bytes());
        set_header_checksum(&mut h[..20]);
        h.extend_from_slice(data);
        Chunk::unpaid(h)
    }

    /// How many packets are being put back together, not counting the
    /// dropped ones that wait to expire.
    fn live(r: &Reassembly) -> usize {
        r.partial.values().filter(|p| !p.dead).count()
    }

    fn at(secs: u64) -> Instant {
        Instant::from_since_start(Duration::from_secs(secs))
    }

    #[test]
    fn address_rules_distinguish_local_and_reserved_space() {
        let unreachable = SPECIAL_PURPOSE
            .iter()
            .filter(|(_, reachable)| !reachable)
            .map(|(block, _)| *block);
        let reserved = RESERVED_RANGES.iter().copied();
        for (range, is_reserved) in reserved
            .map(|r| (r, true))
            .chain(unreachable.map(|r| (r, false)))
        {
            for address in [range.addr, range.last()] {
                if !is_reserved {
                    assert!(non_public_address(address), "{address}");
                    continue;
                }
                assert!(reserved_address(address), "{address}");
                assert!(non_public_address(address), "{address}");
                if let IpAddr::V4(address) = address {
                    let mapped = address.to_ipv6_mapped().into();
                    assert!(reserved_address(mapped), "{mapped}");
                    assert!(non_public_address(mapped), "{mapped}");
                }
            }
        }
        // Private, loopback, link-local and unique local space, multicast,
        // and IPv6 outside global unicast are no public host's, but are not
        // reserved.
        for address in [
            "10.0.0.1",
            "172.31.255.255",
            "192.168.1.1",
            "127.0.0.1",
            "169.254.0.1",
            "::ffff:10.0.0.1",
            "fc00::1",
            "fdff::1",
            "::1",
            "fe80::1",
            "224.0.0.1",
            "0.0.0.1",
            "ff02::1",
            "fe7f:ffff::1",
            "fec0::1",
            "fbff::1",
            "fe00::1",
        ] {
            let address = address.parse().unwrap();
            assert!(!reserved_address(address), "{address}");
            assert!(non_public_address(address), "{address}");
        }
        for address in [
            "104.18.0.1",
            "104.19.255.254",
            "2606:4700:100::1",
            "172.15.255.255",
            "172.32.0.0",
            "100.63.255.255",
            "100.128.0.0",
            "169.253.255.255",
            "169.255.0.0",
            "192.0.0.9",
            "2001:4:112::1",
            "::ffff:104.18.0.1",
        ] {
            let address = address.parse().unwrap();
            assert!(!reserved_address(address), "{address}");
            assert!(!non_public_address(address), "{address}");
        }
    }

    #[test]
    fn unfinished_packets_time_out() {
        let mut r = Reassembly::default();
        let first = frag4(1, 0, 16, true);
        assert!(r.reassemble(first.clone(), at(0)).unwrap().is_none());
        assert_eq!(r.next_expiry(), Some(at(30)));
        r.expire(at(29));
        assert_eq!(r.partial.len(), 1);
        r.expire(at(30));
        assert!(r.partial.is_empty());
        // What is left counted is the first fragment, kept for the Time
        // Exceeded answer until taken.
        assert_eq!(r.size, first.len() + EXPIRED_COST);
        assert_eq!(r.take_expired(), Some(first));
        assert_eq!(r.size, 0);
        // The rest alone does not make a packet: the first fragment is gone.
        assert!(
            r.reassemble(frag4(1, 16, 8, false), at(31))
                .unwrap()
                .is_none()
        );
        // Within the time, both halves make one.
        assert!(
            r.reassemble(frag4(2, 0, 16, true), at(40))
                .unwrap()
                .is_none()
        );
        let whole = r
            .reassemble(frag4(2, 16, 8, false), at(69))
            .unwrap()
            .expect("a whole packet");
        assert_eq!(whole.len(), 20 + 24);
        assert_eq!(checksum(&whole[..20]), 0);
    }

    /// A fragment that comes once its packet's time is up does not complete
    /// it, even when nothing has called `expire` since: the IP layer's
    /// driver hands a packet in before it fires the layer's timer.
    #[test]
    fn a_late_fragment_completes_nothing_before_expire_runs() {
        let mut r = Reassembly::default();
        assert!(
            r.reassemble(frag4(3, 0, 16, true), at(0))
                .unwrap()
                .is_none()
        );
        assert!(
            r.reassemble(frag4(3, 16, 8, false), at(30))
                .unwrap()
                .is_none()
        );
        r.check();
        // The late fragment starts a packet of its own, which waits.
        assert_eq!(r.next_expiry(), Some(at(60)));
    }

    /// A packet that times out keeps its first fragment, as it came, for
    /// the Time Exceeded answer (RFC 1122 section 3.3.2), counted until
    /// taken. One without its first fragment, and one dropped for an
    /// overlap, keep nothing.
    #[test]
    fn a_timed_out_packet_keeps_its_first_fragment_until_taken() {
        let mut r = Reassembly::default();
        let first = frag4(1, 0, 16, true);
        assert!(r.reassemble(first.clone(), at(0)).unwrap().is_none());
        assert!(
            r.reassemble(frag4(1, 24, 8, false), at(1))
                .unwrap()
                .is_none()
        );
        // No first fragment.
        assert!(
            r.reassemble(frag4(2, 16, 8, false), at(2))
                .unwrap()
                .is_none()
        );
        // Dropped for an overlap.
        assert!(
            r.reassemble(frag4(3, 0, 16, true), at(3))
                .unwrap()
                .is_none()
        );
        assert!(r.reassemble(frag4(3, 8, 16, true), at(3)).is_err());
        let before = r.size;
        r.expire(at(40));
        r.check();
        assert!(r.partial.is_empty());
        assert!(r.size <= before);
        let taken = r.take_expired().expect("the first fragment");
        assert_eq!(taken, first);
        assert!(r.take_expired().is_none());
        assert_eq!(r.size, 0);
        r.check();
        // The answer to it comes from the destination, quoting it.
        let answer = reassembly_time_exceeded(&taken).expect("an answer");
        let h = Header::parse_whole(&answer).unwrap();
        assert_eq!(
            (h.src, h.dst),
            (destination(&first).unwrap(), source(&first).unwrap())
        );
        let icmp = h.payload(&answer);
        assert_eq!((icmp[0], icmp[1]), (11, 1));
        assert_eq!(&icmp[8..], &first[..]);
    }

    #[test]
    fn waiting_fragments_are_capped() {
        let mut r = Reassembly::default();
        // 600 unfinished packets of 8,000 bytes is more than 4 MiB.
        for id in 0..600u16 {
            let t = Instant::from_since_start(Duration::from_millis(id as u64));
            assert!(r.reassemble(frag4(id, 0, 8000, true), t).unwrap().is_none());
            r.check();
        }
        assert!(r.partial.len() < 600);
        // The oldest went first.
        assert!(!r.partial.contains_key(&Key::V4 {
            src: Ipv4Addr::new(10, 0, 0, 2),
            dst: Ipv4Addr::new(1, 1, 1, 1),
            id: 0,
            proto: protocol::UDP
        }));
    }

    #[test]
    fn tiny_fragments_count_their_bookkeeping() {
        let mut r = Reassembly::default();
        // 8-byte fragments of 200,000 different packets: far more memory
        // than their bytes, so the cap holds them to a few thousand.
        for i in 0..rounds(200_000) {
            let t = Instant::from_since_start(Duration::from_micros(i as u64));
            let mut f = frag4((i % 65_536) as u16, 0, 8, true);
            let bytes = f.get_mut().expect("a new fragment is unique");
            bytes[15] = (i / 65_536) as u8; // another source for each round of ids
            set_header_checksum(&mut bytes[..20]);
            assert!(r.reassemble(f, t).unwrap().is_none());
            assert!(r.size <= MAX_WAITING);
        }
        assert!(r.partial.len() < MAX_WAITING / PARTIAL_COST);
        assert_eq!(r.partial.len(), r.by_expiry.len());
        // The ones left are the newest, and they expire in order.
        let left = r.partial.len();
        let first = r.next_expiry().unwrap();
        r.expire(first);
        assert_eq!(r.partial.len(), r.by_expiry.len());
        r.expire(at(1_000));
        assert!(r.partial.is_empty() && r.by_expiry.is_empty());
        r.check();
        // Each was a first fragment, kept for its Time Exceeded answer and
        // counted until taken; taking them all leaves nothing counted.
        let kept: usize = r.expired.values().map(|p| p.len() + EXPIRED_COST).sum();
        assert_eq!(r.size, kept);
        let mut taken = 0;
        while let Some(p) = r.take_expired() {
            let f = Header::parse(&p).unwrap().fragment.unwrap();
            assert!(f.offset == 0 && f.more);
            taken += 1;
        }
        assert_eq!(taken, left);
        assert_eq!(r.size, 0);
    }

    #[test]
    fn fragments_in_any_order_make_one_packet() {
        let mut r = Reassembly::default();
        // The last first, then the middle ones backward, then the first.
        assert!(
            r.reassemble(frag4(9, 64, 5, false), at(0))
                .unwrap()
                .is_none()
        );
        for k in (1..8).rev() {
            assert!(
                r.reassemble(frag4(9, k * 8, 8, true), at(0))
                    .unwrap()
                    .is_none()
            );
        }
        r.check();
        let whole = r
            .reassemble(frag4(9, 0, 8, true), at(0))
            .unwrap()
            .expect("a whole packet");
        assert_eq!(whole.len(), 20 + 69);
        assert!(r.partial.is_empty() && r.by_expiry.is_empty());
        assert_eq!(r.size, 0);
    }

    /// Fragments whose data ends at the last offset an IPv4 header can
    /// name, behind a first fragment with 40 bytes of options: 65,595
    /// bytes in all, more than an IP packet can hold. Found while writing
    /// the `ip_reassembly` fuzz target: the length field wrapped around.
    #[test]
    fn a_whole_packet_longer_than_ip_allows_is_dropped() {
        let mut r = Reassembly::default();
        let mut offset = 0;
        while offset < 65_535 {
            let len = 1480.min(65_535 - offset);
            let more = offset + len < 65_535;
            let options: &[u8] = if offset == 0 { &[1; 40] } else { &[] };
            let src = Ipv4Addr::new(10, 0, 0, 2);
            let mut h = v4_header(
                protocol::UDP,
                src,
                Ipv4Addr::new(1, 1, 1, 1),
                7,
                options,
                len,
            );
            let flags: u16 = if more { 0x2000 } else { 0 };
            h[6..8].copy_from_slice(&((offset / 8) as u16 | flags).to_be_bytes());
            let ihl = h.len();
            set_header_checksum(&mut h[..ihl]);
            h.extend(std::iter::repeat_n(0xab, len));
            assert_eq!(
                r.reassemble(Chunk::unpaid(h), at(0)),
                if more { Ok(None) } else { Err(()) },
                "a packet of {} bytes came out",
                40 + 20 + offset + len
            );
            offset += len;
        }
        assert!(r.partial.is_empty());
        assert_eq!(r.size, 0);
    }

    /// The same for IPv6: extension headers before the fragment header
    /// count toward the 65,535 bytes of payload too.
    #[test]
    fn a_whole_ipv6_packet_longer_than_ip_allows_is_dropped() {
        let mut r = Reassembly::default();
        let mut offset = 0;
        while offset < 65_535 {
            let len = 1448.min(65_535 - offset);
            let more = offset + len < 65_535;
            // A destination options header (16 bytes), then the fragment
            // header, then the data.
            let mut p = vec![0x60, 0, 0, 0];
            p.extend_from_slice(&((16 + 8 + len) as u16).to_be_bytes());
            p.extend_from_slice(&[60, 64]);
            p.extend_from_slice(&[0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]);
            p.extend_from_slice(&[0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
            p.extend_from_slice(&[
                protocol::FRAGMENT,
                1,
                1,
                12,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            ]);
            p.push(protocol::UDP);
            p.push(0);
            p.extend_from_slice(&(offset as u16 | more as u16).to_be_bytes());
            p.extend_from_slice(&9u32.to_be_bytes());
            p.extend(std::iter::repeat_n(0xab, len));
            assert_eq!(
                r.reassemble(Chunk::unpaid(p), at(0)),
                if more { Ok(None) } else { Err(()) },
                "a packet came out at offset {offset}"
            );
            offset += len;
        }
        assert!(r.partial.is_empty());
        assert_eq!(r.size, 0);
    }

    /// A world that keeps an end it never reads does not keep every
    /// packet the agent sends there.
    #[test]
    fn an_end_never_read_holds_at_most_its_queue() {
        let result = fictionet::block_on(fictionet::run(
            fictionet::Seed::random(),
            |fcx| async move {
                let (mut raw, side) = fictionet::pair();
                let (_tcp, _udp, _icmp, other) = split_protocols(&fcx, side);
                // 20 MiB of protocol 99, which goes to `other`.
                for _ in 0..20 * 1024 {
                    let h = v4_header(
                        99,
                        Ipv4Addr::new(10, 0, 0, 2),
                        Ipv4Addr::new(10, 0, 0, 1),
                        0,
                        &[],
                        1000,
                    );
                    let mut p = h;
                    p.extend_from_slice(&[0; 1000]);
                    raw.send(Packet::new(p));
                    fcx.yield_now().await?;
                }
                assert!(other.queued() <= QUEUE, "{} bytes wait", other.queued());
                assert!(other.queued() > QUEUE / 2, "{} bytes wait", other.queued());
                Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
            },
        ));
        assert_eq!(result.unwrap_err().to_string(), "done");
    }

    #[test]
    fn bad_fragments_are_dropped() {
        let mut r = Reassembly::default();
        // Not a multiple of 8 with more to come.
        assert!(r.reassemble(frag4(3, 0, 13, true), at(0)).is_err());
        assert!(r.partial.is_empty());
        // Past 65,535 bytes: nothing is kept for a packet not yet started.
        assert!(r.reassemble(frag4(4, 65_528, 16, false), at(0)).is_err());
        assert!(r.partial.is_empty());
        // Two different lengths for one packet.
        assert!(
            r.reassemble(frag4(5, 16, 8, false), at(0))
                .unwrap()
                .is_none()
        );
        assert!(r.reassemble(frag4(5, 32, 8, false), at(0)).is_err());
        assert_eq!(live(&r), 0);
        // What is left of it is its bookkeeping, until it expires.
        assert_eq!(r.size, PARTIAL_COST);
        r.check();
        r.expire(at(30));
        assert!(r.partial.is_empty() && r.by_expiry.is_empty());
        assert_eq!(r.size, 0);
        // Truncated packets are not fragments and pass through as they are.
        let cut = frag4(6, 0, 16, true).slice(0..30);
        assert_eq!(r.reassemble(cut.clone(), at(0)), Ok(Some(cut)));
    }

    #[test]
    fn conflicting_copies_drop_the_packet_until_it_expires() {
        let mut r = Reassembly::default();
        let first = [1u8; 16];
        let mut other = first;
        other[8] = 2;
        // The same place, other bytes: an overlap (RFC 5722).
        assert!(
            r.reassemble(frag4_of(1, 0, &first, true), at(0))
                .unwrap()
                .is_none()
        );
        assert!(r.reassemble(frag4_of(1, 0, &other, true), at(0)).is_err());
        assert_eq!(live(&r), 0);
        // Its later fragments cannot start it again.
        assert!(r.reassemble(frag4_of(1, 0, &first, true), at(10)).is_err());
        assert!(r.reassemble(frag4(1, 16, 8, false), at(10)).is_err());
        assert_eq!(live(&r), 0);
        // Once its time is up, the identification can be used again.
        r.expire(at(30));
        assert!(r.partial.is_empty());
        assert!(
            r.reassemble(frag4_of(1, 0, &first, true), at(31))
                .unwrap()
                .is_none()
        );
        let whole = r
            .reassemble(frag4(1, 16, 8, false), at(31))
            .unwrap()
            .expect("a whole packet");
        assert_eq!(&whole[20..36], &first);
        // An exact copy is ignored.
        assert!(
            r.reassemble(frag4_of(2, 0, &first, true), at(40))
                .unwrap()
                .is_none()
        );
        assert!(
            r.reassemble(frag4_of(2, 0, &first, true), at(40))
                .unwrap()
                .is_none()
        );
        assert!(
            r.reassemble(frag4(2, 16, 8, false), at(40))
                .unwrap()
                .is_some()
        );
    }

    /// Fragments that run past 65,535 bytes keep nothing, however many
    /// packets they name.
    #[test]
    fn fragments_too_long_for_ip_keep_nothing() {
        let mut r = Reassembly::default();
        for id in 0..rounds(20_000) {
            assert!(
                r.reassemble(frag4(id as u16, 65_528, 16, false), at(0))
                    .is_err()
            );
        }
        assert!(r.partial.is_empty());
        assert_eq!(r.size, 0);
        // Dead entries count against the cap like any other.
        for id in 0..rounds(40_000) {
            let mut first = frag4_of((id % 65_536) as u16, 0, &[1; 16], true);
            let bytes = first.get_mut().expect("a new fragment is unique");
            bytes[15] = (id / 65_536) as u8 + 1;
            set_header_checksum(&mut bytes[..20]);
            let mut other = first.clone();
            other.make_mut(&fictionet::Budget::unlimited()).unwrap()[28] ^= 1;
            assert!(r.reassemble(first, at(0)).unwrap().is_none());
            assert!(r.reassemble(other, at(0)).is_err());
            if id % 4_000 == 0 {
                r.check();
            }
        }
        r.check();
    }

    /// A copy of a fragment with the same bytes but another "more
    /// fragments" flag is not a copy: it says the packet ends somewhere
    /// else.
    #[test]
    fn a_copy_with_another_more_flag_drops_the_packet() {
        for last_first in [false, true] {
            let mut r = Reassembly::default();
            let (a, b) = if last_first {
                (false, true)
            } else {
                (true, false)
            };
            assert!(
                r.reassemble(frag4_of(1, 8, &[2; 8], a), at(0))
                    .unwrap()
                    .is_none()
            );
            assert!(r.reassemble(frag4_of(1, 8, &[2; 8], b), at(0)).is_err());
            assert!(
                r.reassemble(frag4_of(1, 0, &[1; 8], true), at(0)).is_err(),
                "last first: {last_first}"
            );
            assert!(
                r.reassemble(frag4_of(1, 16, &[3; 8], false), at(0))
                    .is_err(),
                "last first: {last_first}"
            );
            assert_eq!(live(&r), 0);
            r.check();
        }
        // A true copy of the last fragment is still ignored.
        let mut r = Reassembly::default();
        assert!(
            r.reassemble(frag4_of(1, 8, &[2; 8], false), at(0))
                .unwrap()
                .is_none()
        );
        assert!(
            r.reassemble(frag4_of(1, 8, &[2; 8], false), at(0))
                .unwrap()
                .is_none()
        );
        assert!(
            r.reassemble(frag4_of(1, 0, &[1; 8], true), at(0))
                .unwrap()
                .is_some()
        );
    }

    // The IPv6 extension-header chain

    const SRC: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2);
    const DST: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1);

    /// An IPv6 packet from `SRC` to `DST` whose first header is `next`.
    fn v6(next: u8, payload: &[u8]) -> Vec<u8> {
        let mut p = vec![0x60, 0, 0, 0];
        p.extend_from_slice(&(payload.len() as u16).to_be_bytes());
        p.extend_from_slice(&[next, 64]);
        p.extend_from_slice(&SRC.octets());
        p.extend_from_slice(&DST.octets());
        p.extend_from_slice(payload);
        p
    }

    /// `headers` in front of 8 bytes of UDP.
    fn chained(next: u8, headers: &[&[u8]]) -> Vec<u8> {
        let mut payload: Vec<u8> = headers.concat();
        payload.extend_from_slice(&[0, 1, 0, 2, 0, 8, 0, 0]);
        v6(next, &payload)
    }

    fn checked(p: &[u8]) -> Result<Chain, Reject> {
        chain6(p, Walk::Check)
    }

    fn problem(code: u8, pointer: u32) -> Result<Chain, Reject> {
        Err(Reject::Problem { code, pointer })
    }

    #[test]
    fn headers_that_ask_nothing_are_walked() {
        let plain = v6(protocol::UDP, &[0; 8]);
        assert_eq!(
            checked(&plain),
            Ok(Chain {
                proto: protocol::UDP,
                upper: 40,
                proto_at: 6,
                frag: None,
                end: 48,
                length: 48
            })
        );
        // An Authentication header is read past.
        let ah = chained(protocol::AUTH, &[&[17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]);
        assert_eq!(
            checked(&ah).map(|c| (c.proto, c.upper)),
            Ok((protocol::UDP, 52))
        );
        // Hop-by-Hop with PadN, a Routing header with no segments left, and
        // Destination Options with an unknown option to skip and Pad1.
        let p = chained(
            0,
            &[
                &[43, 0, 1, 4, 0, 0, 0, 0],
                &[60, 0, 250, 0, 0, 0, 0, 0],
                &[17, 0, 0x1e, 3, 9, 9, 9, 0],
            ],
        );
        assert_eq!(
            checked(&p),
            Ok(Chain {
                proto: protocol::UDP,
                upper: 64,
                proto_at: 56,
                frag: None,
                end: 72,
                length: 72
            })
        );
        let stripped = strip_extension_headers(&p).unwrap().unwrap();
        assert_eq!(stripped, v6(protocol::UDP, &[0, 1, 0, 2, 0, 8, 0, 0]));
        assert_eq!(strip_extension_headers(&plain), Ok(None));
    }

    #[test]
    fn headers_a_host_must_refuse_are_refused() {
        // Unknown options, by their two high bits.
        assert_eq!(
            checked(&chained(60, &[&[17, 0, 0x40, 0, 0, 0, 0, 0]])),
            Err(Reject::Discard)
        );
        assert_eq!(
            checked(&chained(60, &[&[17, 0, 0x80, 0, 0, 0, 0, 0]])),
            problem(2, 42)
        );
        assert_eq!(
            checked(&chained(0, &[&[17, 0, 1, 0, 0xc2, 0, 0, 0]])),
            problem(2, 44)
        );
        // A Routing header with segments left, of any type.
        for kind in [0, 2, 3, 4, 250] {
            assert_eq!(
                checked(&chained(43, &[&[17, 0, kind, 1, 0, 0, 0, 0]])),
                problem(0, 42)
            );
        }
        // Hop-by-Hop anywhere but first, even cut short.
        assert_eq!(
            checked(&chained(
                60,
                &[&[0, 0, 0, 0, 0, 0, 0, 0], &[17, 0, 0, 0, 0, 0, 0, 0]]
            )),
            problem(1, 40)
        );
        assert_eq!(
            checked(&v6(60, &[0, 0, 0, 0, 0, 0, 0, 0, 17])),
            problem(1, 40)
        );
        // An option that runs past its header, and headers that run past
        // the packet.
        assert_eq!(
            checked(&chained(60, &[&[17, 0, 1, 5, 0, 0, 0, 0]])),
            Err(Reject::Discard)
        );
        assert_eq!(
            checked(&v6(60, &[17, 1, 0, 0, 0, 0, 0, 0])),
            Err(Reject::Discard)
        );
        assert_eq!(checked(&v6(43, &[17, 0, 0, 0])), Err(Reject::Discard));
        assert_eq!(
            checked(&v6(protocol::FRAGMENT, &[17, 0, 0, 0])),
            Err(Reject::Discard)
        );
        // A length field longer than the bytes present.
        let mut cut = v6(protocol::UDP, &[0; 8]);
        cut.truncate(44);
        assert_eq!(checked(&cut), Err(Reject::Discard));
    }

    #[test]
    fn fragments_are_noted_and_not_stripped() {
        // A first fragment: the walk goes on past it.
        let first = chained(
            protocol::FRAGMENT,
            &[&[60, 0, 0, 1, 0, 0, 0, 7], &[17, 0, 0, 0, 0, 0, 0, 0]],
        );
        let chain = checked(&first).unwrap();
        assert_eq!(
            (chain.proto, chain.upper, chain.frag),
            (protocol::UDP, 56, Some((40, 6)))
        );
        assert_eq!(
            Header::check(&first).unwrap().fragment,
            Some(Fragment {
                id: 7,
                offset: 0,
                more: true
            })
        );
        // A later fragment: the walk stops at it.
        let later = chained(protocol::FRAGMENT, &[&[60, 0, 0, 16, 0, 0, 0, 7]]);
        let chain = checked(&later).unwrap();
        assert_eq!((chain.proto, chain.upper), (protocol::DEST_OPTIONS, 48));
        assert_eq!(
            Header::check(&later).unwrap().fragment,
            Some(Fragment {
                id: 7,
                offset: 16,
                more: false
            })
        );
        assert_eq!(strip_extension_headers(&first), Err(Reject::Discard));
        assert_eq!(Header::parse_whole(&first), None);
        // A second fragment header: refused by a host, read past otherwise.
        let twice = chained(
            protocol::FRAGMENT,
            &[&[44, 0, 0, 1, 0, 0, 0, 7], &[17, 0, 0, 0, 0, 0, 0, 7]],
        );
        assert_eq!(checked(&twice), Err(Reject::Discard));
        assert_eq!(
            Header::parse(&twice).map(|h| (h.protocol, h.payload.start)),
            Some((protocol::UDP, 56))
        );
    }

    /// Before there was one walker, `Header::parse` and
    /// `Header::parse_truncated` read mobility (135), HIP (139), shim6 (140)
    /// and the experimental numbers (253, 254) as extension headers and
    /// walked past them, while `Header::parse_whole`, the protocol split and
    /// the attach binary read them as the upper-layer protocol. So the
    /// sandbox filter took a mobility header in front of UDP for UDP, and
    /// the world's stack for protocol 135. Every reader now agrees.
    #[test]
    fn every_reader_walks_the_same_chain() {
        for next in [135, 139, 140, 253, 254] {
            let p = v6(
                next,
                &[protocol::UDP, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 8, 0, 0],
            );
            let read = |h: Option<Header>| h.map(|h| (h.protocol, h.payload.start));
            assert_eq!(
                read(Header::parse(&p)),
                Some((next, 40)),
                "parse, next header {next}"
            );
            assert_eq!(
                read(Header::parse_truncated(&p)),
                Some((next, 40)),
                "parse_truncated, next header {next}"
            );
            assert_eq!(
                read(Header::parse_truncated(&p[..44])),
                Some((next, 40)),
                "cut short, next header {next}"
            );
            assert_eq!(
                read(Header::check(&p).ok()),
                Some((next, 40)),
                "check, next header {next}"
            );
            assert_eq!(
                read(Header::parse_whole(&p)),
                Some((next, 40)),
                "parse_whole, next header {next}"
            );
            assert_eq!(
                Sort::of(&p),
                Sort::Other(next),
                "the split, next header {next}"
            );
        }
        // A chain cut short reads as "no next header" only to the reader
        // that allows it.
        let cut = chained(60, &[&[17, 1, 0, 0, 0, 0, 0, 0]]);
        assert_eq!(
            Header::parse_truncated(&cut[..44]).map(|h| h.protocol),
            Some(protocol::NONE)
        );
        assert_eq!(Header::parse(&cut[..44]), None);
    }

    /// A header read from a packet cut short still gives the length the
    /// packet had, so a reader can tell it was cut without reading again.
    #[test]
    fn a_header_read_from_a_cut_packet_keeps_the_packet_length() {
        // Each packet with the length of its fixed header: an IPv6 cut
        // inside its Destination Options header is read too.
        let whole = [
            (
                packet(
                    "10.0.0.2".parse().unwrap(),
                    "10.0.0.1".parse().unwrap(),
                    protocol::UDP,
                    &[7; 30],
                )
                .to_vec(),
                20,
            ),
            (
                chained(60, &[&[17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]),
                40,
            ),
        ];
        for (p, fixed) in whole {
            let read = Header::parse(&p).expect("a whole packet");
            assert_eq!(read.length, p.len());
            for held in fixed..=p.len() {
                let cut = Header::parse_truncated(&p[..held]).expect("a whole header");
                assert_eq!(cut.length, p.len(), "{held} of {} bytes", p.len());
                assert_eq!(
                    Header::parse(&p[..held]).is_some(),
                    cut.length <= held,
                    "{held} of {} bytes",
                    p.len()
                );
            }
        }
    }

    #[test]
    fn parameter_problems_follow_rfc_4443() {
        let bad = chained(43, &[&[17, 0, 250, 1, 0, 0, 0, 0]]);
        let reject = checked(&bad).unwrap_err();
        let answer = parameter_problem(&bad, reject)
            .expect("an answer")
            .into_vec();
        let ip = Header::parse(&answer).unwrap();
        assert_eq!(
            (ip.src, ip.dst, ip.protocol),
            (DST.into(), SRC.into(), protocol::ICMPV6)
        );
        let icmp = ip.payload(&answer);
        assert_eq!(&icmp[..2], &[4, 0]);
        assert_eq!(&icmp[4..8], &42u32.to_be_bytes());
        assert_eq!(&icmp[8..], &bad[..]);
        assert_eq!(
            transport_checksum(DST.into(), SRC.into(), protocol::ICMPV6, icmp),
            0
        );
        // Nothing for a silent discard, to a multicast address, from an
        // unspecified one, or for an ICMPv6 error.
        assert_eq!(parameter_problem(&bad, Reject::Discard), None);
        let mut multicast = bad.clone();
        multicast[24] = 0xff;
        assert_eq!(parameter_problem(&multicast, reject), None);
        let mut unspecified = bad.clone();
        unspecified[8..24].fill(0);
        assert_eq!(parameter_problem(&unspecified, reject), None);
        let error = v6(
            43,
            &[
                protocol::ICMPV6,
                0,
                250,
                1,
                0,
                0,
                0,
                0,
                1,
                4,
                0,
                0,
                0,
                0,
                0,
                0,
            ],
        );
        assert_eq!(
            parameter_problem(&error, checked(&error).unwrap_err()),
            None
        );
        // Nor for the first fragment of an ICMPv6 error, cut short (RFC
        // 7112): its type is there to read.
        let first = v6(
            protocol::FRAGMENT,
            &[protocol::ICMPV6, 0, 0, 1, 0, 0, 0, 9, 1, 4],
        );
        let reject = checked(&first).unwrap_err();
        assert_eq!(
            reject,
            Reject::Problem {
                code: 3,
                pointer: 0
            }
        );
        assert_eq!(parameter_problem(&first, reject), None);
        // An echo request cut short the same way is answered.
        let ping = v6(
            protocol::FRAGMENT,
            &[protocol::ICMPV6, 0, 0, 1, 0, 0, 0, 9, 128, 0],
        );
        assert!(parameter_problem(&ping, checked(&ping).unwrap_err()).is_some());
        // A big packet is quoted up to the minimum MTU.
        let mut big = chained(43, &[&[17, 0, 250, 1, 0, 0, 0, 0]]);
        big.resize(4000, 0);
        let len = (big.len() - 40) as u16;
        big[4..6].copy_from_slice(&len.to_be_bytes());
        assert_eq!(parameter_problem(&big, reject).unwrap().len(), 1280);
    }

    // Checksums and building

    /// RFC 1071 one 16-bit word at a time, as the copies of it did.
    fn reference_checksum(data: &[u8]) -> u16 {
        let mut sum = 0u64;
        for c in data.chunks(2) {
            sum += u64::from(u16::from_be_bytes([c[0], c.get(1).copied().unwrap_or(0)]));
        }
        while sum >> 16 != 0 {
            sum = (sum & 0xffff) + (sum >> 16);
        }
        !(sum as u16)
    }

    #[test]
    fn checksums_match_rfc_1071_at_every_length() {
        let data: Vec<u8> = (0..2000u32)
            .map(|i| (i.wrapping_mul(2_654_435_761) >> 13) as u8)
            .collect();
        for len in 0..data.len() {
            assert_eq!(
                checksum(&data[..len]),
                reference_checksum(&data[..len]),
                "{len} bytes"
            );
        }
        for split in (0..data.len()).step_by(2) {
            assert_eq!(
                fold(sum(sum(0, &data[..split]), &data[split..1999])),
                checksum(&data[..1999])
            );
        }
        assert_eq!(
            checksum(&[0xff; 65_536]),
            reference_checksum(&[0xff; 65_536])
        );
        // A pseudo-header is the addresses, the protocol and the length.
        let (s, d): (Ipv4Addr, Ipv4Addr) =
            ("10.0.0.2".parse().unwrap(), "10.0.0.1".parse().unwrap());
        let udp = [0, 1, 0, 2, 0, 9, 0, 0, 0xab];
        let pseudo = [&s.octets()[..], &d.octets(), &[0, 17, 0, 9], &udp].concat();
        assert_eq!(
            transport_checksum(s.into(), d.into(), protocol::UDP, &udp),
            reference_checksum(&pseudo)
        );
        assert_eq!(
            transport_checksum(s.into(), DST.into(), protocol::UDP, &udp),
            1
        );
    }

    #[test]
    fn pseudo_header_sums_match_wire_headers() {
        let endpoints = [
            Endpoints::V4 {
                source: "192.0.2.1".parse().unwrap(),
                destination: "198.51.100.2".parse().unwrap(),
            },
            Endpoints::V6 {
                source: "2001:db8::1234".parse().unwrap(),
                destination: "ff02::1".parse().unwrap(),
            },
        ];
        let prefix = [0xff; 8];
        for ends in endpoints {
            for protocol in [0, 17, 89, 103, 112, 255] {
                let lengths: &[u32] = match ends {
                    Endpoints::V4 { .. } => &[0, 8, 9, 65_535],
                    Endpoints::V6 { .. } => &[0, 8, 9, 65_535, 65_536, 0x1234_5678, u32::MAX],
                };
                for &len in lengths {
                    let mut header = match ends {
                        Endpoints::V4 {
                            source,
                            destination,
                        } => {
                            let len = u16::try_from(len).unwrap();
                            [
                                &source.octets()[..],
                                &destination.octets(),
                                &[0, protocol],
                                &len.to_be_bytes(),
                            ]
                            .concat()
                        }
                        Endpoints::V6 {
                            source,
                            destination,
                        } => [
                            &source.octets()[..],
                            &destination.octets(),
                            &len.to_be_bytes(),
                            &[0, 0, 0, protocol],
                        ]
                        .concat(),
                    };
                    header.extend_from_slice(&prefix);
                    // The covered length is independent of the bytes added.
                    // Both odd payloads and a nonzero starting sum work.
                    for payload in [&[][..], &[0xab][..], &[0xab, 0xcd, 0xef][..]] {
                        let acc = pseudo_header_sum(sum(0, &prefix), &ends, protocol, len as usize);
                        assert_eq!(
                            fold(sum(acc, payload)),
                            reference_checksum(&[&header[..], payload].concat()),
                            "{ends:?}, protocol {protocol}, length {len}, payload {payload:?}",
                        );
                    }
                }
                for payload in [&[][..], &[0xab][..], &[0xab, 0xcd, 0xef][..]] {
                    assert_eq!(
                        transport_checksum(ends.source(), ends.destination(), protocol, payload),
                        fold(sum(
                            pseudo_header_sum(0, &ends, protocol, payload.len()),
                            payload
                        )),
                    );
                }
            }
        }
    }

    #[test]
    fn built_packets_read_back() {
        let (s, d): (IpAddr, IpAddr) = ("10.0.0.2".parse().unwrap(), "10.0.0.1".parse().unwrap());
        let p = packet_with(
            s,
            d,
            protocol::UDP,
            Fields {
                ttl: 9,
                tos: 0x10,
                id: 7,
                dont_fragment: false,
            },
            &[1; 8],
        )
        .to_vec();
        assert_eq!(
            &p[..12],
            &[0x45, 0x10, 0, 28, 0, 7, 0, 0, 9, 17, p[10], p[11]]
        );
        assert_eq!(checksum(&p[..20]), 0);
        assert_eq!(
            Header::parse(&p),
            Some(Header {
                src: s,
                dst: d,
                protocol: protocol::UDP,
                payload: 20..28,
                length: 28,
                fragment: None
            })
        );
        let p = packet_with(
            SRC.into(),
            DST.into(),
            protocol::UDP,
            Fields {
                tos: 0xab,
                ..Fields::default()
            },
            &[1; 8],
        )
        .to_vec();
        assert_eq!(&p[..8], &[0x6a, 0xb0, 0, 0, 0, 8, 17, 64]);
        assert_eq!(
            (source(&p), destination(&p)),
            (Some(SRC.into()), Some(DST.into()))
        );
        // A router hop lowers the TTL and keeps the header checksum right.
        let mut p = packet(s, d, protocol::UDP, &[]).into_vec();
        assert_eq!(hop(&mut p), Hop::Forward);
        assert_eq!((p[8], checksum(&p)), (63, 0));
        p[8] = 1;
        assert_eq!(hop(&mut p), Hop::Expired);
        assert_eq!(hop(&mut [0x45; 10]), Hop::NotIp);
    }

    #[test]
    fn a_zero_checksum_means_none_only_over_ipv4() {
        let (v4a, v4b): (IpAddr, IpAddr) =
            ("10.0.0.2".parse().unwrap(), "10.0.0.1".parse().unwrap());
        let (v6a, v6b): (IpAddr, IpAddr) = (
            "2001:db8::2".parse().unwrap(),
            "2001:db8::1".parse().unwrap(),
        );
        let mut u = vec![0, 1, 0, 2, 0, 10, 0, 0, 0xab, 0xcd];
        assert!(udp_checksum_ok(v4a, v4b, &u));
        assert!(!udp_checksum_ok(v6a, v6b, &u));
        // Data whose sum, with the field zero, comes out as zero: over
        // IPv6, the field must say 0xffff.
        let w = (0..=u16::MAX)
            .find(|w| {
                u[8..10].copy_from_slice(&w.to_be_bytes());
                transport_checksum(v6a, v6b, protocol::UDP, &u) == 0
            })
            .expect("some data sums to zero");
        u[8..10].copy_from_slice(&w.to_be_bytes());
        assert!(!udp_checksum_ok(v6a, v6b, &u));
        u[6..8].copy_from_slice(&[0xff, 0xff]);
        assert!(udp_checksum_ok(v6a, v6b, &u));
        // A wrong checksum fails over both.
        u[6..8].copy_from_slice(&[0x12, 0x34]);
        assert!(!udp_checksum_ok(v6a, v6b, &u));
        assert!(!udp_checksum_ok(v4a, v4b, &u));
    }

    #[test]
    fn addresses_of_two_families_have_no_good_udp_checksum() {
        let v4: IpAddr = "10.0.0.2".parse().unwrap();
        let v6: IpAddr = "2001:db8::1".parse().unwrap();
        // A zero field means "no checksum" only over IPv4, and two families
        // have no pseudo-header at all, so no field is right for them.
        let u = [0, 1, 0, 2, 0, 8, 0, 0];
        assert!(udp_checksum_ok(v4, v4, &u));
        assert!(!udp_checksum_ok(v4, v6, &u));
        assert!(!udp_checksum_ok(v6, v4, &u));
    }

    #[test]
    fn a_host_takes_nothing_from_a_broadcast_or_multicast_source() {
        let dst: IpAddr = "10.0.0.1".parse().unwrap();
        let from = |src: &str| packet(src.parse().unwrap(), dst, protocol::UDP, &[0; 8]).to_vec();
        // RFC 1122 section 3.2.1.3: a host silently discards a datagram from
        // the limited broadcast address or a class D (multicast) address.
        for src in ["255.255.255.255", "224.0.0.1", "239.255.255.250"] {
            let p = from(src);
            assert!(Header::parse(&p).is_some(), "{src} is read");
            assert_eq!(Header::check(&p), Err(Reject::Discard), "{src}");
            assert_eq!(Header::parse_whole(&p), None, "{src}");
        }
        // The unspecified address is a host that does not know its address
        // yet, as a DHCP client, and is taken; so are other addresses.
        for src in ["0.0.0.0", "10.0.0.2", "223.255.255.255", "240.0.0.1"] {
            assert!(Header::check(&from(src)).is_ok(), "{src}");
        }
    }
}
