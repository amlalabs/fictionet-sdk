//! The IP layer: raw packets taken in as a host takes them, checked, and
//! sorted for the transports above; and captured copies read as a passive
//! observer reads them.
//!
//! [`IpLayer`] is a [layer](fictionet::stdlib::layer) with whole packets on
//! both sides. Below, it takes raw packets, each a [`Chunk`] of bytes from
//! the input path its endpoint owns. Above, it hands each whole packet a
//! host would take in to the transports as a [`CheckedIpPacket`]: the
//! bytes together with the header read from them and where the packet goes
//! ([`Sort`]). It does what
//! [`ip::split_protocols`]
//! promises, and that split now runs on it:
//!
//! - an IPv6 packet's extension headers are checked as RFC 8200 asks of the
//!   packet's destination ([`Header::check`]) and taken out, and a packet
//!   that fails is dropped, with the ICMPv6 Parameter Problem answer sent
//!   back down where the RFC asks for one;
//! - fragments are put back together ([`Reassembly`]), with its limits on
//!   overlap, size and waiting time, and the layer's timer is armed for
//!   when the oldest unfinished packet expires; one that expires after its
//!   first fragment came is answered with ICMP Time Exceeded, code 1, sent
//!   back down (RFC 1122 section 3.3.2, RFC 8200 section 4.5);
//! - a packet it cannot read, whose IPv4 header checksum is wrong, or whose
//!   fragments can never make a packet is dropped and reported
//!   ([`IpReport::Malformed`]), so it never reaches a transport;
//! - each packet is sorted by protocol, and an ICMP error goes to the
//!   transport of the packet it quotes ([`Sort::of`]).
//!
//! A transport layer sits above it with `Packets<CheckedIpPacket, Packet>` as
//! its lower port. It receives the packets whose [`CheckedIpPacket::sort`]
//! is its [`Transport`], ICMP errors quoting its packets included, and sends
//! whole IP packets it built down. The IP layer sends them on unchanged.
//! Everything after the IP header (the transport header, its checksum and
//! its ports) is the transport's to check.
//!
//! An endpoint serves one network. It owns its interface, its IP layer
//! and its transports, and a tunnel carrying another network feeds an
//! endpoint of its own (a [`Framed`] stream below a second `IpLayer`).
//! Where packets of several networks arrive together, [`NetworkInput`]
//! picks out one network's packets before they reach an IP layer, since
//! two networks' fragments may share addresses and identification.
//!
//! A passive observer of a capture does not take packets in as a host
//! does: a capture may hold copies cut short, and nothing answers it.
//! [`ObservedIpPacket::observed`] reads such a copy with the same parsing
//! helpers but no host policy, and keeps where the capture saw it
//! ([`Ingress`]). The two types never mix: a transport cannot be handed an
//! observed copy.
//!
//! ```compile_fail
//! use fictionet::stdlib::layer::Chunk;
//! use fictionet::stdlib::network::packet::{CheckedIpPacket, Ingress, ObservedIpPacket};
//!
//! fn transport_input(_: CheckedIpPacket) {}
//! let captured = ObservedIpPacket::observed(Chunk::unpaid(vec![]), Ingress::default());
//! transport_input(captured);
//! ```
//!
//! A host takes raw packets in:
//!
//! ```
//! use std::sync::Arc;
//! use fictionet::stdlib::layer::{Admit, Budget, Chunk, Driver, PacketEvent};
//! use fictionet::stdlib::network::ip::{self, protocol};
//! use fictionet::stdlib::network::Transport;
//! use fictionet::stdlib::network::packet::{IpLayer, Sort};
//! use fictionet::time::Instant;
//! use fictionet::{Seed};
//!
//! let entropy = fictionet::Stream::new(Seed::from_u64(1));
//! let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
//! let mut ip = Driver::new(IpLayer::host(), entropy, Budget::unlimited(), Instant::ZERO);
//! let udp = [0, 1, 0, 53, 0, 8, 0, 0];
//! let packet = ip::packet("10.0.0.2".parse()?, "10.0.0.1".parse()?, protocol::UDP, &udp);
//! assert!(matches!(world.enter(ip.now(), |room| ip.deliver(room, PacketEvent::Packet(packet))), Ok(Admit::Taken)));
//! world.enter(ip.now(), |room| ip.send_above(room, |event| {
//!     let PacketEvent::Packet(packet) = event else { unreachable!() };
//!     assert_eq!(packet.sort(), Sort::Transport(Transport::Udp));
//!     assert_eq!(packet.payload(), &udp);
//!     Admit::Taken
//! }));
//! # Ok::<(), std::net::AddrParseError>(())
//! ```
use core::convert::Infallible;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use fictionet::stdlib::layer::{
    Admit, Budget, ChargedBytes, Chunk, CommandOf, Datagram, Env, EventOf, Layer, PacketCommand,
    PacketEvent, Packets, Whole,
};
use fictionet::stdlib::network::Transport;
use fictionet::stdlib::network::ip::{Header, Intake, Reassembly, protocol};
use fictionet::time::Instant;
use fictionet::{Checksums, Packet};
use fictionet_buf::Audit;

mod factory;
mod framed;
pub use factory::{Factory, Opening, Stack};
pub use framed::{FrameError, Framed};

/// Which network a packet belongs to: the world's own, or the network
/// inside one tunnel.
///
/// The same addresses and ports may be in use in two networks at once. An
/// endpoint is never told its network: it owns its input path. Where
/// several networks' traffic comes together, as in a capture, anything
/// keyed by addresses (a connection, a conversation) includes the scope,
/// and [`NetworkInput`] picks out one network's packets before an IP layer
/// sees them. A scope is made by whatever owns the network, never read
/// from a peer, and a tunnel that replaces another may keep its scope when
/// it carries on the same network.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Scope(u64);

impl Scope {
    /// The world's own network.
    pub const ROOT: Scope = Scope(0);
}

/// Numbers the networks inside one world's tunnels, from 1 in the order
/// they are made.
///
/// A world keeps one and every tunnel in it takes its network's scope from
/// it, nested tunnels included, so no two of the world's networks share a
/// scope. The numbers come in the order tunnels are made, and mean nothing
/// outside their world. Tunnels made concurrently may be numbered in a
/// different order on another run, so a replay that needs the same numbers
/// records which network each one names. A capture reader keeps its own
/// for the tunnels it reads. Clones share the numbering.
#[derive(Clone, Debug, Default)]
pub struct Scopes {
    last: Arc<AtomicU64>,
}

impl Scopes {
    /// The scope of the network inside a new tunnel.
    pub fn tunnel(&self) -> Scope {
        let previous = self
            .last
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .expect("network scopes exhausted");
        Scope(previous + 1)
    }
}

/// Where a packet was seen, given by whoever combines several networks'
/// packets: its network, the interface or tunnel it was seen on, and, for
/// a captured copy, what the capture recorded.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Ingress {
    /// The network it belongs to.
    pub scope: Scope,
    /// The interface or tunnel it was seen on, as numbered by whoever owns
    /// them. Several may see one network, so this does not name the
    /// network.
    pub link: u32,
    /// What a capture recorded, for a captured copy.
    pub capture: Option<Capture>,
}

/// What a capture recorded about one packet, supplied by the capture.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Capture {
    /// The capture's number for the packet, which observed bytes name as
    /// their [`Source`](fictionet::stdlib::layer::Source).
    pub number: u64,
    /// When the capture saw it.
    pub at: Instant,
    /// Its length on the wire. The capture may hold fewer bytes.
    pub original_len: usize,
}

/// Where the IP layer sorts a packet: to a [`Transport`], to ICMP, or to
/// neither.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    /// A TCP segment or UDP datagram, or an ICMP error quoting one.
    Transport(Transport),
    /// Any other ICMP or ICMPv6 message: pings, and errors that quote
    /// neither TCP nor UDP.
    Icmp,
    /// Anything else, with the protocol it names: another protocol, or a
    /// fragment after the first. [`protocol::NONE`] when the packet could
    /// not be read.
    Other(u8),
}

impl Sort {
    /// Where a whole packet a host would take in goes. A packet that is not
    /// one ([`Header::parse_whole`] refuses it) is `Other(protocol::NONE)`.
    /// ICMP errors (destination unreachable, source quench, time exceeded
    /// and parameter problem for IPv4, and every type below 128 for IPv6)
    /// go to the transport of the packet they quote, when it is TCP or UDP.
    pub fn of(packet: &[u8]) -> Sort {
        Sort::read(Header::parse_whole(packet).as_ref(), packet)
    }

    /// Where the packet that `header` was read from goes, or
    /// `Other(protocol::NONE)` when no header could be read.
    fn read(header: Option<&Header>, packet: &[u8]) -> Sort {
        let Some(header) = header else {
            return Sort::Other(protocol::NONE);
        };
        if header.fragment.is_some_and(|f| f.offset != 0) {
            return Sort::Other(header.protocol);
        }
        let message = header.payload(packet);
        let quoted = match header.protocol {
            protocol::TCP => return Sort::Transport(Transport::Tcp),
            protocol::UDP => return Sort::Transport(Transport::Udp),
            protocol::ICMP if header.src.is_ipv4() => {
                message.len() >= 8 && matches!(message[0], 3 | 4 | 11 | 12)
            }
            protocol::ICMPV6 if header.src.is_ipv6() => message.len() >= 8 && message[0] < 128,
            protocol::ICMP | protocol::ICMPV6 => false,
            other => return Sort::Other(other),
        };
        if quoted
            && let Some(quoted) = Header::parse_truncated(&message[8..])
            && quoted.fragment.is_none_or(|f| f.offset == 0)
        {
            match quoted.protocol {
                protocol::TCP => return Sort::Transport(Transport::Tcp),
                protocol::UDP => return Sort::Transport(Transport::Udp),
                _ => {}
            }
        }
        Sort::Icmp
    }
}

/// How a [`CheckedIpPacket`]'s bytes relate to what arrived.
#[derive(Audit, Debug)]
pub enum Origin {
    /// They are exactly what arrived.
    Arrived,
    /// An IPv6 packet whose extension headers were checked and taken out,
    /// so the upper-layer header follows the IPv6 header. `original` is
    /// what arrived.
    Normalized {
        /// The packet as it arrived.
        original: Chunk,
    },
    /// Put together from fragments, or from one atomic fragment: no single
    /// packet arrived with these bytes.
    Reassembled,
}

/// One whole IP packet a host takes in, with the header read from its own
/// bytes and where it goes ([`Sort`]).
///
/// It passed [`Header::check`], is not a fragment, and has no IPv6
/// extension headers left. [`IpLayer`] and [`CheckedIpPacket::checked`]
/// make one, so the header and sort always describe these bytes, and a
/// transport given one need not check the IP header again. What follows
/// the IP header is the transport's to check.
#[derive(Audit, Debug)]
pub struct CheckedIpPacket {
    bytes: Chunk,
    #[audit(skip)]
    header: Header,
    #[audit(skip)]
    sort: Sort,
    origin: Origin,
    /// What a stack in this process verified of the bytes: only of bytes
    /// that arrived as they are, never of ones put together here.
    checksums: Checksums,
}

impl CheckedIpPacket {
    /// Restores the host envelope without losing verified checksum provenance.
    pub(crate) fn from_packet(packet: Packet) -> Result<Self, Chunk> {
        let checksums = packet.checksums();
        let mut checked = Self::checked(packet.into_chunk(), Origin::Arrived)?;
        checked.checksums = checksums;
        Ok(checked)
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        self.bytes.capacity()
            + match &self.origin {
                Origin::Normalized { original } => original.capacity(),
                _ => 0,
            }
    }

    /// Reads a whole packet as a host takes it in, for an IP layer of your
    /// own to hand its transports, as [`IpLayer`] does. `bytes` must be one
    /// whole IP packet that passes [`Header::check`] and is not a fragment,
    /// and an IPv6 packet must have no extension headers left
    /// ([`strip_extension_headers`] takes them out). `origin` says how the
    /// bytes relate to what arrived. Hands `bytes` back when any of that
    /// fails.
    ///
    /// [`strip_extension_headers`]: fictionet::stdlib::network::ip::strip_extension_headers
    pub fn checked(bytes: Chunk, origin: Origin) -> Result<Self, Chunk> {
        let Some(header) = Header::parse_whole(&bytes)
            .filter(|header| header.src.is_ipv4() || header.payload.start == 40)
        else {
            return Err(bytes);
        };
        let sort = Sort::read(Some(&header), &bytes);
        Ok(Self {
            bytes,
            header,
            sort,
            origin,
            checksums: Checksums::default(),
        })
    }

    /// What a stack in this process verified of the bytes, unchanged since.
    pub fn checksums(&self) -> Checksums {
        self.checksums
    }

    /// The packet as it goes on, with what was verified of it.
    pub fn into_packet(self) -> Packet {
        Packet::verified(self.bytes, self.checksums)
    }

    /// The packet's bytes, IP header first. For a reassembled or normalized
    /// packet these are not the bytes that arrived ([`origin`](Self::origin)).
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Its header, read from [`bytes`](Self::bytes).
    pub fn header(&self) -> &Header {
        &self.header
    }

    /// The bytes after the IP header: the transport's header and payload,
    /// or an ICMP message.
    pub fn payload(&self) -> &[u8] {
        self.header.payload(&self.bytes)
    }

    /// Where the IP layer sorts it.
    pub fn sort(&self) -> Sort {
        self.sort
    }

    /// How its bytes relate to what arrived.
    pub fn origin(&self) -> &Origin {
        &self.origin
    }

    /// Its bytes, giving up the rest.
    pub fn into_bytes(self) -> Chunk {
        self.bytes
    }
}

/// A captured copy of an IP packet, read as a passive observer reads it,
/// with where the capture saw it.
///
/// A capture may hold fewer bytes than the packet had, and its packets are
/// not taken in by anyone, so nothing is reassembled, stripped, answered
/// or checked against host policy. Transports take [`CheckedIpPacket`]s
/// only; an observed copy cannot be handed to one.
#[derive(Debug)]
pub struct ObservedIpPacket {
    bytes: Chunk,
    header: Option<Header>,
    sort: Sort,
    ingress: Ingress,
}

impl ObservedIpPacket {
    /// Reads a captured copy: the header with [`Header::parse_truncated`],
    /// since a capture may hold fewer bytes than the packet had, and no
    /// host policy. An IPv4 header checksum is not checked. A fragment
    /// after the first goes to [`Sort::Other`].
    pub fn observed(bytes: Chunk, ingress: Ingress) -> Self {
        let header = Header::parse_truncated(&bytes);
        let sort = Sort::read(header.as_ref(), &bytes);
        Self {
            bytes,
            header,
            sort,
            ingress,
        }
    }

    /// The bytes the capture holds, IP header first.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Its header, when the capture holds enough of it to read.
    pub fn header(&self) -> Option<&Header> {
        self.header.as_ref()
    }

    /// The bytes after the IP header and any extension headers that the
    /// capture holds. Empty when the header could not be read.
    pub fn payload(&self) -> &[u8] {
        self.header
            .as_ref()
            .map_or(&[][..], |header| header.payload(&self.bytes))
    }

    /// Where a host would sort it.
    pub fn sort(&self) -> Sort {
        self.sort
    }

    /// Where the capture saw it.
    pub fn ingress(&self) -> &Ingress {
        &self.ingress
    }

    /// Whether every byte of the packet is here: false when the capture
    /// holds fewer bytes than the packet had or than its header says.
    pub fn is_complete(&self) -> bool {
        let held = self.bytes.len();
        self.header
            .as_ref()
            .is_some_and(|header| header.length <= held)
            && self
                .ingress
                .capture
                .is_none_or(|capture| capture.original_len <= held)
    }

    /// Its bytes, giving up the rest.
    pub fn into_bytes(self) -> Chunk {
        self.bytes
    }
}

impl Whole for ObservedIpPacket {
    fn len(&self) -> usize {
        self.bytes.len()
    }
    fn reserve(&mut self, budget: &Budget) -> bool {
        self.bytes.repay(budget)
    }
}

/// Picks one network's packets out of input that carries several, before
/// they reach that network's IP layer.
///
/// An endpoint owns its input path and needs none. A component that takes
/// in packets of several networks together, each labelled with its
/// [`Ingress`], keeps one per network it feeds: two networks' fragments may
/// share addresses and identification, so they must be parted before
/// reassembly.
pub struct NetworkInput {
    network: Scope,
}

impl NetworkInput {
    /// Takes the packets of network `network`.
    pub fn new(network: Scope) -> Self {
        Self { network }
    }

    /// The raw packet in `packet` if it is of this network, with nothing
    /// verified of it; otherwise
    /// `packet` back, unchanged, for another network's input.
    pub fn accept(&self, packet: Datagram<Ingress>) -> Result<Packet, Datagram<Ingress>> {
        if packet.meta().scope != self.network {
            return Err(packet);
        }
        Ok(Packet::from_chunk(packet.into_parts().0))
    }
}

impl Whole for CheckedIpPacket {
    fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Charges the packet and, for a normalized one, the original it keeps,
    /// together or not at all: each is copied into an allocation of its
    /// own, charged before it is made, and both copies are made before
    /// either takes the place of what it copies.
    fn reserve(&mut self, budget: &Budget) -> bool {
        let original = match &self.origin {
            Origin::Normalized { original } if original.charged() == 0 => {
                let Some(copy) = ChargedBytes::copy_of(budget, original) else {
                    return false;
                };
                Some(copy)
            }
            _ => None,
        };
        let packet = if self.bytes.charged() == 0 {
            let Some(copy) = ChargedBytes::copy_of(budget, &self.bytes) else {
                return false;
            };
            Some(copy)
        } else {
            None
        };
        if let (Some(copy), Origin::Normalized { original }) = (original, &mut self.origin) {
            *original = Chunk::from(copy);
        }
        if let Some(copy) = packet {
            self.bytes = Chunk::from(copy);
        }
        true
    }
}

/// What [`IpLayer`] reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IpReport {
    /// A packet was dropped for its IPv6 extension headers. `answered` says
    /// whether an ICMPv6 Parameter Problem went back for it.
    Refused {
        /// Whether an answer went back.
        answered: bool,
    },
    /// A packet was dropped because a host cannot take it in: it could not
    /// be read, its IPv4 header checksum is wrong, or it is a fragment that
    /// can never make a packet.
    Malformed,
}

/// A host's IP layer: raw packets below, whole checked packets for the
/// transports above. See the [module docs](self).
///
/// It holds at most one packet each way that the other side has not taken,
/// plus one answer, and refuses input (changing nothing) until those are
/// taken. A packet it takes in is either handed up whole, kept as a
/// fragment, or dropped with a report; it never hands back part of one.
///
/// It serves one network: the one its endpoint's input path carries. It
/// sends packets down with no label, so it could not tell two networks'
/// answers apart, and two networks' fragments may share addresses and
/// identification. A tunnel's network gets an IP layer of its own, and
/// input carrying several networks is parted first ([`NetworkInput`]).
///
/// Fragments wait in [`Reassembly`], which holds at most 4 MiB, counting its
/// bookkeeping. Its tree nodes and copied bytes are admitted by the layer's
/// budget before allocation. Packets retained or handed onward carry their
/// payments with them.
#[derive(Audit, Default)]
pub struct IpLayer {
    reassembly: Option<Reassembly>,
    up: Option<PacketEvent<CheckedIpPacket>>,
    answer: Option<Chunk>,
    down: Option<PacketCommand<Packet>>,
    input_closed: bool,
    output_closed: bool,
}

impl IpLayer {
    /// A host's IP layer, taking packets in as their destination.
    pub fn host() -> IpLayer {
        IpLayer::default()
    }

    /// Takes in one raw packet the layer has room for. What a stack in this
    /// process verified of it goes up with it if its bytes go up as they
    /// arrived.
    fn take_in(&mut self, env: &mut Env<'_, IpReport>, raw: Packet) {
        let checksums = raw.checksums();
        let bytes = raw.into_chunk();
        let before = Header::parse(&bytes);
        let fragment = before.as_ref().is_some_and(|h| h.fragment.is_some());
        let extended = before
            .as_ref()
            .is_some_and(|h| h.src.is_ipv6() && h.payload.start != 40);
        // The packets whose time is up go before anything is taken in, as
        // their timer would take them, so the oldest left waiting expires
        // later than now.
        let reassembly = self
            .reassembly
            .get_or_insert_with(|| Reassembly::new(env.budget().clone()));
        reassembly.expire(env.now());
        // A whole IPv4 packet goes up as it came, in the buffer it came
        // in: reassembly would hand it back unchanged. An IPv6 packet has
        // its chain checked there first.
        if before.as_ref().is_some_and(|h| h.src.is_ipv4()) && !fragment {
            self.checked(env, bytes, Origin::Arrived, checksums);
            return;
        }
        // The original is another piece of the same bytes, no copy; it is
        // let go before the whole packet goes up unless headers were taken
        // out, which made the whole packet bytes of its own.
        let original = (!fragment && extended).then(|| bytes.clone());
        match self.reassembly.as_mut().unwrap().push(bytes, env.now()) {
            Intake::Whole(whole) => {
                let origin = match (fragment, original) {
                    (true, _) => Origin::Reassembled,
                    (false, Some(original)) if original.len() != whole.len() => {
                        Origin::Normalized { original }
                    }
                    _ => Origin::Arrived,
                };
                self.checked(env, whole, origin, checksums);
            }
            Intake::Waiting => {}
            Intake::Discarded => env.report(IpReport::Malformed),
            Intake::Refused { answer, .. } => {
                let answer = answer.filter(|_| !self.output_closed);
                env.report(IpReport::Refused {
                    answered: answer.is_some(),
                });
                self.answer = answer;
            }
        }
    }

    /// Hands `bytes` up if a host takes them in, and reports them otherwise.
    /// `checksums` stay with bytes that arrived as they are, and no others.
    fn checked(
        &mut self,
        env: &mut Env<'_, IpReport>,
        bytes: Chunk,
        origin: Origin,
        checksums: Checksums,
    ) {
        let arrived = matches!(origin, Origin::Arrived);
        match CheckedIpPacket::checked(bytes, origin) {
            Ok(mut packet) => {
                if arrived {
                    packet.checksums = checksums;
                }
                self.up = Some(PacketEvent::Packet(packet));
            }
            Err(_) => env.report(IpReport::Malformed),
        }
    }

    /// Arms the layer's timer for when the oldest unfinished packet
    /// expires, or disarms it when none waits. Called after the call
    /// expired what was due, so the time armed is later than now.
    fn rearm(&self, env: &mut Env<'_, IpReport>) {
        match self.reassembly.as_ref().and_then(Reassembly::next_expiry) {
            Some(at) => {
                let _ = env.arm((), at);
            }
            None => {
                env.disarm(&());
            }
        }
    }

    /// Disarms the layer's timer once both ends are closed: fragments
    /// still waiting then have nowhere to go.
    fn closed(&mut self, env: &mut Env<'_, IpReport>) {
        if self.is_terminal() {
            self.reassembly = None;
            env.disarm(&());
        }
    }
}

impl Layer for IpLayer {
    type Lower = Packets<Packet, Packet>;
    type Upper = Packets<CheckedIpPacket, Packet>;
    type Report = IpReport;
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;

    fn report_bytes(_: &IpReport) -> Option<usize> {
        Some(0)
    }

    fn is_terminal(&self) -> bool {
        self.input_closed && self.output_closed
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, IpReport>,
        event: EventOf<Self::Lower>,
    ) -> Result<Admit<EventOf<Self::Lower>>, Infallible> {
        if self.input_closed {
            return Ok(Admit::Closed(event));
        }
        if self.up.is_some() || self.answer.is_some() {
            return Ok(Admit::Blocked(event));
        }
        match event {
            PacketEvent::Packet(mut raw) => {
                if !raw.repay(env.budget()) {
                    return Ok(Admit::Blocked(PacketEvent::Packet(raw)));
                }
                self.take_in(env, raw);
                self.rearm(env);
            }
            PacketEvent::Ended => {
                self.input_closed = true;
                self.up = Some(PacketEvent::Ended);
                self.closed(env);
            }
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, IpReport>,
        command: CommandOf<Self::Upper>,
    ) -> Result<Admit<CommandOf<Self::Upper>>, Infallible> {
        if self.output_closed {
            return Ok(Admit::Closed(command));
        }
        if self.down.is_some() {
            return Ok(Admit::Blocked(command));
        }
        let command = match command {
            PacketCommand::Send(mut packet) => {
                if !packet.repay(env.budget()) {
                    return Ok(Admit::Blocked(PacketCommand::Send(packet)));
                }
                PacketCommand::Send(packet)
            }
            PacketCommand::End => PacketCommand::End,
        };
        self.output_closed = matches!(command, PacketCommand::End);
        self.down = Some(command);
        self.closed(env);
        Ok(Admit::Taken)
    }

    fn on_timer(&mut self, env: &mut Env<'_, IpReport>, (): ()) -> Result<(), Infallible> {
        if let Some(reassembly) = &mut self.reassembly {
            reassembly.expire(env.now());
        }
        self.rearm(env);
        Ok(())
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<CommandOf<Self::Lower>> {
        if let Some(answer) = self.answer.take() {
            return Some(PacketCommand::Send(Packet::from_chunk(answer)));
        }
        // A packet whose reassembly timed out after its first fragment came
        // is answered with Time Exceeded, code 1 (RFC 1122 section 3.3.2,
        // RFC 8200 section 4.5), as a refused one is answered: before the
        // transports' packets, and never after the end.
        while let Some(first) = self.reassembly.as_mut().and_then(Reassembly::take_expired) {
            if self.output_closed {
                continue;
            }
            if let Some(answer) = self
                .reassembly
                .as_ref()
                .and_then(|reassembly| reassembly.expired_answer(&first))
            {
                return Some(PacketCommand::Send(Packet::from_chunk(answer)));
            }
        }
        self.down.take()
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<Self::Upper>> {
        self.up.take()
    }
}

#[cfg(kani)]
#[path = "../../../verification/packet-udp/kani/packet.rs"]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::Seed;
    use fictionet::stdlib::layer::Driver;
    use fictionet::stdlib::network::ip;
    use std::net::IpAddr;
    use std::time::Duration;

    #[test]
    fn a_packet_waits_unchanged_until_its_storage_is_admitted() {
        let budget = Budget::new(0);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut driver = Driver::new(
            IpLayer::host(),
            fictionet::Stream::new(Seed::from_u64(3)),
            budget.clone(),
            Instant::ZERO,
        );
        let packet = ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(3));
        let bytes = packet.to_vec();
        let event = world
            .enter(driver.now(), |room| {
                driver.deliver(room, PacketEvent::Packet(packet))
            })
            .unwrap();
        let Admit::Blocked(PacketEvent::Packet(packet)) = event else {
            panic!("unpaid input must remain with its sender");
        };
        assert_eq!(&packet[..], &bytes);
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .with_layer(room, |layer, env| layer.take_event(env)))
                .is_none()
        );
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn retained_normalized_packets_are_fully_auditable() {
        let budget = Budget::new(16 << 10);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut driver = Driver::new(
            IpLayer::host(),
            fictionet::Stream::new(Seed::from_u64(3)),
            budget.clone(),
            Instant::ZERO,
        );
        let plain = ip::packet(
            addr("2001:db8::2"),
            addr("2001:db8::1"),
            protocol::UDP,
            &udp(3),
        )
        .into_vec();
        let mut bytes = plain[..40].to_vec();
        bytes[6] = protocol::DEST_OPTIONS;
        bytes.extend_from_slice(&[protocol::UDP, 0, 1, 4, 0, 0, 0, 0]);
        bytes.extend_from_slice(&plain[40..]);
        let len = (bytes.len() - 40) as u16;
        bytes[4..6].copy_from_slice(&len.to_be_bytes());
        assert!(matches!(
            world.enter(driver.now(), |room| driver
                .deliver(room, PacketEvent::Packet(Packet::new(bytes)))),
            Ok(Admit::Taken)
        ));
        let mut held = fictionet_buf::Held::new();
        driver.layer().audit(&mut held);
        held.accounts_for(&budget).unwrap();
        let Some(PacketEvent::Packet(packet)) = world.enter(driver.now(), |room| {
            driver.with_layer(room, |layer, env| layer.take_event(env))
        }) else {
            panic!("a normalized packet");
        };
        assert!(matches!(packet.origin(), Origin::Normalized { .. }));
        let mut held = fictionet_buf::Held::new();
        driver.layer().audit(&mut held);
        packet.audit(&mut held);
        held.accounts_for(&budget).unwrap();
        drop(packet);
        assert_eq!(budget.used(), 0);
    }

    fn driver() -> Driver<IpLayer> {
        Driver::new(
            IpLayer::host(),
            fictionet::Stream::new(Seed::from_u64(3)),
            Budget::unlimited(),
            Instant::ZERO,
        )
    }

    fn addr(s: &str) -> IpAddr {
        s.parse().unwrap()
    }

    fn raw(bytes: Vec<u8>) -> PacketEvent<Packet> {
        PacketEvent::Packet(Packet::new(bytes))
    }

    fn up(
        world: &mut fictionet::stdlib::layer::LayerWorld,
        d: &mut Driver<IpLayer>,
    ) -> Vec<CheckedIpPacket> {
        let mut out = Vec::new();
        world.enter(d.now(), |room| {
            d.send_above(room, |event| {
                if let PacketEvent::Packet(p) = event {
                    out.push(p);
                }
                Admit::Taken
            })
        });
        out
    }

    fn down(
        world: &mut fictionet::stdlib::layer::LayerWorld,
        d: &mut Driver<IpLayer>,
    ) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        world.enter(d.now(), |room| {
            d.send_below(room, |command| {
                if let PacketCommand::Send(p) = command {
                    out.push(p.to_vec());
                }
                Admit::Taken
            })
        });
        out
    }

    /// `packet` cut into IPv4 fragments of at most `size` data bytes each, a
    /// multiple of eight.
    fn fragments(packet: &[u8], size: usize) -> Vec<Vec<u8>> {
        let ihl = (packet[0] & 0x0f) as usize * 4;
        let data = &packet[ihl..];
        let mut out = Vec::new();
        for (i, piece) in data.chunks(size).enumerate() {
            let offset = i * size;
            let more = offset + piece.len() < data.len();
            let mut f = packet[..ihl].to_vec();
            f.extend_from_slice(piece);
            let len = f.len() as u16;
            f[2..4].copy_from_slice(&len.to_be_bytes());
            // Keep "don't fragment" as the whole packet has it, as reassembly does.
            let df = u16::from_be_bytes([packet[6], packet[7]]) & 0x4000;
            let flags = df | (u16::from(more) << 13) | (offset / 8) as u16;
            f[6..8].copy_from_slice(&flags.to_be_bytes());
            ip::set_header_checksum(&mut f[..ihl]);
            out.push(f);
        }
        out
    }

    fn udp(len: usize) -> Vec<u8> {
        let mut u = vec![0, 9, 0, 53];
        u.extend_from_slice(&((8 + len) as u16).to_be_bytes());
        u.extend_from_slice(&[0, 0]);
        u.extend((0..len).map(|i| i as u8));
        u
    }

    #[test]
    fn malformed_host_input_is_reported_without_reaching_transports() {
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        let mut checksum =
            ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(4)).into_vec();
        checksum[10] ^= 1;
        for bytes in [vec![0x45], checksum] {
            assert!(
                world
                    .enter(d.now(), |room| d.deliver(room, raw(bytes)))
                    .unwrap()
                    .moved()
            );
            assert!(up(&mut world, &mut d).is_empty());
            assert_eq!(
                d.observations().drain().collect::<Vec<_>>(),
                [IpReport::Malformed]
            );
            assert!(down(&mut world, &mut d).is_empty());
        }
    }

    #[test]
    fn transports_get_their_packets_and_the_errors_about_them() {
        let (a, b) = (addr("10.0.0.2"), addr("10.0.0.1"));
        let tcp = ip::packet(a, b, protocol::TCP, &[0; 20]).into_vec();
        let datagram = ip::packet(a, b, protocol::UDP, &udp(4)).into_vec();
        let mut unreachable = vec![3, 3, 0, 0, 0, 0, 0, 0];
        unreachable.extend_from_slice(&tcp);
        let error = ip::packet(b, a, protocol::ICMP, &unreachable).into_vec();
        let ping = ip::packet(a, b, protocol::ICMP, &[8, 0, 0, 0, 0, 1, 0, 1]).into_vec();
        let gre = ip::packet(a, b, 47, &[0; 4]).into_vec();
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        let mut seen = Vec::new();
        for p in [tcp, datagram, error, ping, gre] {
            assert!(matches!(
                world.enter(d.now(), |room| d.deliver(room, raw(p.clone()))),
                Ok(Admit::Taken)
            ));
            let got = up(&mut world, &mut d);
            assert_eq!(got.len(), 1);
            assert_eq!(got[0].bytes(), &p[..]);
            seen.push(got[0].sort());
        }
        assert_eq!(
            seen,
            [
                Sort::Transport(Transport::Tcp),
                Sort::Transport(Transport::Udp),
                Sort::Transport(Transport::Tcp),
                Sort::Icmp,
                Sort::Other(47),
            ]
        );
    }

    #[test]
    fn malformed_fragments_are_reported_without_reaching_transports() {
        let whole =
            ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(100)).into_vec();
        let pieces = fragments(&whole, 32);
        for payload_len in [0, 9] {
            let mut malformed = pieces[0][..20 + payload_len].to_vec();
            let len = malformed.len() as u16;
            malformed[2..4].copy_from_slice(&len.to_be_bytes());
            ip::set_header_checksum(&mut malformed[..20]);
            let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
            let mut d = driver();
            assert!(
                world
                    .enter(d.now(), |room| d.deliver(room, raw(malformed)))
                    .unwrap()
                    .moved()
            );
            assert!(up(&mut world, &mut d).is_empty());
            assert_eq!(d.deadline(), None);
            assert!(matches!(
                d.observations().drain().collect::<Vec<_>>().as_slice(),
                [IpReport::Malformed]
            ));
            assert!(
                world
                    .enter(d.now(), |room| d.deliver(room, raw(pieces[0].clone())))
                    .unwrap()
                    .moved()
            );
            assert!(up(&mut world, &mut d).is_empty());
            assert!(d.deadline().is_some());
            assert_eq!(d.observations().drain().count(), 0);
        }
    }

    #[test]
    fn fragments_in_any_order_come_up_as_one_packet() {
        let whole =
            ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(100)).into_vec();
        let mut pieces = fragments(&whole, 32);
        assert!(pieces.len() > 2);
        pieces.reverse();
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        let last = pieces.pop().unwrap();
        for p in pieces {
            assert!(matches!(
                world.enter(d.now(), |room| d.deliver(room, raw(p))),
                Ok(Admit::Taken)
            ));
            assert!(up(&mut world, &mut d).is_empty());
        }
        assert!(d.deadline().is_some());
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(last))),
            Ok(Admit::Taken)
        ));
        let got = up(&mut world, &mut d);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].bytes(), &whole[..]);
        assert!(matches!(got[0].origin(), Origin::Reassembled));
        assert_eq!(got[0].sort(), Sort::Transport(Transport::Udp));
        assert_eq!(d.deadline(), None);
    }

    #[test]
    fn unfinished_packets_expire_at_the_deadline() {
        let whole =
            ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(100)).into_vec();
        let pieces = fragments(&whole, 32);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(pieces[0].clone()))),
            Ok(Admit::Taken)
        ));
        let due = d.deadline().unwrap();
        d.set_now(due);
        world.enter(d.now(), |room| d.run(room)).unwrap();
        assert_eq!(d.deadline(), None);
        // The rest no longer complete the packet that expired.
        for p in &pieces[1..] {
            assert!(matches!(
                world.enter(d.now(), |room| d.deliver(room, raw(p.clone()))),
                Ok(Admit::Taken)
            ));
        }
        assert!(up(&mut world, &mut d).is_empty());
        assert!(due >= Instant::ZERO + Duration::from_secs(1));
    }

    /// The driver hands packets in without firing due timers first, so the
    /// rest of a packet can arrive after its deadline and before the timer
    /// runs. They still do not complete it.
    #[test]
    fn fragments_after_the_deadline_complete_nothing_before_the_timer_runs() {
        let whole =
            ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(100)).into_vec();
        let pieces = fragments(&whole, 32);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(pieces[0].clone()))),
            Ok(Admit::Taken)
        ));
        let due = d.deadline().unwrap();
        d.set_now(due);
        for p in &pieces[1..] {
            assert!(matches!(
                world.enter(d.now(), |room| d.deliver(room, raw(p.clone()))),
                Ok(Admit::Taken)
            ));
        }
        assert!(up(&mut world, &mut d).is_empty());
        // The pieces that came late wait as a packet of their own, until
        // a time later than now.
        world.enter(d.now(), |room| d.run(room)).unwrap();
        assert!(d.deadline().is_some_and(|at| at > due));
    }

    /// `packet`, an IPv6 packet with no extension headers, cut into
    /// fragments of at most `size` data bytes each, a multiple of eight.
    fn fragments6(packet: &[u8], size: usize) -> Vec<Vec<u8>> {
        let data = &packet[40..];
        let mut out = Vec::new();
        for (i, piece) in data.chunks(size).enumerate() {
            let offset = i * size;
            let more = offset + piece.len() < data.len();
            let mut f = packet[..40].to_vec();
            f[6] = protocol::FRAGMENT;
            f.extend_from_slice(&[packet[6], 0]);
            f.extend_from_slice(&(offset as u16 | u16::from(more)).to_be_bytes());
            f.extend_from_slice(&7u32.to_be_bytes());
            f.extend_from_slice(piece);
            let len = (f.len() - 40) as u16;
            f[4..6].copy_from_slice(&len.to_be_bytes());
            out.push(f);
        }
        out
    }

    /// Delivers `pieces` and lets their packet time out.
    fn time_out(pieces: &[&Vec<u8>]) -> Driver<IpLayer> {
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        for p in pieces {
            assert!(matches!(
                world.enter(d.now(), |room| d.deliver(room, raw((*p).clone()))),
                Ok(Admit::Taken)
            ));
        }
        assert!(down(&mut world, &mut d).is_empty());
        let due = d.deadline().unwrap();
        d.set_now(due);
        world.enter(d.now(), |room| d.run(room)).unwrap();
        d
    }

    /// The one answer below, checked as an ICMP error from `from` to `to`
    /// of `kind` and `code`: its body after the first 8 bytes.
    fn icmp_error(answers: &[Vec<u8>], from: IpAddr, to: IpAddr, kind: u8, code: u8) -> Vec<u8> {
        assert_eq!(answers.len(), 1);
        let h = Header::parse_whole(&answers[0]).unwrap();
        assert_eq!((h.src, h.dst), (from, to));
        let icmp = h.payload(&answers[0]);
        assert_eq!((icmp[0], icmp[1]), (kind, code));
        let sum = match (from, to) {
            (IpAddr::V4(_), _) => {
                assert_eq!(h.protocol, protocol::ICMP);
                ip::checksum(icmp)
            }
            _ => {
                assert_eq!(h.protocol, protocol::ICMPV6);
                ip::transport_checksum(from, to, protocol::ICMPV6, icmp)
            }
        };
        assert_eq!(sum, 0);
        icmp[8..].to_vec()
    }

    /// RFC 1122, section 3.3.2: an IPv4 packet whose reassembly times out
    /// after fragment zero arrived is answered with ICMP Time Exceeded,
    /// code 1, from its destination, quoting fragment zero. A fragment
    /// that comes after the deadline, before the timer runs, sends the
    /// answer too.
    #[test]
    fn a_timed_out_ipv4_packet_is_answered_when_fragment_zero_came() {
        let (a, b) = (addr("10.0.0.2"), addr("10.0.0.1"));
        let whole = ip::packet(a, b, protocol::UDP, &udp(100)).to_vec();
        let pieces = fragments(&whole, 32);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = time_out(&[&pieces[0], &pieces[2]]);
        let quote = icmp_error(&down(&mut world, &mut d), b, a, 11, 1);
        assert_eq!(quote, pieces[0]);
        assert_eq!(d.deadline(), None);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(pieces[0].clone()))),
            Ok(Admit::Taken)
        ));
        let due = d.deadline().unwrap();
        d.set_now(due);
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(pieces[1].clone()))),
            Ok(Admit::Taken)
        ));
        let quote = icmp_error(&down(&mut world, &mut d), b, a, 11, 1);
        assert_eq!(quote, pieces[0]);
    }

    /// RFC 8200, section 4.5 (and RFC 4443, section 3.3): the same for
    /// IPv6, with ICMPv6 Time Exceeded, code 1.
    #[test]
    fn a_timed_out_ipv6_packet_is_answered_when_fragment_zero_came() {
        let (a, b) = (addr("2001:db8::2"), addr("2001:db8::1"));
        let whole = ip::packet(a, b, protocol::UDP, &udp(100)).to_vec();
        let pieces = fragments6(&whole, 32);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = time_out(&[&pieces[0], &pieces[2]]);
        let quote = icmp_error(&down(&mut world, &mut d), b, a, 3, 1);
        assert_eq!(quote, pieces[0]);
    }

    /// Without fragment zero there is nothing to answer about (RFC 1122,
    /// section 3.3.2; RFC 8200, section 4.5): the packet goes silently.
    #[test]
    fn a_timed_out_packet_without_fragment_zero_is_not_answered() {
        let v4 = ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(100)).to_vec();
        let v6 = ip::packet(
            addr("2001:db8::2"),
            addr("2001:db8::1"),
            protocol::UDP,
            &udp(100),
        )
        .to_vec();
        for pieces in [fragments(&v4, 32), fragments6(&v6, 32)] {
            let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
            let mut d = time_out(&[&pieces[1], &pieces[2]]);
            assert!(down(&mut world, &mut d).is_empty());
            assert_eq!(d.deadline(), None);
        }
    }

    #[test]
    fn extension_headers_are_taken_out_and_the_original_kept() {
        let (a, b) = (addr("2001:db8::2"), addr("2001:db8::1"));
        let plain = ip::packet(a, b, protocol::UDP, &udp(3)).into_vec();
        // Destination options with one PadN option, in front of UDP.
        let mut with = plain[..40].to_vec();
        with[6] = protocol::DEST_OPTIONS;
        with.extend_from_slice(&[protocol::UDP, 0, 1, 4, 0, 0, 0, 0]);
        with.extend_from_slice(&plain[40..]);
        let len = (with.len() - 40) as u16;
        with[4..6].copy_from_slice(&len.to_be_bytes());
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(with.clone()))),
            Ok(Admit::Taken)
        ));
        let got = up(&mut world, &mut d);
        assert_eq!(got[0].bytes(), &plain[..]);
        let Origin::Normalized { original } = got[0].origin() else {
            panic!("not normalized: {:?}", got[0].origin());
        };
        assert_eq!(&original[..], &with[..]);
        assert_eq!(got[0].payload(), &plain[40..]);
    }

    #[test]
    fn a_refused_packet_is_answered_below_and_never_handed_up() {
        let (a, b) = (addr("2001:db8::2"), addr("2001:db8::1"));
        let plain = ip::packet(a, b, protocol::UDP, &udp(3)).into_vec();
        // A Routing header with segments left: a host here forwards none.
        let mut routed = plain[..40].to_vec();
        routed[6] = protocol::ROUTING;
        routed.extend_from_slice(&[protocol::UDP, 0, 0, 1, 0, 0, 0, 0]);
        routed.extend_from_slice(&plain[40..]);
        let len = (routed.len() - 40) as u16;
        routed[4..6].copy_from_slice(&len.to_be_bytes());
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(routed.clone()))),
            Ok(Admit::Taken)
        ));
        assert!(up(&mut world, &mut d).is_empty());
        let answers = down(&mut world, &mut d);
        assert_eq!(answers.len(), 1);
        let answer = Header::parse_whole(&answers[0]).unwrap();
        assert_eq!((answer.src, answer.dst), (b, a));
        assert_eq!(answer.protocol, protocol::ICMPV6);
        assert_eq!(
            d.observations().drain().collect::<Vec<_>>(),
            [IpReport::Refused { answered: true }]
        );
    }

    #[test]
    fn a_full_layer_refuses_without_changing_anything() {
        let (a, b) = (addr("10.0.0.2"), addr("10.0.0.1"));
        let first = ip::packet(a, b, protocol::UDP, &udp(1)).into_vec();
        let second = ip::packet(a, b, protocol::UDP, &udp(2)).into_vec();
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(first.clone()))),
            Ok(Admit::Taken)
        ));
        let Ok(Admit::Blocked(PacketEvent::Packet(back))) =
            world.enter(d.now(), |room| d.deliver(room, raw(second.clone())))
        else {
            panic!("a full layer took a packet");
        };
        assert_eq!(&back[..], &second[..]);
        let got = up(&mut world, &mut d);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].bytes(), &first[..]);
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(second))),
            Ok(Admit::Taken)
        ));

        // The same holds going down.
        assert!(matches!(
            world.enter(d.now(), |room| d
                .command(room, PacketCommand::Send(Packet::new(first.clone())))),
            Ok(Admit::Taken)
        ));
        assert!(matches!(
            world.enter(d.now(), |room| d
                .command(room, PacketCommand::Send(Packet::new(vec![1])))),
            Ok(Admit::Blocked(_))
        ));
        assert_eq!(down(&mut world, &mut d), [first]);
    }

    #[test]
    fn ends_pass_once_each_way() {
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, PacketEvent::Ended)),
            Ok(Admit::Taken)
        ));
        let mut ended = 0;
        world.enter(d.now(), |room| {
            d.send_above(room, |event| {
                ended += usize::from(matches!(event, PacketEvent::Ended));
                Admit::Taken
            })
        });
        assert_eq!(ended, 1);
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(vec![0x45]))),
            Ok(Admit::Closed(_))
        ));
        assert!(matches!(
            world.enter(d.now(), |room| d.command(room, PacketCommand::End)),
            Ok(Admit::Taken)
        ));
        assert!(matches!(
            world.enter(d.now(), |room| d
                .command(room, PacketCommand::Send(Packet::new(vec![1])))),
            Ok(Admit::Closed(_))
        ));
        let mut ends = 0;
        world.enter(d.now(), |room| {
            d.send_below(room, |command| {
                ends += usize::from(matches!(command, PacketCommand::End));
                Admit::Taken
            })
        });
        assert_eq!(ends, 1);
        assert!(d.layer().is_terminal());
    }

    /// Fragments that still wait when both ends have closed have nowhere
    /// to go, so the layer disarms their timer itself, as the lower part
    /// of a stack that is not terminal yet must.
    #[test]
    fn a_closed_layer_keeps_no_timer_for_waiting_fragments() {
        let whole =
            ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(100)).into_vec();
        let pieces = fragments(&whole, 32);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(pieces[0].clone()))),
            Ok(Admit::Taken)
        ));
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, PacketEvent::Ended)),
            Ok(Admit::Taken)
        ));
        // Its answer can still go down when it times out.
        assert!(d.deadline().is_some());
        assert!(matches!(
            world.enter(d.now(), |room| d.command(room, PacketCommand::End)),
            Ok(Admit::Taken)
        ));
        assert!(d.layer().is_terminal());
        assert!(d.timers().is_empty());
    }

    #[test]
    fn an_observed_copy_cut_short_is_read_but_not_complete() {
        let (a, b) = (addr("10.0.0.2"), addr("10.0.0.1"));
        let whole = ip::packet(a, b, protocol::TCP, &[0; 40]).into_vec();
        let capture = |original_len| Ingress {
            capture: Some(Capture {
                number: 7,
                at: Instant::ZERO,
                original_len,
            }),
            ..Ingress::default()
        };
        let full = ObservedIpPacket::observed(Chunk::unpaid(whole.clone()), capture(whole.len()));
        assert!(full.is_complete());
        assert_eq!(full.sort(), Sort::Transport(Transport::Tcp));
        let cut =
            ObservedIpPacket::observed(Chunk::unpaid(whole[..30].to_vec()), capture(whole.len()));
        assert!(!cut.is_complete());
        assert_eq!(cut.sort(), Sort::Transport(Transport::Tcp));
        assert_eq!(cut.payload(), &whole[20..30]);
        assert_eq!(cut.ingress().capture.unwrap().number, 7);
        let garbage = ObservedIpPacket::observed(Chunk::unpaid(vec![0x60, 1]), Ingress::default());
        assert_eq!(garbage.sort(), Sort::Other(protocol::NONE));
        assert!(garbage.header().is_none());
        assert!(!garbage.is_complete());
    }

    #[test]
    fn a_later_fragment_is_not_a_transport_packet_to_an_observer() {
        let whole =
            ip::packet(addr("10.0.0.2"), addr("10.0.0.1"), protocol::UDP, &udp(100)).into_vec();
        let pieces = fragments(&whole, 32);
        let first =
            ObservedIpPacket::observed(Chunk::unpaid(pieces[0].clone()), Ingress::default());
        let later =
            ObservedIpPacket::observed(Chunk::unpaid(pieces[1].clone()), Ingress::default());
        assert_eq!(first.sort(), Sort::Transport(Transport::Udp));
        assert_eq!(later.sort(), Sort::Other(protocol::UDP));
    }

    #[test]
    fn a_packet_and_its_original_are_charged_together() {
        let (a, b) = (addr("2001:db8::2"), addr("2001:db8::1"));
        let plain = ip::packet(a, b, protocol::UDP, &udp(3)).into_vec();
        let mut packet = CheckedIpPacket {
            bytes: Chunk::unpaid(plain.clone()),
            header: Header::parse_whole(&plain).unwrap(),
            sort: Sort::Transport(Transport::Udp),
            origin: Origin::Normalized {
                original: Chunk::unpaid(vec![0; 64]),
            },
            checksums: Checksums::default(),
        };
        let tight = Budget::new(plain.len() + 10);
        assert!(!packet.reserve(&tight));
        assert_eq!(tight.used(), 0);
        let budget = Budget::new(1000);
        assert!(packet.reserve(&budget));
        assert!(budget.used() >= plain.len() + 64);
        drop(packet);
        assert_eq!(budget.used(), 0);
    }

    /// A tunnel's packets and the world's may share addresses, protocol and
    /// identification. Their fragments, interleaved so that each could fill
    /// the other's gaps, never meet: each IP layer puts together only its
    /// own network's packet.
    #[test]
    fn inner_and_outer_fragments_with_one_key_stay_apart() {
        let (a, b) = (addr("10.0.0.2"), addr("10.0.0.1"));
        let fields = ip::Fields {
            id: 7,
            dont_fragment: false,
            ..ip::Fields::default()
        };
        let outer = ip::packet_with(a, b, protocol::UDP, fields, &udp(100)).into_vec();
        let mut inner_udp = udp(100);
        inner_udp[8..].reverse();
        let inner = ip::packet_with(a, b, protocol::UDP, fields, &inner_udp).into_vec();
        let tunnel = Scopes::default().tunnel();
        let (outer_pieces, inner_pieces) = (fragments(&outer, 32), fragments(&inner, 32));
        assert_eq!(outer_pieces.len(), 4);
        // Alternate the two networks, each filling the other's gaps, then
        // send the rest the same way.
        let mut arrivals = Vec::new();
        for round in [[0, 2], [1, 3]] {
            for i in 0..4 {
                let (scope, pieces) = if round.contains(&i) {
                    (Scope::ROOT, &outer_pieces)
                } else {
                    (tunnel, &inner_pieces)
                };
                arrivals.push((scope, pieces[i].clone()));
            }
        }
        for (scope, whole) in [(Scope::ROOT, &outer), (tunnel, &inner)] {
            let input = NetworkInput::new(scope);
            let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
            let mut d = driver();
            let mut got = Vec::new();
            let mut rejected = 0;
            for (from, bytes) in &arrivals {
                let ingress = Ingress {
                    scope: *from,
                    ..Ingress::default()
                };
                let packet = Datagram::new(Chunk::unpaid(bytes.clone()), ingress);
                match input.accept(packet) {
                    Ok(bytes) => {
                        assert!(
                            world
                                .enter(d.now(), |room| d.deliver(room, PacketEvent::Packet(bytes)))
                                .unwrap()
                                .moved()
                        );
                        got.extend(up(&mut world, &mut d));
                    }
                    Err(packet) => {
                        assert_ne!(packet.meta().scope, scope);
                        assert_eq!(packet.meta().scope, *from);
                        rejected += 1;
                    }
                }
            }
            assert_eq!(rejected, 4);
            assert_eq!(got.len(), 1);
            assert_eq!(got[0].bytes(), &whole[..]);
            assert_eq!(d.observations().drain().count(), 0);
        }
    }

    #[test]
    fn a_checked_packet_is_what_the_ip_layer_hands_up() {
        let (a, b) = (addr("10.0.0.2"), addr("10.0.0.1"));
        let good = ip::packet(a, b, protocol::UDP, &udp(4)).into_vec();
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = driver();
        assert!(matches!(
            world.enter(d.now(), |room| d.deliver(room, raw(good.clone()))),
            Ok(Admit::Taken)
        ));
        let layer = up(&mut world, &mut d).pop().unwrap();
        let checked =
            CheckedIpPacket::checked(Chunk::unpaid(good.clone()), Origin::Arrived).unwrap();
        assert_eq!(checked.header(), layer.header());
        assert_eq!(checked.sort(), layer.sort());
        // The same bytes observed are read, but not checked.
        let observed = ObservedIpPacket::observed(Chunk::unpaid(good.clone()), Ingress::default());
        assert_eq!(observed.sort(), Sort::Transport(Transport::Udp));
        // What a host would not take in is handed back unchanged.
        let mut bad_sum = good.clone();
        bad_sum[10] ^= 1;
        let fragment =
            fragments(&ip::packet(a, b, protocol::UDP, &udp(100)).into_vec(), 32).remove(0);
        let (a6, b6) = (addr("2001:db8::2"), addr("2001:db8::1"));
        let plain6 = ip::packet(a6, b6, protocol::UDP, &udp(3)).into_vec();
        let mut options6 = plain6[..40].to_vec();
        options6[6] = protocol::DEST_OPTIONS;
        options6.extend_from_slice(&[protocol::UDP, 0, 1, 4, 0, 0, 0, 0]);
        options6.extend_from_slice(&plain6[40..]);
        let len = (options6.len() - 40) as u16;
        options6[4..6].copy_from_slice(&len.to_be_bytes());
        for refused in [bad_sum, fragment, options6, vec![0x45]] {
            let back = CheckedIpPacket::checked(Chunk::unpaid(refused.clone()), Origin::Arrived)
                .unwrap_err();
            assert_eq!(&back[..], &refused[..]);
        }
        assert!(CheckedIpPacket::checked(Chunk::unpaid(plain6), Origin::Arrived).is_ok());
    }

    /// A world's tunnels never share a scope, whichever clone of its
    /// numbering makes them, and none is the world's own. Another world
    /// making its tunnels in the same order gets the same scopes: they come
    /// from the world, not from what else ran in the process.
    #[test]
    fn a_worlds_scopes_are_never_shared_and_repeat_with_the_world() {
        let made = |scopes: Scopes| {
            let clone = scopes.clone();
            [scopes.tunnel(), clone.tunnel(), scopes.tunnel()]
        };
        let first = made(Scopes::default());
        assert!(!first.contains(&Scope::ROOT));
        assert!(first[0] != first[1] && first[1] != first[2] && first[0] != first[2]);
        assert_eq!(made(Scopes::default()), first);
        assert_eq!(Ingress::default().scope, Scope::ROOT);
    }
}
