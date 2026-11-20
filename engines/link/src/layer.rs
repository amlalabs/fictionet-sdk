//! The two-way host of `LinkMachine`, with Ethernet framing from RFC 894
//! and RFC 2464 and discovery validation from RFC 4861.

use fictionet_codec::parse::{Borrowed, Span};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::{Down, Holds, Piece, Room, SM, Source, Time, Up, Wake};
use fictionet_proto_link::{arp, ethernet, ndp};

use crate::engine::Link;
use crate::ordered::Rows;
use crate::types::*;

/// An IP next hop, in network byte order (`LinkMachine.sendAction`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IpAddress {
    /// An IPv4 next hop (RFC 1122 section 2.3.2.2).
    V4(Ip4),
    /// An IPv6 next hop (RFC 4861 section 5.2).
    V6(Ip6),
}

/// IP's packet and its selected next hop (`StackBoundary.Frame`).
#[derive(Clone, Debug)]
pub struct Next<B> {
    /// The entire IP datagram (RFC 791 section 3; RFC 8200 section 3).
    pub datagram: Datagram<B>,
    /// The neighbor selected by IP (RFC 4861 section 5.2).
    pub next_hop: IpAddress,
}

/// Requests from IP and the trusted host (`LinkMachine.Command`).
#[derive(Clone, Debug)]
pub enum Command<B> {
    /// Send an IP datagram (RFC 1122 section 2.3.2.2).
    Send(Next<B>),
    /// Configure an address, including DAD (RFC 4862 section 5.4).
    Install(LocalAddress),
    /// Withdraw an address (RFC 4862 section 5.5.4).
    Withdraw(Ip6),
    /// Confirm this actual next hop (RFC 4861 section 7.3.1).
    Progress(Ip6),
    /// Report failed delivery (RFC 4861 section 7.3.3).
    LinkFailure(Ip6),
    /// Collect an idle neighbor (RFC 4861 section 5.3).
    CollectNeighbor(Ip6),
    /// Collect an idle destination (RFC 4861 section 5.3).
    CollectDestination(Ip6),
    /// Report failed IPv4 delivery (RFC 1122 section 2.3.2.1).
    ArpFailure(Ip4),
    /// Restart address discovery (RFC 4861 section 6.3.7).
    Reinitialize,
    /// Change the station address (RFC 4861 section 7.2.6).
    LinkAddressChanged(Mac),
}

/// IPv4's Ethernet destination class (`LinkMachine.ethernetCast`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkCast {
    /// One station (RFC 1812 section 3.2).
    Unicast,
    /// A group (RFC 1812 section 3.2).
    Multicast,
    /// Every station (RFC 1812 section 3.2).
    Broadcast,
}

/// A received IP packet in its original frame (`LinkMachine.ethernetInput`).
#[derive(Clone, Debug)]
pub enum IpInput<B> {
    /// IPv4, including Ethernet padding (RFC 894).
    Ipv4 {
        /// The caller's frame buffer.
        bytes: B,
        /// The complete Ethernet client data.
        data: Span,
        /// Ethernet destination class (RFC 1812 section 3.2).
        cast: LinkCast,
    },
    /// IPv6, including Ethernet padding (RFC 2464 section 3).
    Ipv6 {
        /// The caller's frame buffer.
        bytes: B,
        /// The complete Ethernet client data.
        data: Span,
        /// Whether the Ethernet destination has its group bit set.
        multicast: bool,
    },
}

/// What the host gives to IP (`LinkMachine.Up`).
#[derive(Clone, Debug)]
pub enum UpItem<B> {
    /// An addressed IP packet (RFC 894; RFC 2464 section 3).
    Received(IpInput<B>),
    /// A non-wire engine event (RFC 4861 sections 5 through 8).
    Output(Output<B>),
    /// A request admission refused (`LinkMachine.TakeCommand`).
    Refused(Command<B>),
}

/// The client data of a transmitted Ethernet frame (`Interface.OutputFrame`).
#[derive(Debug)]
pub struct WireContent<B> {
    /// A caller-owned IP datagram. When present, its header and body are
    /// the client data and the control fields are unused (RFC 894;
    /// RFC 2464 section 3).
    pub datagram: Option<Datagram<B>>,
    /// Encoded ARP or IPv6 discovery client data, used when `datagram` is
    /// absent. Only the first `control_len` octets are sent (RFC 826;
    /// RFC 4861 section 4).
    // The host builds at most forty IPv6 header octets, twenty four NS or
    // NA octets and one eight octet link address option; ARP needs twenty eight.
    pub control: [u8; 72],
    /// Number of initialized client octets in `control`, excluding the
    /// Ethernet header and padding; at most the array's length.
    pub control_len: u16,
}

/// Written out: the derived `Clone` uses `Option::clone`, an axiom in
/// Aeneas's library.
impl<B: Clone> Clone for WireContent<B> {
    fn clone(&self) -> Self {
        let datagram = match &self.datagram {
            Some(d) => Some(d.clone()),
            None => None,
        };
        Self {
            datagram,
            control: self.control,
            control_len: self.control_len,
        }
    }
}

impl<B> WireContent<B> {
    fn data(datagram: Datagram<B>) -> Self {
        Self {
            datagram: Some(datagram),
            control: [0; 72],
            control_len: 0,
        }
    }

    const fn control(control: [u8; 72], control_len: u16) -> Self {
        Self {
            datagram: None,
            control,
            control_len,
        }
    }
}

/// An untagged Ethernet frame, emitted without FCS (`LinkMachine.GiveDown`).
#[derive(Clone, Debug)]
pub struct Wire<B> {
    /// Destination, source and EtherType (IEEE 802.3 clause 3).
    pub head: [u8; 14],
    /// Client octets (RFC 894; RFC 2464 section 3).
    pub content: WireContent<B>,
    at: usize,
}

impl<B: AsRef<[u8]>> Wire<B> {
    /// Length without FCS, including zero padding (IEEE 802.3 clause 3).
    #[must_use]
    pub fn len(&self) -> usize {
        (14 + self.client_len()).max(60)
    }

    /// Ethernet frames always contain a header (`LinkMachine.Framed`).
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        false
    }

    fn client_len(&self) -> usize {
        let datagram = &self.content.datagram;
        match datagram {
            Some(d) => datagram_len(d),
            None => usize::from(self.content.control_len).min(self.content.control.len()),
        }
    }

    fn byte(&self, at: usize) -> u8 {
        if at < 14 {
            return self.head[at];
        }
        let index = at - 14;
        let datagram = &self.content.datagram;
        match datagram {
            Some(d) => datagram_byte(d, index),
            None => {
                if index < self.client_len() {
                    self.content.control[index]
                } else {
                    0
                }
            }
        }
    }
}

impl<B: AsRef<[u8]>> Source<u8> for Wire<B> {
    fn next(&mut self) -> Option<u8> {
        if self.at >= self.len() {
            return None;
        }
        let byte = self.byte(self.at);
        self.at += 1;
        Some(byte)
    }
}

impl<B: AsRef<[u8]>> Emit for Wire<B> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut used = 0;
        while used < out.len() && self.at < self.len() {
            out[used] = self.byte(self.at);
            used += 1;
            self.at += 1;
        }
        (used, self.at >= self.len())
    }
}

fn datagram_len<B: AsRef<[u8]>>(d: &Datagram<B>) -> usize {
    usize::from(d.head_len).min(d.head.len()) + d.body.as_ref().len()
}

fn datagram_byte<B: AsRef<[u8]>>(d: &Datagram<B>, at: usize) -> u8 {
    let width = usize::from(d.head_len).min(d.head.len());
    if at < width {
        return d.head[at];
    }
    match d.body.as_ref().get(at - width) {
        Some(byte) => *byte,
        None => 0,
    }
}

/// `LinkMachine.version`: RFC 791 section 3.1 and RFC 8200 section 3.
fn version<B: AsRef<[u8]>>(datagram: &Datagram<B>) -> u8 {
    datagram_byte(datagram, 0) / 16
}

/// `LinkMachine.sendAction`: RFC 791 section 3.1 and RFC 8200 section 3.
fn send_action<B: AsRef<[u8]> + Clone>(frame: &Next<B>) -> Option<Action<B>> {
    let version = version(&frame.datagram);
    let next_hop = frame.next_hop;
    match version {
        4 => {
            let destination = match next_hop {
                IpAddress::V4(address) => address,
                IpAddress::V6(address) => [address[0], address[1], address[2], address[3]],
            };
            let mut source = [0; 4];
            let mut i = 0;
            while i < 4 {
                source[i] = datagram_byte(&frame.datagram, 12 + i);
                i += 1;
            }
            Some(Action::Send4(Packet4 {
                source,
                destination,
                datagram: frame.datagram.clone(),
            }))
        }
        6 => {
            let hop = match next_hop {
                IpAddress::V6(address) => address,
                IpAddress::V4(address) => {
                    let mut hop = [0; 16];
                    hop[..4].copy_from_slice(&address);
                    hop
                }
            };
            let mut source = [0; 16];
            let mut destination = [0; 16];
            let mut i = 0;
            while i < 16 {
                source[i] = datagram_byte(&frame.datagram, 8 + i);
                destination[i] = datagram_byte(&frame.datagram, 24 + i);
                i += 1;
            }
            Some(Action::Send6(Packet6 {
                source,
                destination,
                content: Content::Data(frame.datagram.clone()),
                next_hop: Some(hop),
            }))
        }
        _ => None,
    }
}

impl<B: AsRef<[u8]> + Clone> Command<B> {
    /// The corresponding engine action after `ignored_send` has checked
    /// variable-length IPv4 addresses (`LinkMachine.Command.action`).
    fn action(&self) -> Option<Action<B>> {
        match self {
            Self::Send(frame) => send_action(frame),
            Self::Install(address) => Some(Action::Install(*address)),
            Self::Withdraw(a) => Some(Action::Withdraw(*a)),
            Self::Progress(a) => Some(Action::Progress(*a)),
            Self::LinkFailure(a) => Some(Action::LinkFailure(*a)),
            Self::CollectNeighbor(a) => Some(Action::CollectNeighbor(*a)),
            Self::CollectDestination(a) => Some(Action::CollectDestination(*a)),
            Self::ArpFailure(a) => Some(Action::ArpFailure(*a)),
            Self::Reinitialize => Some(Action::Reinitialize),
            Self::LinkAddressChanged(a) => Some(Action::LinkAddressChanged(*a)),
        }
    }

    /// `send4` rejects short sources and non-four-octet next hops after
    /// its size check (RFC 1122 section 2.3.2.2).
    fn ignored_send(&self) -> bool {
        let Self::Send(frame) = self else {
            return false;
        };
        if version(&frame.datagram) != 4 {
            return false;
        }
        let length = datagram_len(&frame.datagram);
        let next_hop = frame.next_hop;
        length <= ETHERNET_MTU && (length < 16 || matches!(next_hop, IpAddress::V6(_)))
    }
}

/// `LinkMachine.ethernetCast` (RFC 1812 section 3.2).
fn ethernet_cast(mac: Mac) -> LinkCast {
    if mac == [255; 6] {
        LinkCast::Broadcast
    } else if mac[0] & 1 != 0 {
        LinkCast::Multicast
    } else {
        LinkCast::Unicast
    }
}

/// `LinkMachine.ethernetInput`: retain padding for IP to delimit with its
/// length fields (RFC 894; RFC 2464 section 3; RFC 4443 section 2.4).
fn ethernet_input<B>(bytes: B, data: Span, kind: u16, destination: Mac) -> Option<IpInput<B>> {
    if kind == 0x0800 {
        Some(IpInput::Ipv4 {
            bytes,
            data,
            cast: ethernet_cast(destination),
        })
    } else if kind == 0x86dd {
        Some(IpInput::Ipv6 {
            bytes,
            data,
            multicast: destination[0] & 1 != 0,
        })
    } else {
        None
    }
}

/// `Link.Eth.Frame.client`: the EtherType and client data of a received
/// frame in either encapsulation. A type frame names its EtherType (RFC
/// 894). A length frame is an RFC 1042 packet when its LLC data starts
/// with DSAP 170, SSAP 170, Control 3, Organization Code 0 and an
/// EtherType; a host should be able to receive these intermixed with
/// RFC 894 packets (RFC 1122 section 2.3.3).
fn client(bytes: &[u8], payload: ethernet::Payload) -> Option<(u16, Span)> {
    match payload {
        ethernet::Payload::Typed(kind, data) => Some((kind, data)),
        ethernet::Payload::Llc(data) => {
            if data.end > bytes.len() || data.start > data.end || data.end - data.start < 8 {
                return None;
            }
            let at = data.start;
            if bytes[at] != 170
                || bytes[at + 1] != 170
                || bytes[at + 2] != 3
                || bytes[at + 3] != 0
                || bytes[at + 4] != 0
                || bytes[at + 5] != 0
            {
                return None;
            }
            let kind = u16::from(bytes[at + 6]) * 256 + u16::from(bytes[at + 7]);
            Some((
                kind,
                Span {
                    start: at + 8,
                    end: data.end,
                },
            ))
        }
    }
}

/// `LinkMachine.ethernetInput` for an RFC 1042 packet: IPv4 only. IPv6 is
/// carried in type frames (RFC 2464 section 3).
const fn snap_delivers(kind: u16) -> bool {
    kind == 0x0800
}

/// Whether this event goes onto Ethernet (`Interface.Output.onWire`).
fn on_wire<B>(output: &Output<B>) -> bool {
    matches!(
        output,
        Output::Arp(..) | Output::Ipv4(..) | Output::Ipv6(..)
    )
}

/// State of `LinkMachine.Host`: protocol state, items waiting for IP, and a
/// received frame the engine has not yet admitted.
pub struct Host<
    B,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> {
    /// The protocol state (`LinkEngineSpec.State`).
    pub link: Link<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>,
    pending: Rows<UpItem<B>, O>,
    /// `Host.held`: a received ARP or Neighbor Discovery frame whose action
    /// the engine refused. It is offered again each time the clock moves;
    /// until it is taken there is no room for another frame.
    held: Option<B>,
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    /// The empty machine around an initialized engine (`LinkMachine.Init`).
    #[must_use]
    pub fn new(link: Link<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>) -> Self {
        Self {
            link,
            pending: Rows::new(),
            held: None,
        }
    }

    /// Admission reserve (`LinkMachine.reserve`), RFC 4861 section 4.6.
    fn reserve(&self) -> u128 {
        u128::from(self.link.config.work_capacity)
            + 4 * 8191
            + u128::from(self.link.config.queue_capacity)
            + 5
    }

    /// Item-independent output admission (`LinkMachine.space`), which is
    /// the room for a request from above (`LinkMachine.roomAbove`).
    #[must_use]
    pub fn space(&self) -> bool {
        self.pending.len() as u128 + self.link.out.len() as u128 + self.reserve()
            <= u128::from(self.link.config.output_capacity)
    }

    /// Room for a frame from below (`LinkMachine.room`): space, and no
    /// frame held.
    #[must_use]
    pub fn room(&self) -> bool {
        self.held.is_none() && self.space()
    }

    /// Whether a refused frame waits for the engine (`Host.held`).
    #[must_use]
    pub const fn holds_frame(&self) -> bool {
        self.held.is_some()
    }

    /// `LinkMachine.holdsUp`: pending items or non-wire engine events.
    #[must_use]
    pub fn holds_up(&self) -> bool {
        if !self.pending.is_empty() {
            return true;
        }
        let mut i = 0;
        while i < self.link.out.len() {
            if let Some(output) = self.link.out.get(i)
                && !on_wire(output)
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// `LinkMachine.holdsDown`: an output with an allowed Ethernet frame.
    #[must_use]
    pub fn holds_down(&self) -> bool {
        let mut i = 0;
        while i < self.link.out.len() {
            if let Some(output) = self.link.out.get(i)
                && self.link.transmit(output).is_some()
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Advance one millisecond at a time (`LinkMachine.Ticks`), then offer
    /// the held frame again when the clock moved (`LinkMachine.Clock`).
    fn ticks(&mut self, now: Time) -> bool {
        let due = self.link.now < now.0;
        while self.link.now < now.0 {
            if self.link.step(Action::Tick).is_some() {
                break;
            }
        }
        if due {
            self.retry();
        }
        due
    }

    /// `LinkMachine.Retry`: with space for its outputs, the held frame is
    /// read against the present state and offered to the engine again.
    fn retry(&mut self) {
        if !self.space() {
            return;
        }
        let mut waiting = None;
        core::mem::swap(&mut waiting, &mut self.held);
        if let Some(frame) = waiting {
            self.held = self.offer(frame);
        }
    }

    /// `LinkMachine.TakeCommand`: refused requests return to their caller.
    fn take_command(&mut self, command: Command<B>) {
        if command.ignored_send() {
            return;
        }
        let taken = match command.action() {
            Some(action) => self.link.step(action).is_none(),
            None => false,
        };
        if !taken {
            let _ = self.pending.push(UpItem::Refused(command));
        }
    }

    /// `LinkMachine.TakeFrame`, RFC 826 and RFC 4861 sections 6.1 and 7.1.
    /// A frame the engine refuses is held, not dropped.
    fn take_frame(&mut self, bytes: B) {
        self.held = self.offer(bytes);
    }

    /// `LinkMachine.Offer`: the frame's action on the engine, or its packet
    /// for IP. Returns the frame when the engine refused its action.
    fn offer(&mut self, bytes: B) -> Option<B> {
        let frame = match ethernet::decode(bytes.as_ref()) {
            Ok(frame) => frame,
            Err(_) => return None,
        };
        if !self.link.addressed(frame.destination) {
            return None;
        }
        let payload = frame.payload;
        let snap = matches!(payload, ethernet::Payload::Llc(_));
        let Some((kind, data)) = client(bytes.as_ref(), payload) else {
            return None;
        };
        if kind == 0x0806 {
            let packet = decode_arp(&bytes.as_ref()[data.start..data.end]);
            return match packet {
                Some(packet) => match self.link.offer(Action::Arp(packet)) {
                    Some(_) => Some(bytes),
                    None => None,
                },
                None => None,
            };
        }
        if snap && !snap_delivers(kind) {
            return None;
        }
        let bytes = if kind == 0x86dd {
            match self.link.decode_nd(bytes, data.start, data.end) {
                Ok((ip, message)) => {
                    return match self.link.offer(Action::Nd(ip, message, false)) {
                        Some(refused) => refused_frame(refused),
                        None => None,
                    };
                }
                Err(bytes) => bytes,
            }
        } else {
            bytes
        };
        // `LinkMachine.delivered`: with IP operation disabled the node
        // silently drops received IPv6 packets (RFC 4862 section 5.4.5).
        if kind == 0x86dd && !self.link.ipv6_enabled {
            return None;
        }
        if let Some(input) = ethernet_input(bytes, data, kind, frame.destination) {
            let _ = self.pending.push(UpItem::Received(input));
        }
        None
    }

    /// Pending items precede engine events (`LinkMachine.GiveUp`).
    fn give_up(&mut self) -> Option<UpItem<B>> {
        if !self.pending.is_empty() {
            return self.pending.remove(0);
        }
        let mut i = 0;
        while i < self.link.out.len() {
            let wire = on_wire(self.link.out.get(i).expect("live output"));
            if !wire {
                return match self.link.out.remove(i) {
                    Some(output) => Some(UpItem::Output(output)),
                    None => None,
                };
            }
            i += 1;
        }
        None
    }

    /// First sendable output, discarding earlier unsendable wire events.
    /// This is `LinkMachine.GiveDown` (RFC 826; RFC 894; RFC 2464).
    fn give_down(&mut self) -> Option<Wire<B>> {
        let mut i = 0;
        while i < self.link.out.len() {
            let wire = self
                .link
                .transmit(self.link.out.get(i).expect("live output"));
            if let Some(wire) = wire {
                let _ = self.link.out.remove(i);
                let mut earlier = 0;
                while earlier < i {
                    let remove = on_wire(self.link.out.get(earlier).expect("live output"));
                    if remove {
                        self.link.out.remove(earlier);
                        i -= 1;
                    } else {
                        earlier += 1;
                    }
                }
                return Some(wire);
            }
            i += 1;
        }
        None
    }
}

/// The frame of a refused Neighbor Discovery action, which reads its
/// options from that frame (`NdOptions::Received`).
fn refused_frame<B>(action: Action<B>) -> Option<B> {
    match action {
        Action::Nd(_, message, _) => match message.options {
            NdOptions::Received { frame, .. } => Some(frame),
            NdOptions::Inline(_) => None,
        },
        _ => None,
    }
}

/// Ethernet/IPv4 ARP from the shared RFC 826 codec (`Interface.ArpFrame`).
fn decode_arp(bytes: &[u8]) -> Option<ArpPacket> {
    let decoded = match arp::decode(bytes) {
        Ok(decoded) => decoded,
        Err(_) => return None,
    };
    if decoded.header.hardware_len != 6 || decoded.header.protocol_len != 4 {
        return None;
    }
    let mut sha = [0; 6];
    let mut tha = [0; 6];
    let mut spa = [0; 4];
    let mut tpa = [0; 4];
    sha.copy_from_slice(&bytes[decoded.sender_hardware.start..decoded.sender_hardware.end]);
    tha.copy_from_slice(&bytes[decoded.target_hardware.start..decoded.target_hardware.end]);
    spa.copy_from_slice(&bytes[decoded.sender_protocol.start..decoded.sender_protocol.end]);
    tpa.copy_from_slice(&bytes[decoded.target_protocol.start..decoded.target_protocol.end]);
    Some(ArpPacket {
        hrd: decoded.header.hardware.get(),
        pro: decoded.header.protocol.get(),
        op: decoded.header.operation.get(),
        sha,
        spa,
        tha,
        tpa,
    })
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> SM<Up<B>> for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn step<I: Source<Up<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut room = self.room();
        let mut did = self.ticks(now);
        while room {
            let Some(Up(bytes)) = inputs.next() else {
                break;
            };
            self.take_frame(bytes);
            did = true;
            room = self.room();
        }
        if did { Some(now) } else { self.wake() }
    }
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> SM<Down<Command<B>>> for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn step<I: Source<Down<Command<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut room = self.space();
        let mut did = self.ticks(now);
        while room {
            let Some(Down(command)) = inputs.next() else {
                break;
            };
            self.take_command(command);
            did = true;
            room = self.space();
        }
        if did { Some(now) } else { self.wake() }
    }
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Source<Up<UpItem<B>>> for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn next(&mut self) -> Option<Up<UpItem<B>>> {
        match self.give_up() {
            Some(item) => Some(Up(item)),
            None => None,
        }
    }
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Source<Down<Wire<B>>> for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn next(&mut self) -> Option<Down<Wire<B>>> {
        match self.give_down() {
            Some(item) => Some(Down(item)),
            None => None,
        }
    }
}

impl<
    B,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Wake for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn wake(&self) -> Option<Time> {
        match self.link.now.checked_add(1) {
            Some(now) => Some(Time(now)),
            None => None,
        }
    }
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Room<Up<B>> for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn room(&self) -> bool {
        self.room()
    }
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Room<Down<Command<B>>> for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn room(&self) -> bool {
        self.space()
    }
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Holds<Up<UpItem<B>>> for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn holds(&self) -> bool {
        self.holds_up()
    }
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Holds<Down<Wire<B>>> for Host<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn holds(&self) -> bool {
        self.holds_down()
    }
}

/// ND's fixed IPv6 envelope (`Interface.NdDelivers`), RFC 8200 section 3.
fn envelope(bytes: &[u8]) -> Option<(ndp::Envelope, &[u8])> {
    if bytes.len() < 40 || bytes[0] / 16 != 6 {
        return None;
    }
    let size = usize::from(u16::from_be_bytes([bytes[4], bytes[5]]));
    if bytes.len() - 40 < size {
        return None;
    }
    let mut source = [0; 16];
    let mut destination = [0; 16];
    source.copy_from_slice(&bytes[8..24]);
    destination.copy_from_slice(&bytes[24..40]);
    let payload = &bytes[40..40 + size];
    let extensions = match extension_length(bytes[6], payload) {
        Some(length) => length,
        None => return None,
    };
    Some((
        ndp::Envelope {
            source: u128::from_be_bytes(source),
            destination: u128::from_be_bytes(destination),
            hop_limit: bytes[7],
            extension_length: extensions,
            security_overhead: 0,
            checksum_destination: None,
        },
        &payload[extensions..],
    ))
}

/// `Link.Nd.ExtensionChain` with the default providers (RFC 8200 section 4).
fn extension_length(mut next: u8, payload: &[u8]) -> Option<usize> {
    let mut at = 0;
    while next != 58 {
        if next != 0 && next != 60 && next != 43 {
            return None;
        }
        if next == 0 && at != 0 {
            return None;
        }
        if payload.len() - at < 8 {
            return None;
        }
        let length = 8 * (usize::from(payload[at + 1]) + 1);
        if payload.len() - at < length {
            return None;
        }
        if next == 43 && payload[at + 3] != 0 {
            return None;
        }
        next = payload[at];
        at += length;
    }
    Some(at)
}

/// `Link.Nd.bodyOf`: zero timer fields remain unspecified (RFC 4861 section 4).
fn body_from_header(header: ndp::Header) -> NdBody {
    match header {
        ndp::Header::RouterSolicitation => NdBody::Rs,
        ndp::Header::RouterAdvertisement {
            cur_hop_limit,
            managed,
            other,
            router_lifetime,
            reachable_time,
            retrans_timer,
        } => NdBody::Ra {
            hop: if cur_hop_limit == 0 {
                None
            } else {
                Some(cur_hop_limit)
            },
            managed,
            other,
            lifetime: u64::from(router_lifetime),
            reachable: if reachable_time == 0 {
                None
            } else {
                Some(u64::from(reachable_time))
            },
            retrans: if retrans_timer == 0 {
                None
            } else {
                Some(u64::from(retrans_timer))
            },
        },
        ndp::Header::NeighborSolicitation { target } => NdBody::Ns(target.to_be_bytes()),
        ndp::Header::NeighborAdvertisement {
            router,
            solicited,
            overrides,
            target,
        } => NdBody::Na {
            router,
            solicited,
            override_: overrides,
            target: target.to_be_bytes(),
        },
        ndp::Header::Redirect {
            target,
            destination,
        } => NdBody::Redirect {
            target: target.to_be_bytes(),
            destination: destination.to_be_bytes(),
        },
    }
}

fn lifetime_from_wire(seconds: u32) -> Lifetime {
    if seconds == u32::MAX {
        Lifetime::Infinity
    } else {
        Lifetime::Seconds(u64::from(seconds))
    }
}

fn receive_nd_step<R: ndp::ReceiverView>(
    parser: &mut ndp::Message<R>,
    input: &mut Piece<Borrowed<'_>>,
    body: NdBody,
    options_start: usize,
) -> (NdBody, usize, bool) {
    parser.step(Time(0), input);
    match parser.next() {
        Some(Ok(Fed::More(ndp::Event::Header(header)))) => {
            (body_from_header(header), input.start(), true)
        }
        Some(Err(_)) => (body, options_start, false),
        _ => (body, options_start, true),
    }
}

/// Decode one option from an already validated host message, retaining the
/// codec delivery rules and prefix normalization when reading the buffer.
/// Whether a message of this kind uses an option of type `kind`: source
/// link address in RS and NS, target link address in NA and Redirect, and
/// source link address, Prefix Information and MTU in RA (RFC 4861 sections
/// 4.1 to 4.5).
const fn option_used(body: NdBody, kind: u8) -> bool {
    match body {
        NdBody::Rs | NdBody::Ns(_) => kind == 1,
        NdBody::Ra { .. } => kind == 1 || kind == 3 || kind == 5,
        NdBody::Na { .. } | NdBody::Redirect { .. } => kind == 2,
    }
}

pub(crate) fn next_nd_option(
    bytes: &[u8],
    body: NdBody,
    configured_mtu: Option<u16>,
    cursor: &mut usize,
) -> Option<NdOption> {
    while *cursor + 2 <= bytes.len() {
        let at = *cursor;
        let kind = bytes[at];
        let size = usize::from(bytes[at + 1]) * 8;
        if size == 0 || size > bytes.len() - at {
            return None;
        }
        *cursor += size;
        if !option_used(body, kind) {
            continue;
        }
        let option = retained_nd_option(&bytes[at..at + size]);
        if let Some(kept) = option
            && option_kept(kept, configured_mtu)
        {
            return Some(kept);
        }
    }
    None
}

/// Whether a host keeps a recognized option: an MTU only from 1280 to
/// 1500 and no larger than a configured MTU (RFC 2464 section 2; RFC 4861
/// section 6.3.4); a prefix only if it is not the link-local prefix, which
/// a host ignores for on-link determination (RFC 4861 section 6.3.4), for
/// address autoconfiguration (RFC 4862 section 5.5.3 b)) and otherwise
/// (RFC 4861 section 4.6.2: "a host SHOULD ignore such a prefix option").
fn option_kept(option: NdOption, configured_mtu: Option<u16>) -> bool {
    match option {
        NdOption::Mtu(mtu) => {
            if mtu < 1280 || mtu > 1500 {
                return false;
            }
            match configured_mtu {
                Some(limit) => mtu <= u32::from(limit),
                None => true,
            }
        }
        NdOption::PrefixInfo(prefix) => {
            !(prefix.prefix_length >= 10
                && u128::from_be_bytes(prefix.prefix_addr) >> 118 == 0x3fa)
        }
        _ => true,
    }
}

fn retained_nd_option(bytes: &[u8]) -> Option<NdOption> {
    match bytes[0] {
        1 | 2 if bytes.len() == 8 => {
            let mut mac = [0; 6];
            mac.copy_from_slice(&bytes[2..8]);
            if bytes[0] == 1 {
                Some(NdOption::SourceLinkAddr(mac))
            } else {
                Some(NdOption::TargetLinkAddr(mac))
            }
        }
        5 if bytes.len() == 8 => Some(NdOption::Mtu(read_nd_word(bytes, 4))),
        3 if bytes.len() == 32 => {
            let mut prefix = [0; 16];
            prefix.copy_from_slice(&bytes[16..32]);
            let length = bytes[2];
            let mut value = u128::from_be_bytes(prefix);
            if length == 0 {
                value = 0;
            } else if length < 128 {
                value &= u128::MAX << (128 - u32::from(length));
            }
            Some(NdOption::PrefixInfo(PrefixInfo {
                prefix_length: u64::from(length),
                on_link: bytes[3] & 0x80 != 0,
                autonomous: bytes[3] & 0x40 != 0,
                valid_lifetime: lifetime_from_wire(read_nd_word(bytes, 4)),
                preferred_lifetime: lifetime_from_wire(read_nd_word(bytes, 8)),
                prefix_addr: value.to_be_bytes(),
            }))
        }
        _ => None,
    }
}

fn read_nd_word(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Link<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    /// `Interface.Addressed`, RFC 2464 section 7 and IEEE 802.3 clause 3.
    fn addressed(&self, destination: Mac) -> bool {
        if destination == self.config.mac
            || destination == [255; 6]
            || destination == multicast_mac(ndp::ALL_NODES.to_be_bytes())
        {
            return true;
        }
        let mut i = 0;
        while i < self.addresses.len() {
            if let Some(address) = self.addresses.get(i)
                && destination == multicast_mac(crate::solicited_node(address.address))
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Decode alone consumes no frame (`Interface.Engine.receive`).
    /// The default IPv6 layer accepts plain ICMPv6 (RFC 8200 section 4).
    #[must_use]
    pub fn receive(&self, wire: B) -> Option<Action<B>> {
        let frame = match ethernet::decode(wire.as_ref()) {
            Ok(frame) => frame,
            Err(_) => return None,
        };
        if !self.addressed(frame.destination) {
            return None;
        }
        let payload = frame.payload;
        let snap = matches!(payload, ethernet::Payload::Llc(_));
        let Some((kind, data)) = client(wire.as_ref(), payload) else {
            return None;
        };
        if kind == 0x0806 {
            return match decode_arp(&wire.as_ref()[data.start..data.end]) {
                Some(packet) => Some(Action::Arp(packet)),
                None => None,
            };
        }
        if kind == 0x86dd && !snap {
            return match self.decode_nd(wire, data.start, data.end) {
                Ok((ip, message)) => Some(Action::Nd(ip, message, false)),
                Err(_) => None,
            };
        }
        None
    }

    /// `Interface.NdDelivers`, RFC 4861 sections 6.1 and 7.1.
    fn decode_nd(&self, frame: B, start: usize, end: usize) -> Result<(IpFields, NdMessage<B>), B> {
        let parsed = self.parse_nd(&frame.as_ref()[start..end]);
        match parsed {
            Some((ip, body, options_start, options_end)) => Ok((
                ip,
                NdMessage {
                    body,
                    options: NdOptions::Received {
                        frame,
                        start: start + options_start,
                        end: start + options_end,
                        body,
                        configured_mtu: self.config.manual_mtu,
                    },
                },
            )),
            None => Err(frame),
        }
    }

    fn parse_nd(&self, bytes: &[u8]) -> Option<(IpFields, NdBody, usize, usize)> {
        let (envelope, icmp) = match envelope(bytes) {
            Some(envelope) => envelope,
            None => return None,
        };
        let mut parser = match ndp::Message::receiving(envelope, self) {
            Ok(parser) => parser,
            Err(_) => return None,
        };
        let mut body = NdBody::Rs;
        let mut options_start = 0;
        let mut input = Piece::new(Borrowed(icmp));
        let mut valid = true;
        while valid & !input.is_empty() {
            (body, options_start, valid) =
                receive_nd_step(&mut parser, &mut input, body, options_start);
        }
        if !valid {
            return None;
        }
        if let Err(_) = parser.end() {
            return None;
        }
        match parser.next() {
            Some(Ok(Fed::Last(ndp::Event::End))) => Some((
                IpFields {
                    src: envelope.source.to_be_bytes(),
                    dst: envelope.destination.to_be_bytes(),
                    hop_limit: envelope.hop_limit,
                },
                body,
                40 + envelope.extension_length + options_start,
                40 + envelope.extension_length + icmp.len(),
            )),
            _ => None,
        }
    }

    /// Encode a sendable output (`Interface.OutputFrame`). The default IPv6
    /// layer adds no extensions or security (RFC 8200 section 4).
    #[must_use]
    pub fn transmit(&self, output: &Output<B>) -> Option<Wire<B>> {
        if self.config.mac[0] & 1 != 0 {
            return None;
        }
        match output {
            Output::Arp(destination, packet) => {
                let mut bytes = [0; 72];
                let request = arp::Request {
                    hardware: packet.hrd,
                    protocol: packet.pro,
                    operation: packet.op,
                    sender_hardware: &packet.sha,
                    sender_protocol: &packet.spa,
                    target_hardware: &packet.tha,
                    target_protocol: &packet.tpa,
                };
                let mut encoder = match arp::encode(&request) {
                    Some(encoder) => encoder,
                    None => return None,
                };
                let (len, done) = encoder.emit(&mut bytes);
                if !done {
                    return None;
                }
                Some(self.wire(
                    *destination,
                    0x0806,
                    WireContent::control(bytes, len as u16),
                ))
            }
            Output::Ipv4(destination, packet) => {
                self.data_wire(*destination, 0x0800, &packet.datagram)
            }
            Output::Ipv6(destination, packet) => {
                if is_multicast(packet.destination)
                    && *destination != multicast_mac(packet.destination)
                {
                    return None;
                }
                let content = &packet.content;
                match content {
                    Content::Data(datagram) => self.data_wire(*destination, 0x86dd, datagram),
                    Content::Nd(message) => self.nd_wire(*destination, packet, message),
                }
            }
            _ => None,
        }
    }

    fn wire(&self, destination: Mac, kind: u16, content: WireContent<B>) -> Wire<B> {
        let mut head = [0; 14];
        head[..6].copy_from_slice(&destination);
        head[6..12].copy_from_slice(&self.config.mac);
        head[12..].copy_from_slice(&kind.to_be_bytes());
        Wire {
            head,
            content,
            at: 0,
        }
    }

    fn data_wire(&self, destination: Mac, kind: u16, data: &Datagram<B>) -> Option<Wire<B>> {
        // A basic frame carries at most 1500 client octets (IEEE 802.3
        // clause 3.2.7; RFC 894; RFC 2464 section 2).
        if usize::from(data.head_len) > data.head.len() || datagram_len(data) > ETHERNET_MTU {
            return None;
        }
        Some(self.wire(destination, kind, WireContent::data(data.clone())))
    }

    fn nd_wire(
        &self,
        destination: Mac,
        packet: &Packet6<B>,
        message: &NdMessage<B>,
    ) -> Option<Wire<B>> {
        if !self.nd_sendable(packet, message) {
            return None;
        }
        let mut options = [0; 16];
        let option_len = match encode_options(message, &mut options) {
            Some(len) => len,
            None => return None,
        };
        let mut bytes = [0; 72];
        let envelope = ndp::Envelope {
            source: u128::from_be_bytes(packet.source),
            destination: u128::from_be_bytes(packet.destination),
            hop_limit: 255,
            extension_length: 0,
            security_overhead: 0,
            checksum_destination: None,
        };
        let header = match header_from_body(message.body) {
            Some(header) => header,
            None => return None,
        };
        let mut encoder = match ndp::PutMessage::new(envelope, header, &options[..option_len]) {
            Ok(encoder) => encoder,
            Err(_) => return None,
        };
        let (len, done) = encoder.emit(&mut bytes[40..]);
        if !done || len + 40 > usize::from(self.link_mtu) {
            return None;
        }
        bytes[0] = 0x60;
        bytes[4..6].copy_from_slice(&(len as u16).to_be_bytes());
        bytes[6] = 58;
        bytes[7] = 255;
        bytes[8..24].copy_from_slice(&packet.source);
        bytes[24..40].copy_from_slice(&packet.destination);
        Some(self.wire(
            destination,
            0x86dd,
            WireContent::control(bytes, (len + 40) as u16),
        ))
    }

    /// Existential causing event in `LinkMachine.Sendable`, with sender
    /// duties from `Link.Nd.Encodes` (RFC 4861 sections 4 and 7.2.4).
    fn nd_sendable(&self, packet: &Packet6<B>, message: &NdMessage<B>) -> bool {
        if self.link_mtu < 1280 || self.link_mtu > 1500 {
            return false;
        }
        let mut slla = false;
        let mut tlla = false;
        let body = message.body;
        let mut cursor = 0;
        while let Some(option) = message.options.next(&mut cursor) {
            match option {
                NdOption::SourceLinkAddr(mac) => {
                    if mac != self.config.mac {
                        return false;
                    }
                    slla = true;
                }
                NdOption::TargetLinkAddr(mac) => {
                    if matches!(body, NdBody::Na { .. }) && mac != self.config.mac {
                        return false;
                    }
                    tlla = true;
                }
                _ => {}
            }
        }
        match body {
            NdBody::Rs => {
                packet.destination == all_routers()
                    && (self.assigned(packet.source)
                        || (packet.source == unspecified() && !self.any_assigned()))
                    && (packet.source != unspecified() || !slla)
            }
            NdBody::Ns(target) => self.ns_sendable(packet, target, slla),
            NdBody::Na {
                router,
                solicited,
                target,
                ..
            } => {
                !router
                    && self.assigned(packet.source)
                    && self.assigned(target)
                    && !is_multicast(target)
                    && if solicited {
                        !is_multicast(packet.destination) && packet.destination != unspecified()
                    } else {
                        tlla
                    }
            }
            NdBody::Ra { .. } | NdBody::Redirect { .. } => false,
        }
    }

    fn ns_sendable(&self, packet: &Packet6<B>, target: Ip6, slla: bool) -> bool {
        let group = crate::solicited_node(target);
        if is_multicast(target) || (packet.destination != target && packet.destination != group) {
            return false;
        }
        if packet.source == unspecified() {
            let tentative = match self.local_address(target) {
                Some(a) => {
                    let status = a.status;
                    matches!(status, AddressStatus::Tentative) && alive(self.now, a.valid_until)
                }
                None => false,
            };
            tentative && !slla && packet.destination == group
        } else {
            self.assigned(packet.source) && (!is_multicast(packet.destination) || slla)
        }
    }

    fn any_assigned(&self) -> bool {
        let mut i = 0;
        while i < self.addresses.len() {
            if let Some(a) = self.addresses.get(i)
                && self.assigned(a.address)
            {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// Fixed fields for the shared RFC 4861 section 4 encoder.
fn header_from_body(body: NdBody) -> Option<ndp::Header> {
    match body {
        NdBody::Rs => Some(ndp::Header::RouterSolicitation),
        NdBody::Ns(target) => Some(ndp::Header::NeighborSolicitation {
            target: u128::from_be_bytes(target),
        }),
        NdBody::Na {
            router,
            solicited,
            override_,
            target,
        } => Some(ndp::Header::NeighborAdvertisement {
            router,
            solicited,
            overrides: override_,
            target: u128::from_be_bytes(target),
        }),
        NdBody::Ra { .. } | NdBody::Redirect { .. } => None,
    }
}

fn lifetime_to_wire(lifetime: Lifetime) -> Option<u32> {
    match lifetime {
        Lifetime::Infinity => Some(u32::MAX),
        Lifetime::Seconds(n) => {
            if n < u64::from(u32::MAX) {
                Some(n as u32)
            } else {
                None
            }
        }
    }
}

/// `Link.Nd.optionSenderOk`, RFC 4861 section 4.6 and RFC 2464 section 6.
fn option_to_wire(option: NdOption) -> Option<ndp::NdOption> {
    match option {
        NdOption::SourceLinkAddr(mac) => Some(ndp::NdOption::SourceLinkLayer(mac)),
        NdOption::TargetLinkAddr(mac) => Some(ndp::NdOption::TargetLinkLayer(mac)),
        NdOption::Mtu(mtu) => Some(ndp::NdOption::Mtu(mtu)),
        NdOption::PrefixInfo(p) => {
            if p.prefix_length > 128 || mask_prefix(p.prefix_addr, p.prefix_length) != p.prefix_addr
            {
                return None;
            }
            let valid_lifetime = match lifetime_to_wire(p.valid_lifetime) {
                Some(lifetime) => lifetime,
                None => return None,
            };
            let preferred_lifetime = match lifetime_to_wire(p.preferred_lifetime) {
                Some(lifetime) => lifetime,
                None => return None,
            };
            if preferred_lifetime > valid_lifetime {
                return None;
            }
            Some(ndp::NdOption::PrefixInformation(ndp::PrefixInformation {
                prefix_len: p.prefix_length as u8,
                on_link: p.on_link,
                autonomous: p.autonomous,
                valid_lifetime,
                preferred_lifetime,
                prefix: u128::from_be_bytes(p.prefix_addr),
            }))
        }
    }
}

fn encode_options<B: AsRef<[u8]>>(message: &NdMessage<B>, bytes: &mut [u8]) -> Option<usize> {
    let mut used = 0;
    let mut cursor = 0;
    while let Some(option) = message.options.next(&mut cursor) {
        let option = match option_to_wire(option) {
            Some(option) => option,
            None => return None,
        };
        let mut encoder = match ndp::PutOption::new(option, &[]) {
            Ok(encoder) => encoder,
            Err(_) => return None,
        };
        let (count, done) = encoder.emit(&mut bytes[used..]);
        if !done {
            return None;
        }
        used += count;
    }
    Some(used)
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> ndp::ReceiverView for &Link<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    fn role(&self) -> ndp::Role {
        ndp::Role::Host
    }
    fn valid(&self, target: u128) -> bool {
        self.assigned(target.to_be_bytes())
    }
    fn proxied(&self, _: u128) -> bool {
        false
    }
    fn tentative(&self, target: u128) -> bool {
        match self.local_address(target.to_be_bytes()) {
            Some(a) => {
                let status = a.status;
                matches!(status, AddressStatus::Tentative) && alive(self.now, a.valid_until)
            }
            None => false,
        }
    }
    fn first_hop(&self, destination: u128) -> Option<u128> {
        match self.current_hop(destination.to_be_bytes()) {
            Some(hop) => Some(u128::from_be_bytes(hop)),
            None => None,
        }
    }
    fn configured_mtu(&self) -> Option<u32> {
        let configured = self.config.manual_mtu;
        match configured {
            Some(mtu) => Some(u32::from(mtu)),
            None => None,
        }
    }
}

#[cfg(test)]
pub(crate) fn whole_frame_examples() {
    tests::whole_frame_examples();
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec::Vec;

    type TestHost = Host<Vec<u8>, 65, 65, 65, 130, 3, 65, 16, 32, 8257, 65, 65, 125000>;
    const LOCAL4: Ip4 = [192, 0, 2, 1];
    const PEER4: Ip4 = [192, 0, 2, 2];
    const PEER_MAC: Mac = [2, 0, 0, 0, 0, 2];

    pub(super) fn whole_frame_examples() {
        let mut config = crate::tests::config();
        config.ipv4 = std::vec![LOCAL4];
        config.dup_addr_detect_transmits = 0;
        let link = crate::tests::TestLink::new_with(config, &mut crate::tests::Zero)
            .expect("valid interface");
        let mut host = Host::new(link);
        assert!(host.room());
        assert_eq!(host.wake(), Some(Time(1)));
        while Source::<Up<UpItem<Vec<u8>>>>::next(&mut host).is_some() {}
        send_ipv4(&mut host);
        check_arp_request(&mut host);
        answer_arp_request(&mut host);
        send_ipv4(&mut host);
        check_ipv4(&mut host);
        answer_neighbor_solicitation(&mut host);
    }

    fn send_ipv4(host: &mut TestHost) {
        let mut head = [0; 72];
        head[0] = 0x45;
        head[2..4].copy_from_slice(&24u16.to_be_bytes());
        head[12..16].copy_from_slice(&LOCAL4);
        head[16..20].copy_from_slice(&PEER4);
        let command = Command::Send(Next {
            datagram: Datagram {
                head,
                head_len: 20,
                body: std::vec![1, 2, 3, 4],
            },
            next_hop: IpAddress::V4(PEER4),
        });
        let mut input = fictionet_core::FromIter(core::iter::once(Down(command)));
        assert!(Room::<Down<Command<Vec<u8>>>>::room(host));
        assert_eq!(SM::step(host, Time(0), &mut input), Some(Time(0)));
        assert!(input.next().is_none());
        assert!(Holds::<Down<Wire<Vec<u8>>>>::holds(host));
    }

    fn next_wire(host: &mut TestHost) -> Vec<u8> {
        let Down(wire) = Source::<Down<Wire<Vec<u8>>>>::next(host).expect("wire output");
        let mut wire = wire;
        let mut bytes = alloc::vec![0; wire.len()];
        assert_eq!(wire.emit(&mut bytes), (bytes.len(), true));
        assert!(ethernet::decode(&bytes).is_ok());
        bytes
    }

    fn client(bytes: &[u8], kind: u16) -> &[u8] {
        let frame = ethernet::decode(bytes).expect("Ethernet frame");
        let ethernet::Payload::Typed(found, span) = frame.payload else {
            panic!("typed frame");
        };
        assert_eq!(found, kind);
        &bytes[span.start..span.end]
    }

    fn check_arp_request(host: &mut TestHost) {
        let bytes = next_wire(host);
        let frame = ethernet::decode(&bytes).expect("Ethernet frame");
        assert_eq!(frame.destination, [255; 6]);
        assert_eq!(frame.source, host.link.config.mac);
        let data = client(&bytes, 0x0806);
        let packet = arp::decode(data).expect("ARP request");
        assert_eq!(packet.header.operation.get(), 1);
        assert_eq!(packet.header.hardware.get(), 1);
        assert_eq!(packet.header.protocol.get(), 0x0800);
        assert_eq!(
            packet.sender_hardware.of(data),
            Some(host.link.config.mac.as_slice())
        );
        assert_eq!(packet.sender_protocol.of(data), Some(LOCAL4.as_slice()));
        assert_eq!(packet.target_protocol.of(data), Some(PEER4.as_slice()));
    }

    fn frame(destination: Mac, source: Mac, kind: u16, bytes: &[u8]) -> Vec<u8> {
        let request = ethernet::Request {
            destination,
            source,
            tag: None,
            body: ethernet::Client::Typed(kind),
            data: bytes,
        };
        let mut encoder = ethernet::encode(&request).expect("valid Ethernet request");
        let mut output = std::vec![0; 1996];
        let (used, done) = encoder.emit(&mut output);
        assert!(done);
        output.truncate(used);
        output
    }

    fn receive(host: &mut TestHost, bytes: Vec<u8>) {
        let mut input = fictionet_core::FromIter(core::iter::once(Up(bytes)));
        assert!(Room::<Up<Vec<u8>>>::room(host));
        assert_eq!(SM::step(host, Time(0), &mut input), Some(Time(0)));
        assert!(input.next().is_none());
    }

    fn answer_arp_request(host: &mut TestHost) {
        let request = arp::Request {
            hardware: 1,
            protocol: 0x0800,
            operation: 1,
            sender_hardware: &PEER_MAC,
            sender_protocol: &PEER4,
            target_hardware: &[0; 6],
            target_protocol: &LOCAL4,
        };
        let mut encoder = arp::encode(&request).expect("valid ARP request");
        let mut packet = [0; 28];
        assert_eq!(encoder.emit(&mut packet), (28, true));
        receive(host, frame([255; 6], PEER_MAC, 0x0806, &packet));
        check_ipv4(host);
        let bytes = next_wire(host);
        let envelope = ethernet::decode(&bytes).expect("ARP Ethernet frame");
        assert_eq!(envelope.destination, PEER_MAC);
        let data = client(&bytes, 0x0806);
        let decoded = arp::decode(data).expect("ARP reply");
        assert_eq!(decoded.header.operation.get(), 2);
        assert_eq!(
            decoded.sender_hardware.of(data),
            Some(host.link.config.mac.as_slice())
        );
        assert_eq!(decoded.sender_protocol.of(data), Some(LOCAL4.as_slice()));
        assert_eq!(decoded.target_hardware.of(data), Some(PEER_MAC.as_slice()));
        assert_eq!(decoded.target_protocol.of(data), Some(PEER4.as_slice()));
    }

    fn check_ipv4(host: &mut TestHost) {
        let bytes = next_wire(host);
        let envelope = ethernet::decode(&bytes).expect("IPv4 Ethernet frame");
        assert_eq!(envelope.destination, PEER_MAC);
        assert_eq!(envelope.source, host.link.config.mac);
        let data = client(&bytes, 0x0800);
        assert_eq!(data[0] >> 4, 4);
        assert_eq!(&data[12..16], &LOCAL4);
        assert_eq!(&data[16..20], &PEER4);
        assert_eq!(&data[20..24], &[1, 2, 3, 4]);
        assert!(data[24..].iter().all(|byte| *byte == 0));
    }

    fn solicitation(source: Ip6, target: Ip6) -> Vec<u8> {
        let destination = crate::solicited_node(target);
        let envelope = ndp::Envelope {
            source: u128::from_be_bytes(source),
            destination: u128::from_be_bytes(destination),
            hop_limit: 255,
            extension_length: 0,
            security_overhead: 0,
            checksum_destination: None,
        };
        let mut option = [0; 8];
        let mut encoder = ndp::PutOption::new(ndp::NdOption::SourceLinkLayer(PEER_MAC), &[])
            .expect("source link address");
        assert_eq!(encoder.emit(&mut option), (8, true));
        let mut encoder = ndp::PutMessage::new(
            envelope,
            ndp::Header::NeighborSolicitation {
                target: u128::from_be_bytes(target),
            },
            &option,
        )
        .expect("valid neighbor solicitation");
        let mut packet = [0; 72];
        assert_eq!(encoder.emit(&mut packet[40..]), (32, true));
        packet[0] = 0x60;
        packet[4..6].copy_from_slice(&32u16.to_be_bytes());
        packet[6] = 58;
        packet[7] = 255;
        packet[8..24].copy_from_slice(&source);
        packet[24..40].copy_from_slice(&destination);
        frame(multicast_mac(destination), PEER_MAC, 0x86dd, &packet)
    }

    fn answer_neighbor_solicitation(host: &mut TestHost) {
        let target = host.link.own_link_local();
        let mut source = [0; 16];
        source[0] = 0xfe;
        source[1] = 0x80;
        source[15] = 2;
        receive(host, solicitation(source, target));
        let bytes = next_wire(host);
        let envelope = ethernet::decode(&bytes).expect("NA Ethernet frame");
        assert_eq!(envelope.destination, PEER_MAC);
        let data = client(&bytes, 0x86dd);
        let (ip, message) = host
            .link
            .decode_nd(data.to_vec(), 0, data.len())
            .expect("NA passes codec and checksum");
        assert_eq!(ip.src, target);
        assert_eq!(ip.dst, source);
        assert_eq!(ip.hop_limit, 255);
        let NdBody::Na {
            router,
            solicited,
            override_,
            target: advertised,
        } = message.body
        else {
            panic!("neighbor advertisement");
        };
        assert!(!router);
        assert!(solicited);
        assert!(override_);
        assert_eq!(advertised, target);
        assert!(
            matches!(message.options.get(0), Some(NdOption::TargetLinkAddr(mac))
            if mac == host.link.config.mac)
        );
        assert!(!Holds::<Down<Wire<Vec<u8>>>>::holds(host));
    }

    fn arp_request_frame() -> Vec<u8> {
        let request = arp::Request {
            hardware: 1,
            protocol: 0x0800,
            operation: 1,
            sender_hardware: &PEER_MAC,
            sender_protocol: &PEER4,
            target_hardware: &[0; 6],
            target_protocol: &LOCAL4,
        };
        let mut encoder = arp::encode(&request).expect("valid ARP request");
        let mut packet = [0; 28];
        assert_eq!(encoder.emit(&mut packet), (28, true));
        frame([255; 6], PEER_MAC, 0x0806, &packet)
    }

    fn tight_host(work: Option<u64>) -> TestHost {
        let mut config = crate::tests::config();
        config.ipv4 = std::vec![LOCAL4];
        config.dup_addr_detect_transmits = 0;
        if let Some(work) = work {
            config.work_capacity = work;
        }
        let link = crate::tests::TestLink::new_with(config, &mut crate::tests::Zero)
            .expect("valid interface");
        let mut host = Host::new(link);
        while Source::<Up<UpItem<Vec<u8>>>>::next(&mut host).is_some() {}
        host
    }

    /// RFC 826 Packet Reception gives no leave to drop a request the station
    /// cannot store: the frame waits and is answered once storage is free.
    #[test]
    fn a_refused_request_waits_and_is_answered() {
        crate::tests::run(refused_request_waits);
    }

    fn refused_request_waits() {
        let full = tight_host(None).link.work_reserve();
        let mut host = tight_host(Some(u64::try_from(full).expect("small reserve")));
        receive(&mut host, arp_request_frame());
        assert!(host.holds_frame());
        assert!(!Room::<Up<Vec<u8>>>::room(&host));
        assert!(Room::<Down<Command<Vec<u8>>>>::room(&host));
        assert!(host.link.arp.is_empty());
        assert!(!Holds::<Down<Wire<Vec<u8>>>>::holds(&host));
        // No second frame is taken while the first waits.
        let mut second = fictionet_core::FromIter(core::iter::once(Up(arp_request_frame())));
        let _ = SM::step(&mut host, Time(0), &mut second);
        assert!(second.next().is_some());
        // Withdrawing the address frees storage; the frame is offered again
        // when the clock moves, and the request is answered.
        let local = host.link.own_link_local();
        let mut withdraw =
            fictionet_core::FromIter(core::iter::once(Down(Command::Withdraw(local))));
        let _ = SM::step(&mut host, Time(0), &mut withdraw);
        assert!(host.holds_frame());
        let mut none = fictionet_core::FromIter(core::iter::empty::<Up<Vec<u8>>>());
        let _ = SM::step(&mut host, Time(1), &mut none);
        assert!(!host.holds_frame());
        assert!(Room::<Up<Vec<u8>>>::room(&host));
        // The tick also sends a Router Solicitation; the reply is the ARP frame.
        let bytes = loop {
            let bytes = next_wire(&mut host);
            let sent = ethernet::decode(&bytes).expect("Ethernet frame");
            if matches!(sent.payload, ethernet::Payload::Typed(0x0806, _)) {
                break bytes;
            }
        };
        let envelope = ethernet::decode(&bytes).expect("ARP Ethernet frame");
        assert_eq!(envelope.destination, PEER_MAC);
        let data = client(&bytes, 0x0806);
        let decoded = arp::decode(data).expect("ARP reply");
        assert_eq!(decoded.header.operation.get(), 2);
        assert_eq!(decoded.sender_protocol.of(data), Some(LOCAL4.as_slice()));
        assert_eq!(decoded.target_protocol.of(data), Some(PEER4.as_slice()));
    }

    /// RFC 4862 section 5.4.5: with IP operation disabled the node silently
    /// drops received IPv6 packets. IPv4 still goes up.
    #[test]
    fn disabled_ip_operation_drops_received_ipv6() {
        crate::tests::run(disabled_drops_ipv6);
    }

    fn disabled_drops_ipv6() {
        let mut host = tight_host(None);
        let mac = host.link.config.mac;
        let mut packet = std::vec![0; 48];
        packet[0] = 0x60;
        packet[5] = 8;
        packet[6] = 17;
        receive(&mut host, frame(mac, PEER_MAC, 0x86dd, &packet));
        assert!(matches!(
            Source::<Up<UpItem<Vec<u8>>>>::next(&mut host),
            Some(Up(UpItem::Received(IpInput::Ipv6 { .. })))
        ));
        host.link.ipv6_enabled = false;
        receive(&mut host, frame(mac, PEER_MAC, 0x86dd, &packet));
        assert!(Source::<Up<UpItem<Vec<u8>>>>::next(&mut host).is_none());
        let mut datagram = std::vec![0; 46];
        datagram[0] = 0x45;
        receive(&mut host, frame(mac, PEER_MAC, 0x0800, &datagram));
        assert!(matches!(
            Source::<Up<UpItem<Vec<u8>>>>::next(&mut host),
            Some(Up(UpItem::Received(IpInput::Ipv4 { .. })))
        ));
    }

    /// RFC 4861 section 6.3.4 and RFC 4862 section 5.5.3 b): a host ignores
    /// a Prefix Information option for the link-local prefix whatever its
    /// flags, and keeps one for another prefix.
    #[test]
    fn link_local_prefix_options_are_ignored() {
        for flags in [0u8, 0x40, 0x80, 0xc0] {
            let mut option = [0u8; 32];
            option[0] = 3;
            option[1] = 4;
            option[2] = 64;
            option[3] = flags;
            option[16] = 0xfe;
            option[17] = 0x80;
            let body = NdBody::Ra {
                hop: None,
                managed: false,
                other: false,
                lifetime: 0,
                reachable: None,
                retrans: None,
            };
            let mut cursor = 0;
            assert!(next_nd_option(&option, body, None, &mut cursor).is_none());
            option[16] = 0x20;
            option[17] = 0x01;
            cursor = 0;
            assert!(matches!(
                next_nd_option(&option, body, None, &mut cursor),
                Some(NdOption::PrefixInfo(_))
            ));
        }
    }

    /// A length frame carrying `data` behind the RFC 1042 LLC and SNAP
    /// headers, padded to the minimum frame size.
    fn snap_frame(destination: Mac, source: Mac, kind: u16, data: &[u8]) -> Vec<u8> {
        let mut llc = std::vec![170, 170, 3, 0, 0, 0];
        llc.extend_from_slice(&kind.to_be_bytes());
        llc.extend_from_slice(data);
        let request = ethernet::Request {
            destination,
            source,
            tag: None,
            body: ethernet::Client::Llc,
            data: &llc,
        };
        let mut encoder = ethernet::encode(&request).expect("valid length frame");
        let mut output = std::vec![0; 1996];
        let (used, done) = encoder.emit(&mut output);
        assert!(done);
        output.truncate(used);
        output
    }

    /// RFC 1122 section 2.3.3: RFC 1042 packets are received intermixed
    /// with RFC 894 packets. An ARP request in one is answered, and an
    /// IPv4 datagram in one goes up to IP without its pad.
    #[test]
    fn rfc_1042_packets_are_received() {
        crate::tests::run(snap_received);
    }

    fn snap_received() {
        let mut host = tight_host(None);
        let mac = host.link.config.mac;
        let request = arp_request_frame();
        let packet = client(&request, 0x0806)[..28].to_vec();
        receive(&mut host, snap_frame([255; 6], PEER_MAC, 0x0806, &packet));
        let bytes = next_wire(&mut host);
        let data = client(&bytes, 0x0806);
        let decoded = arp::decode(data).expect("ARP reply");
        assert_eq!(decoded.header.operation.get(), 2);
        assert_eq!(decoded.target_protocol.of(data), Some(PEER4.as_slice()));
        let mut datagram = std::vec![0; 20];
        datagram[0] = 0x45;
        datagram[3] = 20;
        receive(&mut host, snap_frame(mac, PEER_MAC, 0x0800, &datagram));
        let Some(Up(UpItem::Received(IpInput::Ipv4 { bytes, data, cast }))) =
            Source::<Up<UpItem<Vec<u8>>>>::next(&mut host)
        else {
            panic!("IPv4 for IP");
        };
        assert_eq!(cast, LinkCast::Unicast);
        assert_eq!(&bytes[data.start..data.end], datagram.as_slice());
        // Another SSAP is not RFC 1042's, and IPv6 is not carried this way.
        let mut other = snap_frame(mac, PEER_MAC, 0x0800, &datagram);
        other[15] = 6;
        receive(&mut host, other);
        receive(&mut host, snap_frame(mac, PEER_MAC, 0x86dd, &[0x60; 40]));
        assert!(Source::<Up<UpItem<Vec<u8>>>>::next(&mut host).is_none());
    }

    #[test]
    fn scatter_datagram_emits_header_body_and_minimum_padding() {
        let mut head = [0; 72];
        head[..3].copy_from_slice(&[0x45, 0, 7]);
        let datagram = Datagram {
            head,
            head_len: 3,
            body: [8, 9],
        };
        let mut wire = Wire {
            head: [17; 14],
            content: WireContent::data(datagram),
            at: 0,
        };
        let mut bytes = [1; 60];
        for chunk in bytes.chunks_mut(7) {
            let (used, _) = wire.emit(chunk);
            assert_eq!(used, chunk.len());
        }
        assert_eq!(&bytes[..14], &[17; 14]);
        assert_eq!(&bytes[14..19], &[0x45, 0, 7, 8, 9]);
        assert!(bytes[19..].iter().all(|byte| *byte == 0));
        assert!(wire.next().is_none());
    }

    #[test]
    fn outgoing_ip_source_crosses_the_scatter_boundary() {
        let mut head = [0; 72];
        head[0] = 0x45;
        head[12..14].copy_from_slice(&[192, 0]);
        let frame = Next {
            datagram: Datagram {
                head,
                head_len: 14,
                body: [2, 8],
            },
            next_hop: IpAddress::V4([192, 0, 2, 1]),
        };
        let Some(Action::Send4(packet)) = send_action(&frame) else {
            panic!("IPv4 becomes an IPv4 send");
        };
        assert_eq!(packet.source, [192, 0, 2, 8]);
        assert_eq!(packet.destination, [192, 0, 2, 1]);
        assert_eq!(packet.datagram.body, [2, 8]);
    }

    #[test]
    fn received_options_retain_frame_order_and_codec_filtering() {
        crate::tests::run(check_received_options);
    }

    fn check_received_options() {
        let mut config = crate::tests::config();
        config.manual_mtu = Some(1400);
        let link = crate::tests::TestLink::new_with(config, &mut crate::tests::Zero)
            .expect("configured storage fits");
        let bytes = advertisement_options();
        let address = bytes.as_ptr();
        let Some(Action::Nd(_, message, false)) = link.receive(bytes) else {
            panic!("valid router advertisement");
        };
        let NdOptions::Received {
            frame, start, end, ..
        } = &message.options
        else {
            panic!("retained received buffer");
        };
        assert_eq!(frame.as_ptr(), address);
        assert!(*start < *end);
        assert_eq!(message.options.len(), 5);
        assert!(matches!(
            message.options.get(0),
            Some(NdOption::SourceLinkAddr(PEER_MAC))
        ));
        let Some(NdOption::PrefixInfo(prefix)) = message.options.get(1) else {
            panic!("normalized prefix");
        };
        assert_eq!(prefix.prefix_length, 64);
        assert_eq!(
            u128::from_be_bytes(prefix.prefix_addr),
            0x2001_0db8_u128 << 96
        );
        let Some(NdOption::PrefixInfo(prefix)) = message.options.get(2) else {
            panic!("default prefix");
        };
        assert_eq!(prefix.prefix_addr, [0; 16]);
        assert!(matches!(
            message.options.get(3),
            Some(NdOption::SourceLinkAddr([2, 0, 0, 0, 0, 3]))
        ));
        assert!(matches!(message.options.get(4), Some(NdOption::Mtu(1400))));
        assert!(message.options.get(5).is_none());
        compare_received_codec(&link, frame, &message.options);
    }

    fn advertisement_options() -> Vec<u8> {
        let prefix = |length, address| {
            ndp::NdOption::PrefixInformation(ndp::PrefixInformation {
                prefix_len: length,
                on_link: true,
                autonomous: true,
                valid_lifetime: 300,
                preferred_lifetime: 200,
                prefix: address,
            })
        };
        let options = [
            ndp::NdOption::SourceLinkLayer(PEER_MAC),
            ndp::NdOption::TargetLinkLayer(PEER_MAC),
            ndp::NdOption::Mtu(1200),
            prefix(64, 0xfe80_u128 << 112),
            prefix(64, (0x2001_0db8_u128 << 96) | 1234),
            prefix(0, 1234),
            ndp::NdOption::Mtu(1450),
            ndp::NdOption::SourceLinkLayer([2, 0, 0, 0, 0, 3]),
            ndp::NdOption::Mtu(1400),
        ];
        let mut bytes = std::vec![0; 256];
        let mut used = 0;
        for option in options {
            let mut encoder = ndp::PutOption::new(option, &[]).expect("valid option");
            let (length, done) = encoder.emit(&mut bytes[used..]);
            assert!(done);
            used += length;
        }
        bytes[used..used + 8].copy_from_slice(&[99, 1, 0, 0, 0, 0, 0, 0]);
        used += 8;
        let envelope = ndp::Envelope {
            source: (0xfe80_u128 << 112) | 2,
            destination: ndp::ALL_NODES,
            hop_limit: 255,
            extension_length: 8,
            security_overhead: 0,
            checksum_destination: None,
        };
        let header = ndp::Header::RouterAdvertisement {
            cur_hop_limit: 64,
            managed: false,
            other: false,
            router_lifetime: 100,
            reachable_time: 0,
            retrans_timer: 0,
        };
        // Two prefixes set bits after their prefix length, which a sender
        // must not (RFC 4861 section 4.6.2) and the encoder refuses; the
        // peer's message is the header as the encoder writes it, then these
        // options as they are, under a correct checksum (RFC 4443 2.3).
        let mut encoder = ndp::PutMessage::new(envelope, header, &[]).expect("valid advertisement");
        let mut packet = std::vec![0; 512];
        let (head, done) = encoder.emit(&mut packet[48..]);
        assert!(done);
        packet[48 + head..48 + head + used].copy_from_slice(&bytes[..used]);
        let length = head + used;
        packet[50..52].copy_from_slice(&[0, 0]);
        let mut sum = fictionet_codec::checksum::Internet::new();
        use fictionet_codec::parse::Bytewise;
        sum.run(&envelope.source.to_be_bytes());
        sum.run(&envelope.destination.to_be_bytes());
        sum.run(&(length as u32).to_be_bytes());
        sum.run(&[0, 0, 0, 58]);
        sum.run(&packet[48..48 + length]);
        packet[50..52].copy_from_slice(&sum.value().to_be_bytes());
        packet[0] = 0x60;
        packet[4..6].copy_from_slice(&((length + 8) as u16).to_be_bytes());
        packet[6] = 60;
        packet[7] = 255;
        packet[8..24].copy_from_slice(&envelope.source.to_be_bytes());
        packet[24..40].copy_from_slice(&envelope.destination.to_be_bytes());
        packet[40] = 58;
        packet.truncate(48 + length + 16);
        frame(
            multicast_mac(envelope.destination.to_be_bytes()),
            PEER_MAC,
            0x86dd,
            &packet,
        )
    }

    fn compare_received_codec(
        link: &crate::tests::TestLink,
        frame: &[u8],
        options: &NdOptions<Vec<u8>>,
    ) {
        let (envelope, bytes) = envelope(client(frame, 0x86dd)).expect("IPv6 envelope");
        let mut parser = ndp::Message::receiving(envelope, link).expect("receiver");
        let mut input = Piece::new(Borrowed(bytes));
        let mut cursor = 0;
        while !input.is_empty() {
            parser.step(Time(0), &mut input);
            if let Some(Ok(Fed::More(ndp::Event::Option(wire)))) = parser.next() {
                let decoded = options.next(&mut cursor).expect("retained codec option");
                match (wire, decoded) {
                    (ndp::NdOption::SourceLinkLayer(a), NdOption::SourceLinkAddr(b)) => {
                        assert_eq!(a, b)
                    }
                    (ndp::NdOption::Mtu(a), NdOption::Mtu(b)) => assert_eq!(a, b),
                    (ndp::NdOption::PrefixInformation(a), NdOption::PrefixInfo(b)) => {
                        assert_eq!(a.prefix, u128::from_be_bytes(b.prefix_addr));
                        assert_eq!(u64::from(a.prefix_len), b.prefix_length);
                        assert_eq!(a.on_link, b.on_link);
                        assert_eq!(a.autonomous, b.autonomous);
                        assert_eq!(lifetime_from_wire(a.valid_lifetime), b.valid_lifetime);
                        assert_eq!(
                            lifetime_from_wire(a.preferred_lifetime),
                            b.preferred_lifetime
                        );
                    }
                    _ => panic!("retained option follows codec order"),
                }
            }
        }
        assert!(parser.end().is_ok());
        assert!(options.next(&mut cursor).is_none());
    }

    #[test]
    fn default_ipv6_layer_follows_exact_extensions_and_rejects_fragments() {
        let repeated = [
            60, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 58, 0, 0, 0, 0, 0, 0, 0, 135,
        ];
        assert_eq!(extension_length(0, &repeated), Some(24));
        assert_eq!(extension_length(44, &repeated), None);
        assert_eq!(extension_length(50, &repeated), None);
        assert_eq!(extension_length(51, &repeated), None);
        assert_eq!(extension_length(60, &[0, 0, 0, 0, 0, 0, 0, 0]), None);
        assert_eq!(extension_length(43, &[58, 0, 0, 1, 0, 0, 0, 0]), None);
        assert_eq!(extension_length(60, &[58, 1, 0, 0, 0, 0, 0, 0]), None);
    }
}
