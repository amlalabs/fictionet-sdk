//! The two-way host of `LinkMachine`, with Ethernet framing from RFC 894
//! and RFC 2464 and discovery validation from RFC 4861.

use fictionet_codec::parse::{Borrowed, Span};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::{Down, Holds, Piece, Room, SM, Source, Time, Up, Wake};
use fictionet_proto_link::{arp, ethernet, ndp};

use crate::engine::Link;
use crate::rows::Rows;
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
#[derive(Clone, Debug)]
pub struct WireContent<B> {
    /// A caller-owned IP datagram. When present, its header and body are
    /// the client data and the control fields are unused (RFC 894;
    /// RFC 2464 section 3).
    pub datagram: Option<Datagram<B>>,
    /// Encoded ARP or IPv6 discovery client data, used when `datagram` is
    /// absent. Only the first `control_len` octets are sent (RFC 826;
    /// RFC 4861 section 4).
    pub control: [u8; 1982],
    /// Number of initialized client octets in `control`, excluding the
    /// Ethernet header and padding; at most the array's length.
    pub control_len: u16,
}

impl<B> WireContent<B> {
    fn data(datagram: Datagram<B>) -> Self {
        Self {
            datagram: Some(datagram),
            control: [0; 1982],
            control_len: 0,
        }
    }

    const fn control(control: [u8; 1982], control_len: u16) -> Self {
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

/// All octets of an Ethernet frame, without FCS (`Interface.OutputFrame`).
pub struct WireOctets<'a, B> {
    wire: &'a Wire<B>,
    at: usize,
}

impl<B: AsRef<[u8]>> Iterator for WireOctets<'_, B> {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        if self.at >= self.wire.len() {
            return None;
        }
        let byte = self.wire.byte(self.at);
        self.at += 1;
        Some(byte)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.wire.len().saturating_sub(self.at);
        (left, Some(left))
    }
}

impl<B: AsRef<[u8]>> ExactSizeIterator for WireOctets<'_, B> {}

impl<B: AsRef<[u8]>> Wire<B> {
    /// Every frame octet in order, including Ethernet padding (RFC 894).
    #[must_use]
    pub const fn octets(&self) -> WireOctets<'_, B> {
        WireOctets { wire: self, at: 0 }
    }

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
        length <= MAX_ETHERNET_PAYLOAD && (length < 16 || matches!(next_hop, IpAddress::V6(_)))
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

/// Whether this event goes onto Ethernet (`Interface.Output.onWire`).
fn on_wire<B>(output: &Output<B>) -> bool {
    matches!(
        output,
        Output::Arp(..) | Output::Ipv4(..) | Output::Ipv6(..)
    )
}

/// State of `LinkMachine.Host`: protocol state and items waiting for IP.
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
        }
    }

    /// Admission reserve (`LinkMachine.reserve`), RFC 4861 section 4.6.
    fn reserve(&self) -> u128 {
        u128::from(self.link.config.work_capacity)
            + 4 * 8191
            + u128::from(self.link.config.queue_capacity)
            + 5
    }

    /// Item-independent admission (`LinkMachine.room`).
    #[must_use]
    pub fn room(&self) -> bool {
        self.pending.len() as u128 + self.link.out.len() as u128 + self.reserve()
            <= u128::from(self.link.config.output_capacity)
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

    /// Advance one millisecond at a time (`LinkMachine.Ticks`).
    fn ticks(&mut self, now: Time) -> bool {
        let due = self.link.now < now.0;
        while self.link.now < now.0 {
            if self.link.step(Action::Tick).is_some() {
                break;
            }
        }
        due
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
    fn take_frame(&mut self, bytes: B) {
        let frame = match ethernet::decode(bytes.as_ref()) {
            Ok(frame) => frame,
            Err(_) => return,
        };
        if !self.link.addressed(frame.destination) {
            return;
        }
        let payload = frame.payload;
        let ethernet::Payload::Typed(kind, data) = payload else {
            return;
        };
        let client = &bytes.as_ref()[data.start..data.end];
        if kind == 0x0806 {
            if let Some(packet) = decode_arp(client) {
                let _ = self.link.step(Action::Arp(packet));
            }
        } else {
            if kind == 0x86dd
                && let Some((ip, message)) = self.link.decode_nd(client)
            {
                let _ = self.link.step(Action::Nd(ip, message, false));
                return;
            }
            if let Some(input) = ethernet_input(bytes, data, kind, frame.destination) {
                let _ = self.pending.push(UpItem::Received(input));
            }
        }
    }

    /// Pending items precede engine events (`LinkMachine.GiveUp`).
    fn give_up(&mut self) -> Option<UpItem<B>> {
        if !self.pending.is_empty() {
            return self.pending.remove(0);
        }
        let mut i = 0;
        while i < self.link.out.len() {
            let wire = match self.link.out.get(i) {
                Some(output) => on_wire(output),
                None => true,
            };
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
            let wire = match self.link.out.get(i) {
                Some(output) => self.link.transmit(output),
                None => None,
            };
            if let Some(wire) = wire {
                let _ = self.link.out.remove(i);
                let mut earlier = 0;
                while earlier < i {
                    let remove = match self.link.out.get(earlier) {
                        Some(output) => on_wire(output),
                        None => false,
                    };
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
        hrd: decoded.header.hardware,
        pro: decoded.header.protocol,
        op: decoded.header.operation,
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
        let mut room = self.room();
        let mut did = self.ticks(now);
        while room {
            let Some(Down(command)) = inputs.next() else {
                break;
            };
            self.take_command(command);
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

/// `Link.Nd.interpret`, RFC 4861 section 4.6. Unknown options are ignored.
fn option_from_wire(option: ndp::NdOption) -> Option<NdOption> {
    match option {
        ndp::NdOption::SourceLinkLayer(mac) => Some(NdOption::SourceLinkAddr(mac)),
        ndp::NdOption::TargetLinkLayer(mac) => Some(NdOption::TargetLinkAddr(mac)),
        ndp::NdOption::Mtu(mtu) => Some(NdOption::Mtu(mtu)),
        ndp::NdOption::PrefixInformation(p) => Some(NdOption::PrefixInfo(PrefixInfo {
            prefix_length: u64::from(p.prefix_len),
            on_link: p.on_link,
            autonomous: p.autonomous,
            valid_lifetime: lifetime_from_wire(p.valid_lifetime),
            preferred_lifetime: lifetime_from_wire(p.preferred_lifetime),
            prefix_addr: p.prefix.to_be_bytes(),
        })),
        ndp::NdOption::RedirectedHeader(_) | ndp::NdOption::Unknown { .. } => None,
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
    pub fn receive(&self, wire: &[u8]) -> Option<Action<B>> {
        let frame = match ethernet::decode(wire) {
            Ok(frame) => frame,
            Err(_) => return None,
        };
        if !self.addressed(frame.destination) {
            return None;
        }
        let payload = frame.payload;
        match payload {
            ethernet::Payload::Typed(0x0806, data) => {
                match decode_arp(&wire[data.start..data.end]) {
                    Some(packet) => Some(Action::Arp(packet)),
                    None => None,
                }
            }
            ethernet::Payload::Typed(0x86dd, data) => {
                match self.decode_nd(&wire[data.start..data.end]) {
                    Some((ip, message)) => Some(Action::Nd(ip, message, false)),
                    None => None,
                }
            }
            _ => None,
        }
    }

    /// `Interface.NdDelivers`, RFC 4861 sections 6.1 and 7.1.
    fn decode_nd(&self, bytes: &[u8]) -> Option<(IpFields, NdMessage)> {
        let (envelope, icmp) = match envelope(bytes) {
            Some(envelope) => envelope,
            None => return None,
        };
        let mut parser = match ndp::Message::receiving(envelope, self) {
            Ok(parser) => parser,
            Err(_) => return None,
        };
        let mut message = NdMessage::new(NdBody::Rs);
        let mut input = Piece::new(Borrowed(icmp));
        while !input.is_empty() {
            parser.step(Time(0), &mut input);
            match parser.next() {
                Some(Ok(Fed::More(ndp::Event::Header(header)))) => {
                    message.body = body_from_header(header)
                }
                Some(Ok(Fed::More(ndp::Event::Option(option)))) => {
                    if let Some(option) = option_from_wire(option)
                        && message.options.push(option).is_err()
                    {
                        return None;
                    }
                }
                Some(Err(_)) => return None,
                _ => {}
            }
        }
        if parser.end().is_err() {
            return None;
        }
        match parser.next() {
            Some(Ok(Fed::Last(ndp::Event::End))) => Some((
                IpFields {
                    src: envelope.source.to_be_bytes(),
                    dst: envelope.destination.to_be_bytes(),
                    hop_limit: envelope.hop_limit,
                },
                message,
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
                let mut bytes = [0; 1982];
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
        if usize::from(data.head_len) > data.head.len() || datagram_len(data) > MAX_ETHERNET_PAYLOAD
        {
            return None;
        }
        Some(self.wire(destination, kind, WireContent::data(data.clone())))
    }

    fn nd_wire(
        &self,
        destination: Mac,
        packet: &Packet6<B>,
        message: &NdMessage,
    ) -> Option<Wire<B>> {
        if !self.nd_sendable(packet, message) {
            return None;
        }
        let mut options = [0; 1982];
        let option_len = match encode_options(message, &mut options) {
            Some(len) => len,
            None => return None,
        };
        let mut bytes = [0; 1982];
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
    fn nd_sendable(&self, packet: &Packet6<B>, message: &NdMessage) -> bool {
        if self.link_mtu < 1280 || self.link_mtu > 1500 {
            return false;
        }
        let mut slla = false;
        let mut tlla = false;
        let body = message.body;
        let mut i = 0;
        while i < message.options.len() {
            match message.options.get(i) {
                Some(NdOption::SourceLinkAddr(mac)) => {
                    if *mac != self.config.mac {
                        return false;
                    }
                    slla = true;
                }
                Some(NdOption::TargetLinkAddr(mac)) => {
                    if matches!(body, NdBody::Na { .. }) && *mac != self.config.mac {
                        return false;
                    }
                    tlla = true;
                }
                _ => {}
            }
            i += 1;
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

fn encode_options(message: &NdMessage, bytes: &mut [u8]) -> Option<usize> {
    let mut used = 0;
    let mut i = 0;
    while i < message.options.len() {
        let option = match message.options.get(i) {
            Some(option) => *option,
            None => return None,
        };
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
        i += 1;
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
        let bytes: Vec<u8> = wire.octets().collect();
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
        assert_eq!(packet.header.operation, 1);
        assert_eq!(packet.header.hardware, 1);
        assert_eq!(packet.header.protocol, 0x0800);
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
        assert_eq!(decoded.header.operation, 2);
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
        let target = host.link.link_local_address();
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
            .decode_nd(data)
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
            if *mac == host.link.config.mac)
        );
        assert!(!Holds::<Down<Wire<Vec<u8>>>>::holds(host));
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
