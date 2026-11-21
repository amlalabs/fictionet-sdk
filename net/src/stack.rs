//! The stack a socket set's sockets run on: Fictionet's transports, TCP's
//! host (`fictionet_engine_tcp::host::Tcp`, which reads and writes its
//! segments' octets in place) and
//! UDP (`fictionet_engine_udp::Udp`), routed by core's demux
//! (`fictionet_core::Demux`), and the socket layer
//! (`fictionet_engine_sockets::Sockets`) above both. The interface's IP
//! engine is below the demux ([`crate::iface::Interface::poll`]).
//!
//! Nothing here reads a header or keeps a rule of a protocol. The machines
//! are joined by moving items between them, each one held where the next
//! machine reads it in place until that machine takes it, as the socket
//! layer's own tests join it over TCP. The one change on the way is of a
//! record's shape: IP hands a transport its packet with the ranges of the
//! datagram's parts (`Delivery`), and TCP and UDP take the parts
//! as packets (`Incoming`, `Received`), so a route cuts the packet into
//! them, which copies no octet ([`Buf::part`]).

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::endpoints::Ip as View;
use fictionet_core::pool::Id;
use fictionet_core::{Address, Demux, Down, Holds, On, Room, SM, Source, Stream, Time, Up, Wake};
use fictionet_engine_sockets::{Sockets, sockets, streams};
use fictionet_engine_tcp::host::{Fact, HostConfig, Tcp};
use fictionet_engine_tcp::{
    CallError, Changes, Config as TcpConfig, Endpoint, SendParams, SocketPair, Status,
};
use fictionet_engine_udp::{Config as UdpConfig, IcmpMessage, Udp};
use fictionet_interface_datagrams as datagrams;
use fictionet_interface_datagrams::{LinkCast, Passed};

use crate::buf::{Buf, Packets};
use crate::socket::tcp::SocketBuffer;
use crate::socket::udp::UdpMetadata;

/// The IP engine's memory: on the heap, over the thread's buffers.
pub type IpMemory = fictionet_engine_ip::Heap<Packets>;
/// The IP engine.
pub type Ip = fictionet_engine_ip::Ip<IpMemory>;
/// What IP hands up.
pub type IpUp = fictionet_engine_ip::Up<IpMemory>;
/// What a transport asks of IP.
pub type IpRequest = fictionet_engine_ip::Request<IpMemory>;
/// A datagram IP hands a transport.
type Delivery = fictionet_engine_ip::Datagram<IpMemory>;

/// TCP's memory: on the heap, the sockets' buffers its connections'.
pub type TcpMemory<'a> = fictionet_heap::tcp::Heap<Packets, SocketBuffer<'a>>;
/// TCP's host.
pub type TcpHost<'a> = Tcp<TcpView, TcpMemory<'a>>;
/// What TCP takes from IP.
type TcpUp<'a> = fictionet_engine_tcp::IpUp<TcpMemory<'a>>;
/// What TCP asks of IP.
type TcpRequest<'a> = fictionet_engine_tcp::IpRequest<TcpMemory<'a>>;

/// UDP's memory: on the heap, over the thread's buffers.
pub type UdpMemory = fictionet_heap::udp::Heap<UdpView, (), Buf, Packets>;
/// UDP.
type UdpEngine = Udp<UdpMemory>;
/// What UDP takes from IP.
type UdpUp = fictionet_engine_udp::IpUp<UdpMemory>;
/// What UDP asks of IP.
type UdpRequest = fictionet_engine_udp::IpRequest<UdpMemory>;

/// The socket layer's memory: TCP's types and UDP's.
pub type LayerMemory<'a> = fictionet_heap::sockets::Heap<
    Endpoint,
    SocketPair,
    SocketBuffer<'a>,
    Buf,
    SendParams,
    Changes,
    Status,
    Fact,
    CallError,
    Buf,
    IcmpMessage,
>;
/// The socket layer.
type Layer<'a> = Sockets<LayerMemory<'a>>;
/// The user's call.
pub type Command<'a> = fictionet_engine_sockets::Command<LayerMemory<'a>>;
/// What the user is told.
type Event<'a> = fictionet_engine_sockets::Event<LayerMemory<'a>>;
/// What the layer gives TCP.
type TcpCommand<'a> = fictionet_engine_sockets::TcpCommand<LayerMemory<'a>>;
/// What TCP gives the layer.
type TcpEvent<'a> = fictionet_engine_sockets::TcpEvent<LayerMemory<'a>>;
/// What the layer gives UDP.
type ToUdp = fictionet_engine_sockets::ToUdp<LayerMemory<'static>>;
/// What UDP gives the layer.
type FromUdp = fictionet_engine_sockets::FromUdp<LayerMemory<'static>>;

/// The transports under the demux.
type Routes<'a> = Demux<(On<6, TcpRoute<'a>>, On<17, UdpRoute>)>;

/// The most IPv4 addresses the views hold, as an interface does.
const ADDRESSES: usize = crate::iface::IFACE_MAX_ADDR_COUNT;

/// The interface's addresses and MTU, as the transports ask IP of them
/// (`GET_SRCADDR`, `GET_MAXSIZES`, RFC 1122 3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Addresses {
    /// The IPv4 addresses with their masks, first to last.
    pub v4: [(u32, u32); ADDRESSES],
    /// How many there are.
    pub len: usize,
    /// The IP MTU of the device.
    pub mtu: usize,
}

impl Addresses {
    /// No address.
    pub const NONE: Self = Self {
        v4: [(0, 0); ADDRESSES],
        len: 0,
        mtu: 1500,
    };

    fn is_local(&self, address: &Address) -> bool {
        match address {
            Address::V4(a) => self.v4[..self.len].iter().any(|(own, _)| own == a),
            Address::V6(_) => false,
        }
    }

    /// RFC 1122 3.3.4.3: an address on the remote's network, else the
    /// first.
    fn source(&self, remote: &Address) -> Option<Address> {
        let Address::V4(r) = remote else {
            return None;
        };
        let own = &self.v4[..self.len];
        let on_net = own.iter().find(|(a, mask)| a & mask == r & mask);
        on_net.or_else(|| own.first()).map(|(a, _)| Address::V4(*a))
    }

    fn directed_broadcast(&self, address: &Address) -> bool {
        match address {
            Address::V4(a) => self.v4[..self.len]
                .iter()
                .any(|(own, mask)| *mask != u32::MAX && (own | !mask) == *a),
            Address::V6(_) => false,
        }
    }
}

/// IP's view for TCP: a segment's largest size each way is the MTU less
/// the IPv4 header (RFC 1122 3.3.2, 3.3.3).
#[derive(Clone, Copy, Debug)]
pub struct TcpView(pub Addresses);

impl View for TcpView {
    fn is_local(&self, address: &Address) -> bool {
        self.0.is_local(address)
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        self.0.source(remote)
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        let size = self.0.mtu.saturating_sub(20);
        (size, size)
    }
    fn directed_broadcast(&self, address: &Address) -> bool {
        self.0.directed_broadcast(address)
    }
}

/// IP's view for UDP: a datagram is received up to IP's reassembly limit
/// (`EMTU_R` 65535 less the header) and sent whole up to the MTU less the
/// IPv4 header, as smoltcp sends it (Don't Fragment set).
#[derive(Clone, Copy, Debug)]
pub struct UdpView(pub Addresses);

impl View for UdpView {
    fn is_local(&self, address: &Address) -> bool {
        self.0.is_local(address)
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        self.0.source(remote)
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (65535 - 20, self.0.mtu.saturating_sub(20))
    }
    fn directed_broadcast(&self, address: &Address) -> bool {
        self.0.directed_broadcast(address)
    }
}

/// One item on its way between two machines, shown in place to the one it
/// goes to, so one that machine cannot take yet stays here.
pub struct Moving<T>(pub Option<T>);

impl<T> Source<T> for Moving<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }
    fn front(&self) -> Option<&T> {
        self.0.as_ref()
    }
    fn discard(&mut self) {
        self.0 = None;
    }
}

/// Whether a step's answer says it did something at `now`.
pub fn busy(answer: Option<Time>, now: Time) -> bool {
    answer.is_some_and(|at| at.0 == now.0)
}

// ---- The records' shapes between IP and a transport.

/// The ICMP error IP hands up, its parts cut from its packet.
fn error_of(
    errored: fictionet_engine_ip::Error<IpMemory>,
) -> datagrams::TransportError<Buf, IcmpMessage> {
    let packet = errored.packet;
    let e = errored.error;
    let cut = |span: fictionet_codec::parse::Span| packet.part(span.start, span.end);
    datagrams::TransportError {
        control: datagrams::Control {
            source: e.control.source,
            destination: e.control.destination,
            hop_limit: e.control.hop_limit,
            fragment_header: e.control.fragment_header,
            header: cut(e.control.header),
            spec_dest: e.control.spec_dest,
            bytes: cut(e.control.bytes),
        },
        protocol: e.protocol,
        original_header: cut(e.original_header),
        quoted: cut(e.quoted),
        message: e.message,
    }
}

/// What IP hands up besides a datagram or an error, in the transport's
/// record: the same items.
const fn other_up<D, E>(item: &IpUp) -> Option<datagrams::Up<D, E>> {
    match *item {
        datagrams::Up::Upward(_) => None,
        datagrams::Up::Done { protocol, result } => Some(datagrams::Up::Done { protocol, result }),
        datagrams::Up::Answer { protocol, reply } => {
            Some(datagrams::Up::Answer { protocol, reply })
        }
        datagrams::Up::PathMtu { protocol, notice } => {
            Some(datagrams::Up::PathMtu { protocol, notice })
        }
        datagrams::Up::ProbeDue { protocol, notice } => {
            Some(datagrams::Up::ProbeDue { protocol, notice })
        }
        datagrams::Up::RefusedSetting { protocol, value } => {
            Some(datagrams::Up::RefusedSetting { protocol, value })
        }
    }
}

/// A datagram IP hands TCP, as TCP takes it: its octets cut from
/// the packet, with IP's verdicts on its addresses (RFC 9293 3.9.2.3: a
/// broadcast or multicast destination, an invalid source) and the CE
/// codepoint of its header (RFC 3168 5).
fn tcp_arrival<'a>(d: Delivery) -> fictionet_engine_tcp::Incoming<TcpMemory<'a>> {
    let r = d.received;
    let datagram = r.datagram;
    let broadcast = !matches!(r.facts.link, LinkCast::Unicast)
        | datagram.directed_broadcast
        | datagram.destination.is_group();
    let source_valid = !r.facts.source_directed_broadcast & !datagram.source.is_group();
    // RFC 1122 3.4: the options IP received, passed to the transport.
    let options = match datagram.options {
        Passed::Ipv4(options) => options,
        Passed::Ipv6(_) => datagrams::Options4::NONE,
    };
    datagrams::Incoming {
        source: datagram.source,
        destination: datagram.destination,
        arrival: datagrams::Arrival {
            segment: fictionet_core::pool::Packet::part(
                d.packet,
                datagram.bytes.start,
                datagram.bytes.end,
            )
            .unwrap_or_else(Buf::empty),
            broadcast_destination: broadcast,
            source_valid,
            more: false,
            ce: datagram.tos & 3 == 3,
            return_route: None,
        },
        options,
    }
}

/// What IP hands up, as TCP takes it.
fn tcp_up<'a>(item: IpUp) -> Option<TcpUp<'a>> {
    match item {
        datagrams::Up::Upward(datagrams::Upward::Transport { protocol, d }) => {
            Some(datagrams::Up::Upward(datagrams::Upward::Transport {
                protocol,
                d: tcp_arrival(d),
            }))
        }
        datagrams::Up::Upward(datagrams::Upward::Error { protocol, e }) => {
            Some(datagrams::Up::Upward(datagrams::Upward::Error {
                protocol,
                e: error_of(e),
            }))
        }
        datagrams::Up::Upward(datagrams::Upward::None) => {
            Some(datagrams::Up::Upward(datagrams::Upward::None))
        }
        other => other_up(&other),
    }
}

/// A datagram IP hands UDP, as UDP takes it: its octets and options cut
/// from the packet (IPv4 options, which IP keeps inline, in a buffer of
/// their own), the rest of the record as IP made it.
fn udp_datagram(d: &Delivery) -> fictionet_engine_udp::Datagram<UdpMemory> {
    let r = &d.received;
    let datagram = &r.datagram;
    let options = match datagram.options {
        Passed::Ipv4(o) => {
            if o.len == 0 {
                Buf::empty()
            } else {
                Buf::copy_of(&o.octets[..usize::from(o.len)], 0)
            }
        }
        Passed::Ipv6(span) => d.packet.part(span.start, span.end),
    };
    datagrams::Received {
        datagram: datagrams::Datagram {
            source: datagram.source,
            destination: datagram.destination,
            specific_destination: datagram.specific_destination,
            bytes: d.packet.part(datagram.bytes.start, datagram.bytes.end),
            options,
            tos: datagram.tos,
            reply_allowed: datagram.reply_allowed,
            directed_broadcast: datagram.directed_broadcast,
        },
        facts: datagrams::AddressFacts {
            interface_addresses: (),
            link: r.facts.link,
            source_directed_broadcast: r.facts.source_directed_broadcast,
            from_outside: r.facts.from_outside,
            source_anycast: r.facts.source_anycast,
        },
    }
}

/// What a transport asks of IP, in IP's record. A datagram handed back
/// for a Port Unreachable goes as `back` gives IP's own delivery of it, or
/// not at all.
fn request_of<D>(
    item: datagrams::Request<D, Buf>,
    back: impl FnOnce(D) -> Option<Delivery>,
) -> Option<IpRequest> {
    Some(match item {
        datagrams::Request::Send(send) => datagrams::Request::Send(send),
        datagrams::Request::Probe { send, mtu } => datagrams::Request::Probe { send, mtu },
        datagrams::Request::ProbeSucceeded {
            source,
            destination,
            tos,
            mtu,
        } => datagrams::Request::ProbeSucceeded {
            source,
            destination,
            tos,
            mtu,
        },
        datagrams::Request::PortUnreachable(p) => {
            datagrams::Request::PortUnreachable(datagrams::PortUnreachable {
                datagram: back(p.datagram)?,
            })
        }
        datagrams::Request::Query(query) => datagrams::Request::Query(query),
        datagrams::Request::SetTtl(ttl) => datagrams::Request::SetTtl(ttl),
        datagrams::Request::SetHopLimit(limit) => datagrams::Request::SetHopLimit(limit),
        datagrams::Request::Redirect {
            sender,
            destination,
            tos,
            gateway,
        } => datagrams::Request::Redirect {
            sender,
            destination,
            tos,
            gateway,
        },
        datagrams::Request::Install {
            address,
            anycast,
            preferred_lifetime,
            valid_lifetime,
        } => datagrams::Request::Install {
            address,
            anycast,
            preferred_lifetime,
            valid_lifetime,
        },
        datagrams::Request::Withdraw(address) => datagrams::Request::Withdraw(address),
    })
}

/// A source of the items `inputs` gives, each in another record's shape;
/// an item with no counterpart is passed over.
struct Shaped<'s, S, F, T>(&'s mut S, F, core::marker::PhantomData<T>);

impl<T, U, S: Source<Up<T>>, F: FnMut(T) -> Option<U>> Source<Up<U>> for Shaped<'_, S, F, T> {
    fn next(&mut self) -> Option<Up<U>> {
        loop {
            let Up(item) = self.0.next()?;
            if let Some(shaped) = (self.1)(item) {
                return Some(Up(shaped));
            }
        }
    }
}

// ---- The routes.

/// TCP's route: TCP's host, taking IP's records in TCP's shape (the
/// segment's octets cut from the packet).
pub struct TcpRoute<'a>(TcpHost<'a>);

impl<'a> TcpRoute<'a> {
    /// TCP's host.
    pub const fn host(&self) -> &TcpHost<'a> {
        &self.0
    }

    /// TCP's host, to change.
    pub const fn host_mut(&mut self) -> &mut TcpHost<'a> {
        &mut self.0
    }
}

/// A SEND of TCP's, as IP takes it: the segment's octets, after its IP
/// options (`Leading`). RCV.BUFF and RCV.USER stay with TCP.
fn tcp_send(
    send: fictionet_engine_tcp::IpSend<TcpMemory<'_>>,
) -> datagrams::IpSend<Buf, datagrams::Leading> {
    datagrams::IpSend {
        source: send.source,
        destination: send.destination,
        protocol: send.protocol,
        tos: send.tos,
        hop_limit: send.hop_limit,
        dont_fragment: send.dont_fragment,
        options: send.options,
        payload: send.payload.segment,
        receiver_limit: send.receiver_limit,
        initializing: send.initializing,
    }
}

/// What TCP asks of IP, as IP takes it; TCP hands back no datagram for a
/// Port Unreachable.
fn tcp_request(item: TcpRequest<'_>) -> Option<IpRequest> {
    match item {
        datagrams::Request::Send(send) => Some(datagrams::Request::Send(tcp_send(send))),
        datagrams::Request::Probe { send, mtu } => Some(datagrams::Request::Probe {
            send: tcp_send(send),
            mtu,
        }),
        datagrams::Request::PortUnreachable(_) => None,
        datagrams::Request::ProbeSucceeded {
            source,
            destination,
            tos,
            mtu,
        } => Some(datagrams::Request::ProbeSucceeded {
            source,
            destination,
            tos,
            mtu,
        }),
        datagrams::Request::Query(query) => Some(datagrams::Request::Query(query)),
        datagrams::Request::SetTtl(ttl) => Some(datagrams::Request::SetTtl(ttl)),
        datagrams::Request::SetHopLimit(limit) => Some(datagrams::Request::SetHopLimit(limit)),
        datagrams::Request::Redirect {
            sender,
            destination,
            tos,
            gateway,
        } => Some(datagrams::Request::Redirect {
            sender,
            destination,
            tos,
            gateway,
        }),
        datagrams::Request::Install {
            address,
            anycast,
            preferred_lifetime,
            valid_lifetime,
        } => Some(datagrams::Request::Install {
            address,
            anycast,
            preferred_lifetime,
            valid_lifetime,
        }),
        datagrams::Request::Withdraw(address) => Some(datagrams::Request::Withdraw(address)),
    }
}

impl SM<Up<IpUp>> for TcpRoute<'_> {
    fn step<S: Source<Up<IpUp>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        SM::<Up<TcpUp<'_>>>::step(
            &mut self.0,
            now,
            &mut Shaped(inputs, tcp_up, core::marker::PhantomData),
        )
    }
}

impl Room<Up<IpUp>> for TcpRoute<'_> {
    fn room(&self) -> bool {
        Room::<Up<TcpUp<'_>>>::room(&self.0)
    }
}

impl Source<Down<IpRequest>> for TcpRoute<'_> {
    fn next(&mut self) -> Option<Down<IpRequest>> {
        loop {
            let Down(item) = Source::<Down<TcpRequest<'_>>>::next(&mut self.0)?;
            if let Some(request) = tcp_request(item) {
                return Some(Down(request));
            }
        }
    }
}

impl Holds<Down<IpRequest>> for TcpRoute<'_> {
    fn holds(&self) -> bool {
        Holds::<Down<TcpRequest<'_>>>::holds(&self.0)
    }
}

impl Wake for TcpRoute<'_> {
    fn wake(&self) -> Option<Time> {
        self.0.wake()
    }
}

/// How many of IP's deliveries UDP's route keeps, the latest, to hand one
/// back to IP for a Port Unreachable: one for each row of IP's queue up.
const KEPT: usize = 64;

/// UDP's route: UDP, taking IP's records in its own shape, and IP's latest
/// deliveries, so that a datagram UDP hands back for a Port Unreachable
/// goes back to IP as IP delivered it (`PortUnreachable`).
pub struct UdpRoute {
    udp: UdpEngine,
    kept: Box<[Option<Delivery>]>,
    next: usize,
}

impl UdpRoute {
    /// UDP.
    pub const fn udp_mut(&mut self) -> &mut UdpEngine {
        &mut self.udp
    }

    /// UDP's record of `item`, the delivery kept.
    fn shape(&mut self, item: IpUp) -> Option<UdpUp> {
        match item {
            datagrams::Up::Upward(datagrams::Upward::Transport { protocol, d }) => {
                let datagram = udp_datagram(&d);
                self.kept[self.next] = Some(d);
                self.next = (self.next + 1) % KEPT;
                Some(datagrams::Up::Upward(datagrams::Upward::Transport {
                    protocol,
                    d: datagram,
                }))
            }
            datagrams::Up::Upward(datagrams::Upward::Error { protocol, e }) => {
                Some(datagrams::Up::Upward(datagrams::Upward::Error {
                    protocol,
                    e: error_of(e),
                }))
            }
            datagrams::Up::Upward(datagrams::Upward::None) => {
                Some(datagrams::Up::Upward(datagrams::Upward::None))
            }
            other => other_up(&other),
        }
    }

    /// IP's delivery of the datagram UDP handed back: the kept one whose
    /// packet its octets lie in.
    fn delivery_of(
        kept: &mut [Option<Delivery>],
        datagram: &fictionet_engine_udp::Datagram<UdpMemory>,
    ) -> Option<Delivery> {
        let bytes = &datagram.datagram.bytes;
        let at = kept
            .iter()
            .position(|d| d.as_ref().is_some_and(|d| d.packet.shares(bytes)))?;
        kept[at].take()
    }
}

impl SM<Up<IpUp>> for UdpRoute {
    fn step<S: Source<Up<IpUp>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let mut did = false;
        while let Some(Up(item)) = inputs.next() {
            did = true;
            if let Some(shaped) = self.shape(item) {
                let mut one = Moving(Some(Up(shaped)));
                let _ = SM::<Up<UdpUp>>::step(&mut self.udp, now, &mut one);
            }
        }
        if !Holds::<Down<UdpRequest>>::holds(&self.udp) {
            // Nothing can be handed back now: what was kept is not needed.
            self.kept.iter_mut().for_each(|d| *d = None);
        }
        if did { Some(now) } else { None }
    }
}

impl Room<Up<IpUp>> for UdpRoute {
    fn room(&self) -> bool {
        Room::<Up<UdpUp>>::room(&self.udp)
    }
}

impl Source<Down<IpRequest>> for UdpRoute {
    fn next(&mut self) -> Option<Down<IpRequest>> {
        loop {
            let Down(item) = Source::<Down<UdpRequest>>::next(&mut self.udp)?;
            let kept = &mut self.kept;
            if let Some(request) = request_of(item, |d| Self::delivery_of(kept, &d)) {
                return Some(Down(request));
            }
        }
    }
}

impl Holds<Down<IpRequest>> for UdpRoute {
    fn holds(&self) -> bool {
        Holds::<Down<UdpRequest>>::holds(&self.udp)
    }
}

impl Wake for UdpRoute {
    fn wake(&self) -> Option<Time> {
        self.udp.wake()
    }
}

// ---- The socket layer's answers and what it tells, kept for the sockets.

/// The answer to the user's last call that has one.
pub enum Answer<'a> {
    /// A binding was made (`Bound`).
    Bound(Id),
    /// An active OPEN is named (`Opening`).
    Opening(Id),
    /// A bind, listen or open was refused, its buffers back.
    Refused(SocketBuffer<'a>, SocketBuffer<'a>),
    /// UDP's answer to a bind: the port's handle, or none when refused.
    UdpBound(Option<Id>),
    /// UDP's answer to a receive: the port's oldest datagram, in the packet
    /// it came in, and where it came from; none when it holds none.
    UdpReceived(Option<(Buf, UdpMetadata)>),
}

/// The sizes of a stack.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    /// TCP's records: connections and records in LISTEN.
    pub records: usize,
}

/// The stack of one socket set.
pub struct Net<'a> {
    routes: Routes<'a>,
    layer: Layer<'a>,
    /// The time of the last poll.
    pub now: Time,
    addresses: Addresses,
    to_tcp: Moving<Down<TcpCommand<'a>>>,
    from_tcp: Moving<Up<TcpEvent<'a>>>,
    to_udp: Moving<Down<ToUdp>>,
    from_udp: Moving<Up<FromUdp>>,
    from_ip: Moving<Up<IpUp>>,
    /// The answer to the last call that has one.
    answer: Option<Answer<'a>>,
    /// The connection each binding's accept took, oldest first.
    accepted: Vec<(Id, Id)>,
    /// The buffers of each connection or binding record TCP closed.
    returned: Vec<(Id, SocketBuffer<'a>, SocketBuffer<'a>)>,
}

/// The octets of each TCP connection's queues: retransmission entries,
/// requests for IP, notices and deferred segments.
const QUEUE: usize = 64;

/// The bitmaps' words: a receive or send buffer of up to 65536 octets is
/// used whole.
const WORDS: usize = 1024;

impl<'a> Net<'a> {
    /// A stack for `sizes`, its secrets drawn from `seed`.
    ///
    /// # Panics
    ///
    /// Never: the settings are ones the engines take.
    // Made once; inlined, its frame would be on every caller's stack.
    #[cold]
    #[inline(never)]
    pub fn new(sizes: Sizes, seed: u64) -> Self {
        let records = sizes.records;
        let mut entropy = Stream::new(seed_of(seed));
        let tcp = tcp_route(records, &mut entropy);
        let udp = udp_route(records, &mut entropy);
        let layer = fictionet_heap::sockets::sockets(2 * records, 2 * records, 2 * records);
        Self {
            routes: Demux::new((On(tcp), On(udp))),
            layer,
            now: Time(0),
            addresses: Addresses::NONE,
            to_tcp: Moving(None),
            from_tcp: Moving(None),
            to_udp: Moving(None),
            from_udp: Moving(None),
            from_ip: Moving(None),
            answer: None,
            accepted: Vec::with_capacity(2 * records),
            returned: Vec::with_capacity(2 * records),
        }
    }

    /// Tells the transports the interface's addresses and MTU, when they
    /// changed (RFC 1122 3.4: each transport asks IP).
    pub fn set_addresses(&mut self, addresses: Addresses) {
        if addresses == self.addresses {
            return;
        }
        self.addresses = addresses;
        let routes = self.routes.routes_mut();
        routes.0.0.host_mut().set_ip(TcpView(addresses));
        routes.1.0.udp_mut().set_ip(UdpView(addresses));
    }

    /// IP's verdict that `address` is a directed broadcast of one of the
    /// interface's networks (RFC 1122 3.2.1.3).
    pub fn directed_broadcast(&self, address: &Address) -> bool {
        self.addresses.directed_broadcast(address)
    }

    /// The settings `changes` for the layer's connection `connection`,
    /// given to TCP as its settings call on the connection's slot
    /// (`Command::Set`): the socket layer has no call of its own for them.
    pub fn set(&mut self, connection: Id, changes: Changes) {
        let Some(slot) = self.slot_of(connection) else {
            return;
        };
        let now = self.now;
        let part = &mut self.routes.routes_mut().0.0.0;
        let mut set = Moving(Some(Down(streams::Command::Set {
            slot,
            settings: changes,
        })));
        let _ = SM::<Down<TcpCommand<'a>>>::step(part, now, &mut set);
        self.settle();
    }

    /// TCP's host.
    pub const fn tcp(&self) -> &TcpHost<'a> {
        self.routes.routes().0.0.host()
    }

    /// TCP's host, to change.
    pub const fn tcp_mut(&mut self) -> &mut TcpHost<'a> {
        self.routes.routes_mut().0.0.host_mut()
    }

    /// The TCP slot of the layer's connection `connection`.
    pub fn slot_of(&self, connection: Id) -> Option<Id> {
        self.layer.slot_of(connection)
    }

    /// Whether the layer takes a call of the user now.
    fn call_room(&self) -> bool {
        Room::<Down<Command<'a>>>::room(&self.layer)
    }

    /// Gives the layer the user's call and carries it out, with what it
    /// leads to above IP; the call back if the layer has no room for it
    /// even then.
    #[allow(
        clippy::result_large_err,
        reason = "A call the layer does not take comes back whole: it holds the socket's buffers."
    )]
    pub fn call(&mut self, command: Command<'a>) -> Result<(), Command<'a>> {
        if !self.call_room() {
            self.settle();
        }
        if !self.call_room() {
            return Err(command);
        }
        let mut one = Moving(Some(Down(command)));
        let _ = SM::<Down<Command<'a>>>::step(&mut self.layer, self.now, &mut one);
        self.settle();
        match one.0 {
            Some(Down(command)) => Err(command),
            None => Ok(()),
        }
    }

    /// The answer to the last call that has one.
    pub const fn answer(&mut self) -> Option<Answer<'a>> {
        self.answer.take()
    }

    /// The connection a binding's accept took.
    pub fn accepted(&mut self, binding: Id) -> Option<Id> {
        let at = self.accepted.iter().position(|(b, _)| *b == binding)?;
        Some(self.accepted.swap_remove(at).1)
    }

    /// The connection a binding's accept took, left where it is kept.
    pub fn peek_accepted(&self, binding: Id) -> Option<Id> {
        self.accepted
            .iter()
            .find(|(b, _)| *b == binding)
            .map(|(_, connection)| *connection)
    }

    /// The buffers TCP gave back for the layer's record `record`.
    pub fn returned(&mut self, record: Id) -> Option<(SocketBuffer<'a>, SocketBuffer<'a>)> {
        let at = self.returned.iter().position(|(r, _, _)| *r == record)?;
        let (_, receive, send) = self.returned.swap_remove(at);
        Some((receive, send))
    }

    /// Moves items between the layer and the transports until neither has
    /// one the other takes, and keeps what the layer tells. Whether any
    /// item moved.
    pub fn settle(&mut self) -> bool {
        let now = self.now;
        let mut any = false;
        loop {
            let mut moved = false;
            if Time::due(Wake::wake(&self.layer), now) {
                let mut none = Moving::<Down<Command<'a>>>(None);
                moved |= busy(
                    SM::<Down<Command<'a>>>::step(&mut self.layer, now, &mut none),
                    now,
                );
            }
            moved |= self.down_to_tcp(now);
            moved |= self.up_from_tcp(now);
            moved |= self.down_to_udp(now);
            moved |= self.up_from_udp(now);
            while Holds::<Up<Event<'a>>>::holds(&self.layer)
                && let Some(Up(event)) = Source::<Up<Event<'a>>>::next(&mut self.layer)
            {
                self.told(event);
                moved = true;
            }
            if !moved {
                return any;
            }
            any = true;
        }
    }

    fn down_to_tcp(&mut self, now: Time) -> bool {
        if self.to_tcp.0.is_none() && Holds::<Down<TcpCommand<'a>>>::holds(&self.layer) {
            self.to_tcp.0 = Source::<Down<TcpCommand<'a>>>::next(&mut self.layer);
        }
        if self.to_tcp.0.is_none() {
            return false;
        }
        let part = &mut self.routes.routes_mut().0.0.0;
        let _ = SM::<Down<TcpCommand<'a>>>::step(part, now, &mut self.to_tcp);
        self.to_tcp.0.is_none()
    }

    fn up_from_tcp(&mut self, now: Time) -> bool {
        if self.from_tcp.0.is_none() {
            let part = &mut self.routes.routes_mut().0.0.0;
            if !Holds::<Up<TcpEvent<'a>>>::holds(part) {
                return false;
            }
            self.from_tcp.0 = Source::<Up<TcpEvent<'a>>>::next(part);
        }
        if self.from_tcp.0.is_none() {
            return false;
        }
        let _ = SM::<Up<TcpEvent<'a>>>::step(&mut self.layer, now, &mut self.from_tcp);
        self.from_tcp.0.is_none()
    }

    fn down_to_udp(&mut self, now: Time) -> bool {
        if self.to_udp.0.is_none() && Holds::<Down<ToUdp>>::holds(&self.layer) {
            self.to_udp.0 = Source::<Down<ToUdp>>::next(&mut self.layer);
        }
        if self.to_udp.0.is_none() {
            return false;
        }
        let udp = self.routes.routes_mut().1.0.udp_mut();
        let _ = SM::<Down<ToUdp>>::step(udp, now, &mut self.to_udp);
        self.to_udp.0.is_none()
    }

    fn up_from_udp(&mut self, now: Time) -> bool {
        if self.from_udp.0.is_none() {
            let udp = self.routes.routes_mut().1.0.udp_mut();
            if !Holds::<Up<FromUdp>>::holds(udp) {
                return false;
            }
            self.from_udp.0 = Source::<Up<FromUdp>>::next(udp);
        }
        if self.from_udp.0.is_none() {
            return false;
        }
        let _ = SM::<Up<FromUdp>>::step(&mut self.layer, now, &mut self.from_udp);
        self.from_udp.0.is_none()
    }

    /// Keeps what the layer tells that a socket reads later: the answers
    /// to its calls, the connection an accept took, and the buffers TCP gave
    /// back. The rest a socket reads from the engines when it is asked.
    fn told(&mut self, event: Event<'a>) {
        match event {
            sockets::Event::Bound { binding } => self.answer = Some(Answer::Bound(binding)),
            sockets::Event::Opening { connection } => {
                self.answer = Some(Answer::Opening(connection));
            }
            sockets::Event::Refused { command, .. } => match command {
                sockets::Command::Bind { receive, send, .. }
                | sockets::Command::Listen { receive, send, .. }
                | sockets::Command::Open { receive, send, .. } => {
                    self.answer = Some(Answer::Refused(receive, send));
                }
                _ => {}
            },
            sockets::Event::Accepted {
                binding,
                connection,
                ..
            } => self.accepted.push((binding, connection)),
            sockets::Event::Closed {
                connection,
                receive,
                send,
            } => self.returned.push((connection, receive, send)),
            sockets::Event::Released {
                binding,
                receive,
                send,
            } => self.returned.push((binding, receive, send)),
            sockets::Event::Udp(item) => self.told_udp(item),
            sockets::Event::NewConnection { .. }
            | sockets::Event::Opened { .. }
            | sockets::Event::Stream { .. }
            | sockets::Event::Status { .. }
            | sockets::Event::Writable { .. } => {}
        }
    }

    /// What UDP gives: the answers to a bind and to a receive.
    fn told_udp(&mut self, item: FromUdp) {
        match item {
            sockets::udp::FromUdp::Bound { outcome, handle } => {
                let bound = match outcome {
                    sockets::udp::BindOutcome::Bound(_) => handle,
                    sockets::udp::BindOutcome::Refused(_) => None,
                };
                self.answer = Some(Answer::UdpBound(bound));
            }
            sockets::udp::FromUdp::Received { held, .. } => {
                let datagram = held.map(|held| {
                    let meta = UdpMetadata {
                        endpoint: crate::wire::IpEndpoint::new(
                            crate::wire::IpAddress::from_engine(held.datagram.addrs.src),
                            held.datagram.src_port.unwrap_or(0),
                        ),
                        local_address: held
                            .datagram
                            .specific_destination
                            .map(crate::wire::IpAddress::from_engine),
                        meta: crate::phy::PacketMeta::default(),
                    };
                    (held.datagram.data, meta)
                });
                self.answer = Some(Answer::UdpReceived(datagram));
            }
            sockets::udp::FromUdp::Closed(_)
            | sockets::udp::FromUdp::Sent(_)
            | sockets::udp::FromUdp::Reply(_)
            | sockets::udp::FromUdp::Icmp { .. }
            | sockets::udp::FromUdp::IpResult { .. } => {}
        }
    }

    // ---- With IP below.

    /// Moves items between IP and the transports, and above them, until
    /// none moves. Whether any did.
    pub fn exchange(&mut self, ip: &mut Ip) -> bool {
        let now = self.now;
        let mut any = false;
        loop {
            let mut moved = self.down_to_ip(ip, now);
            moved |= self.up_from_ip(ip, now);
            if Time::due(Wake::wake(&self.routes), now) {
                let mut none = Moving::<Up<IpUp>>(None);
                moved |= busy(SM::<Up<IpUp>>::step(&mut self.routes, now, &mut none), now);
            }
            moved |= self.settle();
            if !moved {
                return any;
            }
            any = true;
        }
    }

    /// IP takes what the transports hold for it, while it has room.
    fn down_to_ip(&mut self, ip: &mut Ip, now: Time) -> bool {
        if !Holds::<Down<fictionet_core::Outgoing<IpRequest>>>::holds(&self.routes) {
            return false;
        }
        let taken =
            SM::<Down<fictionet_core::Outgoing<IpRequest>>>::step(ip, now, &mut self.routes);
        busy(taken, now)
    }

    /// The demux takes what IP hands up, while its routes have room.
    fn up_from_ip(&mut self, ip: &mut Ip, now: Time) -> bool {
        let mut moved = false;
        loop {
            if self.from_ip.0.is_none() {
                if !Holds::<Up<IpUp>>::holds(ip) {
                    return moved;
                }
                self.from_ip.0 = Source::<Up<IpUp>>::next(ip);
            }
            if self.from_ip.0.is_none() {
                return moved;
            }
            let _ = SM::<Up<IpUp>>::step(&mut self.routes, now, &mut self.from_ip);
            if self.from_ip.0.is_some() {
                return moved;
            }
            moved = true;
        }
    }

    /// The earliest moment the transports or the layer have work with no
    /// input.
    pub fn wake(&self) -> Option<Time> {
        Time::earliest(Wake::wake(&self.routes), Wake::wake(&self.layer))
    }

    /// Whether the transports hold something for IP.
    pub fn holds_for_ip(&self) -> bool {
        Holds::<Down<fictionet_core::Outgoing<IpRequest>>>::holds(&self.routes)
    }
}

/// TCP's route: its host on the heap, `records` records.
fn tcp_route<'a>(records: usize, entropy: &mut Stream) -> TcpRoute<'a> {
    let config = HostConfig {
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        reset_closed: true,
        recovery: false,
        ttl: 64,
    };
    let settings = TcpConfig {
        local_mss: 1460,
        mms_r: 1480,
        path_mtu: 1500,
        ..TcpConfig::default()
    };
    let connection = fictionet_heap::tcp::Sizes {
        sent: QUEUE,
        ip: QUEUE,
        user: QUEUE,
        deferred: QUEUE,
        words: WORDS,
    };
    let memory = TcpMemory::host(
        fictionet_heap::tcp::HostSizes {
            records,
            connection,
        },
        &Packets,
    );
    let tcp = Tcp::new(config, TcpView(Addresses::NONE), settings, memory, entropy)
        .expect("the TCP settings are valid");
    TcpRoute(tcp)
}

/// UDP's route: UDP on the heap, a row for each of `records` ports.
fn udp_route(records: usize, entropy: &mut Stream) -> UdpRoute {
    let udp_config = UdpConfig {
        receive_buffer: 65536,
        report_capacity: 1,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: true,
        require_checksum: false,
    };
    let pools = UdpMemory::pools(
        fictionet_heap::udp::Sizes {
            rows: records,
            entries: 8 * records,
            reports: records,
            sends: 64,
            buckets: records.next_power_of_two(),
        },
        Packets,
    );
    let udp = Udp::new(udp_config, UdpView(Addresses::NONE), pools, entropy)
        .expect("the UDP settings are valid");
    UdpRoute {
        udp,
        kept: (0..KEPT).map(|_| None).collect(),
        next: 0,
    }
}

/// The 32 octets an engine's secrets are drawn from, from a seed.
fn seed_of(seed: u64) -> [u8; 32] {
    let mut octets = [0u8; 32];
    Stream::new([seed.to_le_bytes()[0] ^ 0xa5; 32]).fill(&mut octets);
    octets[..8].copy_from_slice(&seed.to_le_bytes());
    octets
}

/// A SEND of `data`, pushed (RFC 9293 3.9.1.2).
pub fn send_of<'a>(connection: Id, data: Buf) -> Command<'a> {
    sockets::Command::Stream {
        connection,
        call: streams::Call::Send {
            data: Octets::new(data),
            params: SendParams::flags(false, true),
        },
    }
}
