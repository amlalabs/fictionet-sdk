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
//! layer's own tests join it over TCP. IP and the transports join with no
//! code between: IP hands up the datagram it holds, in the packet it came
//! in (`fictionet_interface_datagrams::Datagram`), and TCP and UDP take that
//! item; they hand down IP's own requests.

use fictionet_core::endpoints::Ip as View;
use fictionet_core::pool::Id;
use fictionet_core::{Address, Demux, Down, Holds, On, Room, SM, Source, Stream, Time, Up, Wake};
use fictionet_engine_sockets::{Sockets, sockets, streams};
use fictionet_engine_tcp::host::{Fact, HostConfig, Readiness, Tcp};
use fictionet_engine_tcp::{
    CallError, Changes, Config as TcpConfig, Endpoint, SendParams, SocketPair, Status,
};
use fictionet_engine_udp::{Config as UdpConfig, IcmpMessage, Udp};

use crate::pool::{Packet, Packets};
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
/// What the transports give IP: their requests, each with its protocol.
pub type Requests = fictionet_core::Outgoing<IpRequest>;
/// What IP gives below: the datagrams it sends and its requests of a link.
pub type IpOutput = fictionet_engine_ip::FromIp<IpMemory>;

/// IP as the transports meet it, alone or over a link: it takes their
/// requests from above and hands up what it holds for them.
pub trait Below: SM<Down<Requests>> + Source<Up<IpUp>> + Holds<Up<IpUp>> {}

impl<T: SM<Down<Requests>> + Source<Up<IpUp>> + Holds<Up<IpUp>>> Below for T {}

/// TCP's memory: on the heap, the sockets' buffers its connections'.
pub type TcpMemory<'a> = fictionet_heap::tcp::Heap<Packets, SocketBuffer<'a>>;
/// TCP's host.
pub type TcpHost<'a> = Tcp<TcpMemory<'a>>;

/// UDP's memory: on the heap, over the thread's buffers.
pub type UdpMemory = fictionet_heap::udp::Heap<UdpView, Packet, Packets>;
/// UDP.
type UdpEngine = Udp<UdpMemory>;

/// The socket layer's memory: TCP's types and UDP's.
pub type LayerMemory<'a> = fictionet_heap::sockets::Heap<
    Endpoint,
    SocketPair,
    SocketBuffer<'a>,
    SendParams,
    Changes,
    Status,
    Fact,
    CallError,
    Packet,
    IcmpMessage,
>;
/// The socket layer.
type Layer<'a> = Sockets<LayerMemory<'a>>;
/// The user's bind, listen or open.
pub type Opening<'a> = fictionet_engine_sockets::Opening<LayerMemory<'a>>;
/// The user's call.
pub type Command<'a> = fictionet_engine_sockets::Command<LayerMemory<'a>>;
/// What the user is told.
type Event<'a> = fictionet_engine_sockets::Event<LayerMemory<'a>>;
/// The OPENs the layer gives TCP.
type TcpOpening<'a> = fictionet_engine_sockets::TcpOpening<LayerMemory<'a>>;
/// What the layer gives TCP.
type TcpCommand<'a> = fictionet_engine_sockets::TcpCommand<LayerMemory<'a>>;
/// What TCP gives the layer.
type TcpEvent<'a> = fictionet_engine_sockets::TcpEvent<LayerMemory<'a>>;
/// What the layer gives UDP.
type ToUdp = fictionet_engine_sockets::ToUdp<LayerMemory<'static>>;
/// What UDP gives the layer.
type FromUdp = fictionet_engine_sockets::FromUdp<LayerMemory<'static>>;

/// The transports under the demux.
type Routes<'a> = Demux<(On<6, TcpHost<'a>>, On<17, UdpEngine>)>;

/// The most IPv4 addresses the views hold, as an interface does.
const ADDRESSES: usize = crate::iface::IFACE_MAX_ADDR_COUNT;

/// The interface's addresses and MTU, as UDP asks IP of them
/// (`GET_SRCADDR`, `GET_MAXSIZES`, RFC 1122 3.4), and as an OPEN brings
/// IP's verdicts on its addresses.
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
            Address::V4(a) => {
                let a = u32::from_be_bytes(*a);
                self.v4[..self.len].iter().any(|(own, _)| *own == a)
            }
            Address::V6(_) => false,
        }
    }

    /// RFC 1122 3.3.4.3: an address on the remote's network, else the
    /// first.
    fn source(&self, remote: &Address) -> Option<Address> {
        let Address::V4(r) = remote else {
            return None;
        };
        let r = u32::from_be_bytes(*r);
        let own = &self.v4[..self.len];
        let on_net = own.iter().find(|(a, mask)| a & mask == r & mask);
        on_net.or_else(|| own.first()).map(|(a, _)| Address::v4(*a))
    }

    fn directed_broadcast(&self, address: &Address) -> bool {
        match address {
            Address::V4(a) => {
                let a = u32::from_be_bytes(*a);
                self.v4[..self.len]
                    .iter()
                    .any(|(own, mask)| *mask != u32::MAX && (own | !mask) == a)
            }
            Address::V6(_) => false,
        }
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
    UdpReceived(Option<(Packet, UdpMetadata)>),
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
    open_tcp: Moving<Down<TcpOpening<'a>>>,
    to_tcp: Moving<Down<TcpCommand<'a>>>,
    from_tcp: Moving<Up<TcpEvent<'a>>>,
    to_udp: Moving<Down<ToUdp>>,
    from_udp: Moving<Up<FromUdp>>,
    from_ip: Moving<Up<IpUp>>,
    /// The answer to the last call that has one.
    answer: Option<Answer<'a>>,
    /// The connection each binding's accept took, with its socket pair,
    /// oldest first.
    accepted: Vec<(Id, Id, SocketPair)>,
    /// The buffers of each connection or binding record TCP closed.
    returned: Vec<(Id, SocketBuffer<'a>, SocketBuffer<'a>)>,
    /// The thread's packet pools, for the datagrams the sockets send.
    pub packets: Packets,
    /// The interface and the version of its addresses the transports were
    /// last told.
    pub addressed: Option<(u64, u64)>,
}

/// The places of each TCP connection's retransmission queue.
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
        let packets = Packets::thread();
        let mut entropy = Stream::new(seed_of(seed));
        let tcp = tcp_route(records, packets, &mut entropy);
        let udp = udp_route(records, packets, &mut entropy);
        let layer = fictionet_heap::sockets::sockets(2 * records, 2 * records, 2 * records);
        Self {
            routes: Demux::new((On(tcp), On(udp))),
            layer,
            now: Time(0),
            addresses: Addresses::NONE,
            open_tcp: Moving(None),
            to_tcp: Moving(None),
            from_tcp: Moving(None),
            to_udp: Moving(None),
            from_udp: Moving(None),
            from_ip: Moving(None),
            answer: None,
            accepted: Vec::with_capacity(2 * records),
            returned: Vec::with_capacity(2 * records),
            packets,
            addressed: None,
        }
    }

    /// Tells the transports the interface's addresses and MTU, when they
    /// changed (RFC 1122 3.4: each transport asks IP).
    pub fn set_addresses(&mut self, addresses: Addresses) {
        if addresses == self.addresses {
            return;
        }
        self.addresses = addresses;
        self.routes.routes_mut().1.0.set_ip(UdpView(addresses));
    }

    /// IP's verdict that `address` is a directed broadcast of one of the
    /// interface's networks (RFC 1122 3.2.1.3).
    pub fn directed_broadcast(&self, address: &Address) -> bool {
        self.addresses.directed_broadcast(address)
    }

    /// IP's verdict that `address` is not one of the interface's addresses.
    pub fn foreign(&self, address: &Address) -> bool {
        !self.addresses.is_local(address)
    }

    /// The settings `changes` for the layer's connection `connection`: the
    /// layer's settings call.
    pub fn set(&mut self, connection: Id, changes: Changes) {
        let _ = self.call(sockets::Command::Set {
            connection,
            settings: changes,
        });
    }

    // ---- What a socket reads and writes of its connection in place,
    // through the layer.

    /// STATUS's answer for `connection`, as it stands (RFC 9293 3.9.1.5).
    pub fn status(&self, connection: Id) -> Option<Status> {
        self.layer.status_now(&self.routes.routes().0.0, connection)
    }

    /// How many octets are ready to read on `connection`.
    pub fn ready(&self, connection: Id) -> u64 {
        self.layer.ready(&self.routes.routes().0.0, connection)
    }

    /// How many more octets a SEND on `connection` can give now.
    pub fn room(&self, connection: Id) -> usize {
        self.layer.room(&self.routes.routes().0.0, connection)
    }

    /// The octets ready to read on `connection`, where they sit.
    pub fn readable(&self, connection: Id) -> (&[u8], &[u8]) {
        self.layer.readable(&self.routes.routes().0.0, connection)
    }

    /// The first part of the octets ready to read on `connection`, in
    /// place.
    pub fn readable_front_mut(&mut self, connection: Id) -> Option<&mut [u8]> {
        self.layer
            .readable_front_mut(&mut self.routes.routes_mut().0.0, connection)
    }

    /// Where the octets of the next SEND on `connection` go.
    pub fn writable_front_mut(&mut self, connection: Id) -> Option<&mut [u8]> {
        self.layer
            .writable_front_mut(&mut self.routes.routes_mut().0.0, connection)
    }

    /// Whether a SEND on `connection` written in place now is taken at
    /// once: the layer takes a call and TCP's connection takes a SEND
    /// (`fictionet_engine_sockets::Sockets::takes_call`). What holds either up
    /// (an unbind or held items going up, an answer the user has not been
    /// told) is moved first. Until TCP takes a SEND, its octets are in the
    /// send buffer's free room still, where a second write would land too.
    pub fn takes_send(&mut self, connection: Id) -> bool {
        let probe = streams::Call::Send {
            count: 0,
            params: SendParams::flags(false, true),
        };
        if self
            .layer
            .takes_call(&self.routes.routes().0.0, connection, &probe)
        {
            return true;
        }
        self.settle();
        self.layer
            .takes_call(&self.routes.routes().0.0, connection, &probe)
    }

    /// Whether the layer takes a bind, listen or open of the user now.
    fn opening_room(&self) -> bool {
        Room::<Down<Opening<'a>>>::room(&self.layer)
    }

    /// Gives the layer the user's bind, listen or open and carries it out,
    /// with what it leads to above IP; the opening back if the layer has
    /// no room for it even then.
    #[allow(
        clippy::result_large_err,
        reason = "An opening the layer does not take comes back whole: it holds the socket's buffers."
    )]
    pub fn open(&mut self, opening: Opening<'a>) -> Result<(), Opening<'a>> {
        if !self.opening_room() {
            self.settle();
        }
        if !self.opening_room() {
            return Err(opening);
        }
        let mut one = Moving(Some(Down(opening)));
        let _ = SM::<Down<Opening<'a>>>::step(&mut self.layer, self.now, &mut one);
        self.settle();
        match one.0 {
            Some(Down(opening)) => Err(opening),
            None => Ok(()),
        }
    }

    /// Carries out the user's call through the layer at once: a call on a
    /// connection goes straight to TCP's slot for it. What the call leaves
    /// the layer or the transports holding is moved only when they hold
    /// something (`owes`); a SEND or a RECEIVE usually leaves nothing.
    /// Whether the call was taken: one the layer or TCP cannot take even
    /// once what holds it up is moved is dropped, and the caller makes it
    /// again.
    pub fn call(&mut self, command: Command<'a>) -> bool {
        let now = self.now;
        let back = self
            .layer
            .call(&mut self.routes.routes_mut().0.0, now, command);
        let taken = match back {
            None => true,
            Some(command) => {
                self.settle();
                self.layer
                    .call(&mut self.routes.routes_mut().0.0, now, command)
                    .is_none()
            }
        };
        if self.owes() {
            self.settle();
        }
        taken
    }

    /// Whether the layer or the transports hold something for each other
    /// or for the user, or the layer has work of its own: what a settle
    /// moves.
    fn owes(&self) -> bool {
        let (tcp, udp) = self.routes.routes();
        Holds::<Up<Event<'a>>>::holds(&self.layer)
            || Holds::<Down<TcpCommand<'a>>>::holds(&self.layer)
            || Holds::<Down<TcpOpening<'a>>>::holds(&self.layer)
            || Holds::<Down<ToUdp>>::holds(&self.layer)
            || Holds::<Up<TcpEvent<'a>>>::holds(&tcp.0)
            || Holds::<Up<FromUdp>>::holds(&udp.0)
            || Time::due(Wake::wake(&self.layer), self.now)
    }

    /// The answer to the last call that has one.
    pub const fn answer(&mut self) -> Option<Answer<'a>> {
        self.answer.take()
    }

    /// The connection a binding's accept took.
    pub fn accepted(&mut self, binding: Id) -> Option<(Id, SocketPair)> {
        let at = self.accepted.iter().position(|(b, _, _)| *b == binding)?;
        let (_, connection, pair) = self.accepted.swap_remove(at);
        Some((connection, pair))
    }

    /// The connection a binding's accept took, left where it is kept.
    pub fn peek_accepted(&self, binding: Id) -> Option<(Id, SocketPair)> {
        self.accepted
            .iter()
            .find(|(b, _, _)| *b == binding)
            .map(|(_, connection, pair)| (*connection, *pair))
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
                let mut none = Moving::<Down<Opening<'a>>>(None);
                moved |= busy(
                    SM::<Down<Opening<'a>>>::step(&mut self.layer, now, &mut none),
                    now,
                );
            }
            if self.open_tcp.0.is_some() || Holds::<Down<TcpOpening<'a>>>::holds(&self.layer) {
                moved |= self.open_to_tcp(now);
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

    /// Gives TCP the layer's OPENs, which come only from the user's binds,
    /// listens and opens: rare beside the calls, so kept out of the loop
    /// that moves those.
    #[cold]
    #[inline(never)]
    fn open_to_tcp(&mut self, now: Time) -> bool {
        if self.open_tcp.0.is_none() {
            self.open_tcp.0 = Source::<Down<TcpOpening<'a>>>::next(&mut self.layer);
        }
        if self.open_tcp.0.is_none() {
            return false;
        }
        let part = &mut self.routes.routes_mut().0.0;
        let _ = SM::<Down<TcpOpening<'a>>>::step(part, now, &mut self.open_tcp);
        self.open_tcp.0.is_none()
    }

    fn down_to_tcp(&mut self, now: Time) -> bool {
        if self.to_tcp.0.is_none() && Holds::<Down<TcpCommand<'a>>>::holds(&self.layer) {
            self.to_tcp.0 = Source::<Down<TcpCommand<'a>>>::next(&mut self.layer);
        }
        if self.to_tcp.0.is_none() {
            return false;
        }
        let part = &mut self.routes.routes_mut().0.0;
        let _ = SM::<Down<TcpCommand<'a>>>::step(part, now, &mut self.to_tcp);
        self.to_tcp.0.is_none()
    }

    fn up_from_tcp(&mut self, now: Time) -> bool {
        if self.from_tcp.0.is_none() {
            let part = &mut self.routes.routes_mut().0.0;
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
        let udp = &mut self.routes.routes_mut().1.0;
        let _ = SM::<Down<ToUdp>>::step(udp, now, &mut self.to_udp);
        self.to_udp.0.is_none()
    }

    fn up_from_udp(&mut self, now: Time) -> bool {
        if self.from_udp.0.is_none() {
            let udp = &mut self.routes.routes_mut().1.0;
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
            sockets::Event::RefusedOpening { receive, send, .. } => {
                self.answer = Some(Answer::Refused(receive, send));
            }
            sockets::Event::Accepted {
                binding,
                connection,
                peer,
            } => self.accepted.push((binding, connection, peer)),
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
            sockets::Event::Refused { .. }
            | sockets::Event::NewConnection { .. }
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
    /// none moves. Whether any did. The layer and the transports settle
    /// on the first pass and after each pass that moved something between
    /// IP and the transports; a settle leaves nothing for the next one but
    /// what such a move brings.
    pub fn exchange<L: Below>(&mut self, ip: &mut L) -> bool {
        let now = self.now;
        let mut any = false;
        let mut first = true;
        loop {
            let mut moved = self.down_to_ip(ip, now);
            moved |= self.up_from_ip(ip, now);
            if Time::due(Wake::wake(&self.routes), now) {
                let mut none = Moving::<Up<IpUp>>(None);
                moved |= busy(SM::<Up<IpUp>>::step(&mut self.routes, now, &mut none), now);
            }
            let settled = (moved | first) && self.settle();
            first = false;
            if !(moved | settled) {
                return any;
            }
            any = true;
        }
    }

    /// IP takes what the transports hold for it, while it has room.
    fn down_to_ip<L: Below>(&mut self, ip: &mut L, now: Time) -> bool {
        if !Holds::<Down<Requests>>::holds(&self.routes) {
            return false;
        }
        let taken = SM::<Down<Requests>>::step(ip, now, &mut self.routes);
        busy(taken, now)
    }

    /// The demux takes what IP hands up, while its routes have room.
    fn up_from_ip<L: Below>(&mut self, ip: &mut L, now: Time) -> bool {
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
        Holds::<Down<Requests>>::holds(&self.routes)
    }
}

/// TCP's host on the heap, `records` records.
fn tcp_route<'a>(records: usize, packets: Packets, entropy: &mut Stream) -> TcpHost<'a> {
    let config = HostConfig {
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        reset_closed: true,
        recovery: false,
        ttl: 64,
        readiness: Readiness::InPlace,
    };
    let settings = TcpConfig {
        local_mss: 1460,
        mms_r: 1480,
        path_mtu: 1500,
        ..TcpConfig::default()
    };
    let connection = fictionet_heap::tcp::Sizes {
        sent: QUEUE,
        words: WORDS,
    };
    let memory = TcpMemory::host(
        fictionet_heap::tcp::HostSizes {
            records,
            connection,
        },
        &packets,
    );
    Tcp::new(config, settings, memory, entropy).expect("the TCP settings are valid")
}

/// UDP on the heap, a row for each of `records` ports.
fn udp_route(records: usize, packets: Packets, entropy: &mut Stream) -> UdpEngine {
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
        packets,
    );
    Udp::new(udp_config, UdpView(Addresses::NONE), pools, entropy)
        .expect("the UDP settings are valid")
}

/// The 32 octets an engine's secrets are drawn from, from a seed.
fn seed_of(seed: u64) -> [u8; 32] {
    let mut octets = [0u8; 32];
    Stream::new([seed.to_le_bytes()[0] ^ 0xa5; 32]).fill(&mut octets);
    octets[..8].copy_from_slice(&seed.to_le_bytes());
    octets
}

/// A SEND of the `count` octets written in the free room of the
/// connection's send buffer, pushed (RFC 9293 3.9.1.2).
pub const fn send_of<'a>(connection: Id, count: u64) -> Command<'a> {
    sockets::Command::Stream {
        connection,
        call: streams::Call::Send {
            count,
            params: SendParams::flags(false, true),
        },
    }
}
