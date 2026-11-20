//! The engine as a two-way machine of a stack (`fictionet_core::Stack`).
//!
//! `IpLayer` is the engine and at most one request the engine refused. From
//! below it takes what the link gives (`Link`), from above what a transport
//! asks (`Request`). It gives the upper queue up (`Output`) and the link
//! queue down (`Frame`). Every instance here calls the engine's own entry
//! points (`Ip::step`, `Ip::take_received`, `Ip::take_transmitted`,
//! `Ip::emit_icmp`) and reads its observers. Nothing here decides a protocol
//! question.
//!
//! A step from either side has one order. The clock moves to the step's
//! moment when it is behind (`Message::Tick`). Every input the source gives
//! is handed to `Ip::step`; from above, only while no request is held. A
//! step that moved the clock or took an input then offers the held request
//! again and encodes the waiting ICMP messages until one does not go. A step
//! that moved no clock and took no input does nothing.
//!
//! A request the engine refuses is held and offered again, so it waits as
//! the engine's spec says it does, and `Room` is false while it waits. A
//! request that names a delivery no longer outstanding is dropped: no later
//! state takes it. A packet the engine refuses is dropped: that happens only
//! once the delivery serials have run out.
//!
//! A held request waits as long as the engine refuses it. The layer does
//! not tell a request that waits for room from one the engine refuses for
//! good, so the second kind holds the upper side for good. The engine's
//! spec has such requests today (unit I16 lists them and closes them in the
//! spec and the engine, not here):
//!
//! - a send or a probe whose frames and whose refusal both pass the storage
//!   budget;
//! - a Port Unreachable whose link metadata or family does not fit its
//!   delivery;
//! - negative advice against a full table of failed gateways;
//! - a send, a probe or an ICMP message to a new remote destination once
//!   the route cache is full;
//! - a Redirect or negative advice that moves more routes than the upper
//!   queue has rows;
//! - any request once the route, path and failed-gateway caches fill the
//!   budget;
//! - anything behind an ICMP message at the head of its queue that the
//!   budget cannot hold once encoded, or that is too large to send.
//!
//! The wake is the next value of the clock. The engine has no deadline of
//! its own to read, and a later clock is the one thing a step with no input
//! acts on. So a stack that holds this layer asks for a step at every value
//! of the clock.

use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up, Wake};

use crate::buffer::Buffer;
use crate::config::Config;
use crate::engine::{Frame, Handle, Ip, LinkFailure, Message, Output, Send};
use crate::types::{END, LinkCast};
use fictionet_core::net::Address;

/// What the link gives the engine.
pub enum Link<B> {
    /// An IPv4 packet and how its frame was addressed.
    Packet4(B, LinkCast),
    /// An IPv6 packet. The flag is link multicast or broadcast.
    Packet6(B, bool),
    /// A transmission the link could not make.
    Failure(LinkFailure),
}

/// What the layer above asks of the engine: every `Message` a transport or
/// a protocol service sends.
pub enum Request<B> {
    Send(Send<B>),
    Probe(Send<B>, u32),
    PortUnreachable4(Handle, LinkCast),
    PortUnreachable6(Handle, bool),
    ReleaseDelivery(Handle),
    Redirect {
        sender: Address,
        destination: Address,
        tos: Option<u8>,
        gateway: Address,
    },
    SetTtl(u32),
    SetHopLimit(u32),
    MaxSizes4 {
        source: u32,
        destination: u32,
        tos: u8,
    },
    MaxSizes6 {
        source: u128,
        destination: u128,
        tos: u8,
    },
    ProbeSucceeded {
        source: Address,
        destination: Address,
        tos: u8,
        mtu: u32,
    },
    SourceFor4 {
        remote: u32,
        tos: u8,
    },
    SourceFor6 {
        remote: u128,
        tos: u8,
    },
    Advise {
        positive: bool,
        local: Address,
        remote: Address,
        tos: u8,
    },
}

impl<B> Link<B> {
    /// The engine message this input is.
    pub fn message(self) -> Message<B> {
        match self {
            Link::Packet4(bytes, link) => Message::Packet4(bytes, link),
            Link::Packet6(bytes, group) => Message::Packet6(bytes, group),
            Link::Failure(failure) => Message::LinkFailure(failure),
        }
    }
}

impl<B> Request<B> {
    /// The engine message this request is.
    pub fn message(self) -> Message<B> {
        match self {
            Request::Send(request) => Message::Send(request),
            Request::Probe(request, mtu) => Message::Probe(request, mtu),
            Request::PortUnreachable4(handle, link) => Message::PortUnreachable4(handle, link),
            Request::PortUnreachable6(handle, group) => Message::PortUnreachable6(handle, group),
            Request::ReleaseDelivery(handle) => Message::ReleaseDelivery(handle),
            Request::Redirect {
                sender,
                destination,
                tos,
                gateway,
            } => Message::Redirect {
                sender,
                destination,
                tos,
                gateway,
            },
            Request::SetTtl(value) => Message::SetTtl(value),
            Request::SetHopLimit(value) => Message::SetHopLimit(value),
            Request::MaxSizes4 {
                source,
                destination,
                tos,
            } => Message::MaxSizes4 {
                source,
                destination,
                tos,
            },
            Request::MaxSizes6 {
                source,
                destination,
                tos,
            } => Message::MaxSizes6 {
                source,
                destination,
                tos,
            },
            Request::ProbeSucceeded {
                source,
                destination,
                tos,
                mtu,
            } => Message::ProbeSucceeded {
                source,
                destination,
                tos,
                mtu,
            },
            Request::SourceFor4 { remote, tos } => Message::SourceFor4 { remote, tos },
            Request::SourceFor6 { remote, tos } => Message::SourceFor6 { remote, tos },
            Request::Advise {
                positive,
                local,
                remote,
                tos,
            } => Message::Advise {
                positive,
                local,
                remote,
                tos,
            },
        }
    }
}

impl<B: Clone> Request<B> {
    /// The same request again. The buffers are shared handles, so no octet
    /// is copied.
    fn copy(&self) -> Request<B> {
        match self {
            Request::Send(request) => Request::Send(copy_send(request)),
            Request::Probe(request, mtu) => Request::Probe(copy_send(request), *mtu),
            Request::PortUnreachable4(handle, link) => Request::PortUnreachable4(*handle, *link),
            Request::PortUnreachable6(handle, group) => Request::PortUnreachable6(*handle, *group),
            Request::ReleaseDelivery(handle) => Request::ReleaseDelivery(*handle),
            Request::Redirect {
                sender,
                destination,
                tos,
                gateway,
            } => Request::Redirect {
                sender: *sender,
                destination: *destination,
                tos: *tos,
                gateway: *gateway,
            },
            Request::SetTtl(value) => Request::SetTtl(*value),
            Request::SetHopLimit(value) => Request::SetHopLimit(*value),
            Request::MaxSizes4 {
                source,
                destination,
                tos,
            } => Request::MaxSizes4 {
                source: *source,
                destination: *destination,
                tos: *tos,
            },
            Request::MaxSizes6 {
                source,
                destination,
                tos,
            } => Request::MaxSizes6 {
                source: *source,
                destination: *destination,
                tos: *tos,
            },
            Request::ProbeSucceeded {
                source,
                destination,
                tos,
                mtu,
            } => Request::ProbeSucceeded {
                source: *source,
                destination: *destination,
                tos: *tos,
                mtu: *mtu,
            },
            Request::SourceFor4 { remote, tos } => Request::SourceFor4 {
                remote: *remote,
                tos: *tos,
            },
            Request::SourceFor6 { remote, tos } => Request::SourceFor6 {
                remote: *remote,
                tos: *tos,
            },
            Request::Advise {
                positive,
                local,
                remote,
                tos,
            } => Request::Advise {
                positive: *positive,
                local: *local,
                remote: *remote,
                tos: *tos,
            },
        }
    }
}

/// The same send again, its two ranges over the same buffers.
fn copy_send<B: Clone>(r: &Send<B>) -> Send<B> {
    Send {
        source: r.source,
        destination: r.destination,
        protocol: r.protocol,
        tos: r.tos,
        hop_limit: r.hop_limit,
        dont_fragment: r.dont_fragment,
        options: r.options.clone(),
        payload: r.payload.clone(),
        receiver_limit: r.receiver_limit,
        initializing: r.initializing,
    }
}

/// The engine as a layer of a stack: the engine, and the request it last
/// refused, if that request still waits.
pub struct IpLayer<B, const Q: usize, const S: usize, const F: usize, const H: usize> {
    ip: Ip<B, Q, S, F, H>,
    held: Option<Request<B>>,
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize>
    IpLayer<B, Q, S, F, H>
{
    /// A layer over a new engine (`Ip::new`), holding no request. None when
    /// the engine refuses the configuration, and at the clock's last value,
    /// where a layer has no next moment to ask for.
    pub fn new(host: Config, now: u64) -> Option<Self> {
        if now == u64::MAX {
            return None;
        }
        match Ip::new(host, now) {
            Some(ip) => Some(Self { ip, held: None }),
            None => None,
        }
    }

    /// The engine, for its observers.
    pub fn ip(&self) -> &Ip<B, Q, S, F, H> {
        &self.ip
    }

    /// Moves the clock to `now` when it is behind. Returns whether it was
    /// behind.
    fn advance(&mut self, now: Time) -> bool {
        if self.ip.now() < now.0 {
            let _ = self.ip.step(Message::Tick(now.0));
            true
        } else {
            false
        }
    }

    /// Whether `request` names a delivery that is not outstanding. The
    /// engine refuses such a request in every later state too: a serial is
    /// never given twice.
    fn stale(&self, request: &Request<B>) -> bool {
        match request {
            Request::ReleaseDelivery(handle) => self.ip.delivered_at(*handle) == END,
            Request::PortUnreachable4(handle, _) => self.ip.delivered_at(*handle) == END,
            Request::PortUnreachable6(handle, _) => self.ip.delivered_at(*handle) == END,
            _ => false,
        }
    }

    /// Hands `request` to the engine. When the engine refuses it, it is
    /// held, unless it is stale.
    fn offer(&mut self, request: Request<B>) {
        let again = request.copy();
        if !self.ip.step(request.message()) {
            if !self.stale(&again) {
                self.held = Some(again);
            }
        }
    }

    /// Offers the held request again.
    fn retry(&mut self) {
        if let Some(request) = self.held.take() {
            self.offer(request);
        }
    }

    /// Encodes the waiting ICMP messages until one does not go.
    fn encode_waiting(&mut self) {
        let mut going = true;
        while going {
            going = self.ip.emit_icmp();
        }
    }

    /// The end of a step. One that did something offers the held request
    /// again, encodes what waits and answers `now`. One that did nothing
    /// answers the wake.
    fn finish_step(&mut self, did: bool, now: Time) -> Option<Time> {
        if did {
            self.retry();
            self.encode_waiting();
            Some(now)
        } else {
            self.wake_at()
        }
    }

    /// The next value of the clock, or none at its last value.
    pub fn wake_at(&self) -> Option<Time> {
        let now = self.ip.now();
        if now == u64::MAX {
            None
        } else {
            Some(Time(now + 1))
        }
    }
}

/// From below: the link's packets and failures. The engine takes every one
/// it is offered.
impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> SM<Up<Link<B>>>
    for IpLayer<B, Q, S, F, H>
{
    fn step<I: Source<Up<Link<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.advance(now);
        let mut going = true;
        while going {
            match inputs.next() {
                Some(Up(link)) => {
                    let _ = self.ip.step(link.message());
                    did = true;
                }
                None => going = false,
            }
        }
        self.finish_step(did, now)
    }
}

/// From above: a transport's requests, taken while none is held.
impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> SM<Down<Request<B>>>
    for IpLayer<B, Q, S, F, H>
{
    fn step<I: Source<Down<Request<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.advance(now);
        let mut going = self.held.is_none();
        while going {
            match inputs.next() {
                Some(Down(request)) => {
                    self.offer(request);
                    did = true;
                    going = self.held.is_none();
                }
                None => going = false,
            }
        }
        self.finish_step(did, now)
    }
}

/// Upward: the upper queue, oldest first.
impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize>
    Source<Up<Output<B>>> for IpLayer<B, Q, S, F, H>
{
    fn next(&mut self) -> Option<Up<Output<B>>> {
        match self.ip.take_received() {
            Some(output) => Some(Up(output)),
            None => None,
        }
    }
}

/// Downward: the link queue, oldest first.
impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize>
    Source<Down<Frame<B>>> for IpLayer<B, Q, S, F, H>
{
    fn next(&mut self) -> Option<Down<Frame<B>>> {
        match self.ip.take_transmitted() {
            Some(frame) => Some(Down(frame)),
            None => None,
        }
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Holds<Up<Output<B>>>
    for IpLayer<B, Q, S, F, H>
{
    fn holds(&self) -> bool {
        self.ip.holds_received()
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize>
    Holds<Down<Frame<B>>> for IpLayer<B, Q, S, F, H>
{
    fn holds(&self) -> bool {
        self.ip.holds_transmitted()
    }
}

/// The engine takes every packet it is offered.
impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Room<Up<Link<B>>>
    for IpLayer<B, Q, S, F, H>
{
    fn room(&self) -> bool {
        true
    }
}

/// A request is taken while none is held.
impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize>
    Room<Down<Request<B>>> for IpLayer<B, Q, S, F, H>
{
    fn room(&self) -> bool {
        self.held.is_none()
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Wake
    for IpLayer<B, Q, S, F, H>
{
    fn wake(&self) -> Option<Time> {
        self.wake_at()
    }
}

#[cfg(test)]
mod tests {
    //! The layer against the engine's own calls. A layer and a bare engine
    //! are built from one configuration. The layer is driven through its
    //! instances, the engine through `Ip::step`, `Ip::emit_icmp` and the two
    //! drains in the order the module documents. The tests compare what the
    //! two hold and give.

    use std::rc::Rc;
    use std::vec::Vec;

    use etherparse::PacketBuilder;
    use fictionet_codec::parse::Span;
    use fictionet_core::FromIter;

    use super::*;
    use crate::{Held, List, Local4, Prefix6, Set256};

    #[derive(Clone, Debug)]
    struct Buf(Rc<[u8]>);

    impl AsRef<[u8]> for Buf {
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }

    impl Buffer for Buf {
        type Draft = Vec<u8>;

        fn draft(len: usize) -> Vec<u8> {
            std::vec![0; len]
        }

        fn write(draft: &mut Vec<u8>, at: usize, bytes: &[u8]) {
            let end = (at + bytes.len()).min(draft.len());
            if at < end {
                draft[at..end].copy_from_slice(&bytes[..end - at]);
            }
        }

        fn seal(draft: Vec<u8>) -> Self {
            Buf(Rc::from(draft))
        }
    }

    type Engine = Ip<Buf, 64, 8, 128, 256>;
    type Layer = IpLayer<Buf, 64, 8, 128, 256>;

    const HOST4: [u8; 4] = [192, 0, 2, 1];
    const PEER4: [u8; 4] = [192, 0, 2, 9];
    const HOST6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];

    fn config() -> Config {
        let mut local4 = List::<Local4>::EMPTY;
        local4.items[0] = Local4 {
            address: u32::from_be_bytes(HOST4),
            mask: 0xffff_ff00,
        };
        local4.len = 1;
        let mut gateways4 = List::<u32>::EMPTY;
        gateways4.items[0] = u32::from_be_bytes([192, 0, 2, 254]);
        gateways4.len = 1;
        let mut own6 = List::<u128>::EMPTY;
        own6.items[0] = u128::from_be_bytes(HOST6);
        own6.len = 1;
        let upper = Set256::EMPTY.with(6).with(17);
        Config {
            local4,
            broadcast4: List::<u32>::EMPTY,
            groups4: List::<u32>::EMPTY,
            own6,
            anycast6: List::<u128>::EMPTY,
            groups6: List::<u128>::EMPTY,
            on_link6: List {
                items: [Prefix6 {
                    prefix: u128::from_be_bytes(HOST6),
                    bits: 64,
                }; crate::ADDRESSES],
                len: 1,
            },
            gateways4,
            gateways6: List::<u128>::EMPTY,
            upper4: upper,
            upper6: upper,
            known_option6: Set256::EMPTY,
            mtu4: 1500,
            mtu6: 1500,
            emtu4: 65535,
            emtu6: 65535,
            timeout4: 60000,
            slots: 8,
            mdl_beyond_minute: 60000,
            default_ttl: 64,
            default_hop_limit: 64,
            error_rate: 10,
            error_burst: 4,
            probe_interval: 600000,
            unreachable6: true,
            discover4: false,
            discover6: false,
            pmtu_age: Some(600000),
            state_budget: 1 << 30,
            id_seed: [7; 32],
        }
    }

    fn engine(now: u64) -> Engine {
        match Engine::new(config(), now) {
            Some(e) => e,
            None => panic!("a valid configuration is refused"),
        }
    }

    fn layer(now: u64) -> Layer {
        match Layer::new(config(), now) {
            Some(l) => l,
            None => panic!("a valid configuration is refused"),
        }
    }

    /// xorshift64*, seeded per test.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
        }

        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }

        fn bytes(&mut self, n: usize) -> Vec<u8> {
            (0..n).map(|_| self.next() as u8).collect()
        }
    }

    fn whole(bytes: Vec<u8>) -> Held<Buf> {
        let end = bytes.len();
        Held {
            buf: Buf(Rc::from(bytes)),
            span: Span { start: 0, end },
        }
    }

    /// The link input a seed names: a UDP datagram from the peer, an Echo
    /// Request, or random octets. The same seed gives the same input.
    fn link(seed: u64) -> Link<Buf> {
        let mut rng = Rng(seed | 1);
        let payload = {
            let n = rng.below(200) as usize;
            rng.bytes(n)
        };
        let mut out = Vec::new();
        match rng.below(3) {
            0 => PacketBuilder::ipv4(PEER4, HOST4, 64)
                .udp(4000, 5000)
                .write(&mut out, &payload)
                .unwrap(),
            1 => PacketBuilder::ipv4(PEER4, HOST4, 64)
                .icmpv4_echo_request(rng.next() as u16, rng.next() as u16)
                .write(&mut out, &payload)
                .unwrap(),
            _ => out = payload,
        }
        Link::Packet4(Buf(Rc::from(out)), LinkCast::Unicast)
    }

    /// The request a seed names: mostly sends, some settings and queries.
    fn request(seed: u64) -> Request<Buf> {
        let mut rng = Rng(seed | 1);
        match rng.below(8) {
            0 => Request::SetTtl(rng.below(400) as u32),
            1 => Request::SourceFor4 {
                remote: u32::from_be_bytes(PEER4),
                tos: 0,
            },
            _ => {
                let n = rng.below(3000) as usize;
                Request::Send(Send {
                    source: Address::V4(u32::from_be_bytes(HOST4)),
                    destination: Address::V4(u32::from_be_bytes(PEER4)),
                    protocol: 17,
                    tos: 0,
                    hop_limit: None,
                    dont_fragment: rng.below(2) == 0,
                    options: whole(Vec::new()),
                    payload: whole(rng.bytes(n)),
                    receiver_limit: None,
                    initializing: false,
                })
            }
        }
    }

    fn frame_bytes(f: &Frame<Buf>) -> Vec<u8> {
        let mut out = f.head[..f.head_len as usize].to_vec();
        out.extend_from_slice(f.body.bytes());
        out
    }

    /// The engine's own calls in the order the module documents, with the
    /// held request kept as its seed.
    struct Called {
        ip: Engine,
        held: Option<u64>,
        /// How many requests were held, and how many of those went later.
        waited: u64,
        went: u64,
    }

    impl Called {
        fn new(now: u64) -> Self {
            Called {
                ip: engine(now),
                held: None,
                waited: 0,
                went: 0,
            }
        }

        fn advance(&mut self, now: u64) -> bool {
            if self.ip.now() < now {
                let _ = self.ip.step(Message::Tick(now));
                true
            } else {
                false
            }
        }

        fn offer(&mut self, seed: u64) -> bool {
            if self.ip.step(request(seed).message()) {
                true
            } else {
                self.held = Some(seed);
                self.waited += 1;
                false
            }
        }

        fn finish(&mut self, did: bool, now: u64) -> Option<Time> {
            if did {
                if let Some(seed) = self.held.take() {
                    self.waited -= 1;
                    if self.offer(seed) {
                        self.went += 1;
                    }
                }
                while self.ip.emit_icmp() {}
                Some(Time(now))
            } else if self.ip.now() == u64::MAX {
                None
            } else {
                Some(Time(self.ip.now() + 1))
            }
        }

        fn below(&mut self, now: u64, seeds: &[u64]) -> Option<Time> {
            let mut did = self.advance(now);
            for seed in seeds {
                let _ = self.ip.step(link(*seed).message());
                did = true;
            }
            self.finish(did, now)
        }

        /// Returns the wake and how many requests were taken.
        fn above(&mut self, now: u64, seeds: &[u64]) -> (Option<Time>, usize) {
            let mut did = self.advance(now);
            let mut taken = 0;
            for seed in seeds {
                if self.held.is_some() {
                    break;
                }
                let _ = self.offer(*seed);
                taken += 1;
                did = true;
            }
            (self.finish(did, now), taken)
        }
    }

    /// The layer and the called engine show the same observers, and their
    /// queues give the same frames and as many outputs. Pulls up to `frames`
    /// frames and `outputs` outputs from each.
    fn same(l: &mut Layer, c: &mut Called, frames: u64, outputs: u64) {
        assert_eq!(l.ip.now(), c.ip.now());
        assert_eq!(l.ip.storage(), c.ip.storage());
        assert_eq!(l.held.is_some(), c.held.is_some());
        assert_eq!(Room::<Down<Request<Buf>>>::room(l), c.held.is_none());
        assert!(Room::<Up<Link<Buf>>>::room(l));
        assert_eq!(Wake::wake(l), l.wake_at());
        for _ in 0..frames {
            assert_eq!(
                Holds::<Down<Frame<Buf>>>::holds(l),
                c.ip.holds_transmitted()
            );
            let got = Source::<Down<Frame<Buf>>>::next(l);
            let want = c.ip.take_transmitted();
            match (got, want) {
                (Some(Down(a)), Some(b)) => assert_eq!(frame_bytes(&a), frame_bytes(&b)),
                (None, None) => break,
                _ => panic!("the link queue and the downward output differ"),
            }
        }
        for _ in 0..outputs {
            assert_eq!(Holds::<Up<Output<Buf>>>::holds(l), c.ip.holds_received());
            let got = Source::<Up<Output<Buf>>>::next(l);
            let want = c.ip.take_received();
            match (got, want) {
                (Some(_), Some(_)) => {}
                (None, None) => break,
                _ => panic!("the upper queue and the upward output differ"),
            }
        }
        assert_eq!(l.ip.storage(), c.ip.storage());
    }

    /// Steps from both sides, with more sends than the link queue has rows
    /// and pulls only now and then, so requests are held and go later.
    #[test]
    fn a_step_is_the_engine_calls() {
        let mut rng = Rng(0x1b_0001);
        let mut waited = 0;
        let mut went = 0;
        for _ in 0..60 {
            let mut l = layer(10);
            let mut c = Called::new(10);
            let mut now = 10;
            for _ in 0..40 {
                now += rng.below(3) * rng.below(40000);
                if rng.below(3) == 0 {
                    let seeds: Vec<u64> = (0..rng.below(4)).map(|_| rng.next()).collect();
                    let mut source = FromIter(seeds.iter().map(|s| Up(link(*s))));
                    let woke = SM::<Up<Link<Buf>>>::step(&mut l, Time(now), &mut source);
                    assert_eq!(woke, c.below(now, &seeds));
                    assert!(source.next().is_none());
                } else {
                    let seeds: Vec<u64> = (0..rng.below(40)).map(|_| rng.next()).collect();
                    let mut source = FromIter(seeds.iter().map(|s| Down(request(*s))));
                    let woke = SM::<Down<Request<Buf>>>::step(&mut l, Time(now), &mut source);
                    let (want, taken) = c.above(now, &seeds);
                    assert_eq!(woke, want);
                    // The requests the layer left are the ones not taken.
                    let mut left = 0;
                    while source.next().is_some() {
                        left += 1;
                    }
                    assert_eq!(left, seeds.len() - taken);
                }
                let frames = rng.below(3) * rng.below(80);
                let outputs = rng.below(3) * rng.below(80);
                same(&mut l, &mut c, frames, outputs);
            }
            same(&mut l, &mut c, 1000, 1000);
            waited += c.waited + c.went;
            went += c.went;
        }
        // Some request was held, and some held request went later.
        assert!(waited > 0);
        assert!(went > 0);
    }

    /// A step with no input at a clock that has not moved changes nothing
    /// and answers the wake, the wake is past the clock, and a held request
    /// stays held.
    #[test]
    fn a_step_with_nothing_to_do_rests() {
        let mut rng = Rng(0x1b_0003);
        let mut held = 0;
        for _ in 0..100 {
            let start = rng.next() >> 1;
            let mut l = layer(start);
            let seeds: Vec<u64> = (0..rng.below(120)).map(|_| rng.next()).collect();
            let mut source = FromIter(seeds.iter().map(|s| Down(request(*s))));
            let _ = SM::<Down<Request<Buf>>>::step(&mut l, Time(start), &mut source);
            let earlier = start - rng.below(start + 1);
            let storage = l.ip.storage();
            let up = l.ip.holds_received();
            let down = l.ip.holds_transmitted();
            let waiting = l.held.is_some();
            if waiting {
                held += 1;
            }
            let woke = if rng.below(2) == 0 {
                let mut none = FromIter(Vec::<Up<Link<Buf>>>::new().into_iter());
                SM::<Up<Link<Buf>>>::step(&mut l, Time(earlier), &mut none)
            } else {
                // With a request held, a step from above takes none.
                let mut more = FromIter(seeds.iter().map(|s| Down(request(*s))));
                let woke = SM::<Down<Request<Buf>>>::step(&mut l, Time(earlier), &mut more);
                if !waiting {
                    continue;
                }
                let mut left = 0;
                while more.next().is_some() {
                    left += 1;
                }
                assert_eq!(left, seeds.len());
                woke
            };
            assert_eq!(woke, Wake::wake(&l));
            match woke {
                Some(t) => assert!(t.0 > l.ip.now()),
                None => panic!("a clock below its last value has a next value"),
            }
            assert_eq!(l.ip.now(), start);
            assert_eq!(l.ip.storage(), storage);
            assert_eq!(l.ip.holds_received(), up);
            assert_eq!(l.ip.holds_transmitted(), down);
            assert_eq!(l.held.is_some(), waiting);
        }
        assert!(held > 0);
    }

    /// A request for a delivery that is not outstanding is dropped, not
    /// held: the requests after it are taken in the same step.
    #[test]
    fn a_stale_handle_is_dropped() {
        let mut rng = Rng(0x1b_0005);
        for _ in 0..100 {
            let mut l = layer(0);
            let handle = Handle {
                row: rng.below(200) as usize,
                serial: rng.next(),
            };
            let stale = match rng.below(3) {
                0 => Request::ReleaseDelivery(handle),
                1 => Request::PortUnreachable4(handle, LinkCast::Unicast),
                _ => Request::PortUnreachable6(handle, false),
            };
            let after = Request::SourceFor4 {
                remote: u32::from_be_bytes(PEER4),
                tos: 0,
            };
            let mut source = FromIter(std::vec![Down(stale), Down(after)].into_iter());
            let woke = SM::<Down<Request<Buf>>>::step(&mut l, Time(0), &mut source);
            assert_eq!(woke, Some(Time(0)));
            assert!(source.next().is_none());
            assert!(l.held.is_none());
            assert!(Room::<Down<Request<Buf>>>::room(&l));
            // The request after the stale one was answered.
            assert!(Holds::<Up<Output<Buf>>>::holds(&l));
        }
    }

    /// At the clock's last value there is no wake, and no layer starts there.
    #[test]
    fn the_last_clock_value_has_no_wake() {
        assert!(Layer::new(config(), u64::MAX).is_none());
        let mut l = layer(u64::MAX - 1);
        assert_eq!(Wake::wake(&l), Some(Time(u64::MAX)));
        let mut none = FromIter(Vec::<Up<Link<Buf>>>::new().into_iter());
        let woke = SM::<Up<Link<Buf>>>::step(&mut l, Time(u64::MAX), &mut none);
        assert_eq!(woke, Some(Time(u64::MAX)));
        assert_eq!(Wake::wake(&l), None);
    }
}
