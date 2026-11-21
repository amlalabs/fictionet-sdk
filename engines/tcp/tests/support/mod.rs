//! Shared support for the scenario tests ported from smoltcp's TCP socket
//! tests. The test plays the peer: it drives one engine through its public
//! step API, builds the peer's segments by hand and reads both of the
//! engine's outputs (requests for IP and notices for the application).
//! Each test file uses part of it.
#![allow(dead_code)]

use fictionet_engine_tcp::send::Owed;
use std::boxed::Box;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec;
use std::vec::Vec;

use fictionet_core::Address;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Down, Piece, SM, Source, Time, Up};
use fictionet_engine_tcp::{
    Arrival, CallError, Changes, Command, Config, Endpoint, Event, Incoming, IpRequest, IpUp,
    Memory, Mptcp, Notice, OpenOptions, Options, PROTOCOL, Parts, Payload, Report, Segment,
    SendParams, Socket, State, TcpConnection, Upward, flags,
};
use fictionet_interface_datagrams as datagrams;
use fictionet_interface_streams as streams;

/// This host's address.
pub const LOCAL: Address = Address::V4(0x0a00_0001);
/// The peer's address.
pub const PEER: Address = Address::V4(0x0a00_0002);
/// This host's port.
pub const LOCAL_PORT: u16 = 4000;
/// The peer's port.
pub const PEER_PORT: u16 = 80;

/// A segment as IP hands it up, from the peer to this host's address.
pub fn received(arrival: Arrival<Mem>) -> IpUp<Mem> {
    IpUp::<Mem>::Upward(Upward::Transport {
        protocol: PROTOCOL,
        d: Incoming::<Mem> {
            options: fictionet_engine_tcp::Options4::NONE,
            source: PEER,
            destination: LOCAL,
            arrival,
        },
    })
}

/// Octets the engine and the test share.
#[derive(Clone)]
pub struct Buf(pub Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        match Rc::get_mut(&mut self.0) {
            Some(bytes) => bytes,
            None => &mut [],
        }
    }
}

/// A packet as a test makes it: narrowing copies, which a test may do.
impl fictionet_core::pool::Packet for Buf {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if (start > end) | (end > self.0.len()) {
            return None;
        }
        Some(Buf(Rc::from(&self.0[start..end])))
    }
}

/// The packet pool: fresh octets from the heap.
pub struct Heap;

impl fictionet_core::pool::Packets for Heap {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(Buf(Rc::from(std::vec![0u8; len])))
    }
}

/// The receive and send buffers an open hands over.
pub type Bytes = Vec<u8>;

/// What the application is told.
pub type Told = Event<Mem>;

/// The report a notice gives, if it is one.
pub fn report_of(n: &Told) -> Option<&Report> {
    match n {
        streams::Event::Stream {
            notice: Notice::Report(r),
            ..
        } => Some(r),
        _ => None,
    }
}

/// The error a notice refuses a call with, if it is one.
pub fn refusal_of(n: &Told) -> Option<&CallError> {
    match n {
        streams::Event::Stream {
            notice: Notice::Refused(e),
            ..
        } => Some(e),
        _ => None,
    }
}

/// A call on the connection's stream.
pub fn call(call: streams::Call<Buf, SendParams>) -> Command<Mem> {
    Command::<Mem>::Stream { slot: (), call }
}

/// SEND of `data` with the URGENT and PUSH flags.
pub fn send(data: Octets<Buf>, urgent: bool, push: bool) -> Command<Mem> {
    call(streams::Call::Send {
        data,
        params: SendParams::flags(urgent, push),
    })
}

/// The connection's settings call, with the settings `changes`.
pub fn set(changes: Changes) -> Command<Mem> {
    streams::Command::Set {
        slot: (),
        settings: changes,
    }
}

/// RECEIVE: the application took `count` octets.
pub fn receive(count: u64) -> Command<Mem> {
    call(streams::Call::Receive { count })
}

/// CLOSE.
pub fn close() -> Command<Mem> {
    call(streams::Call::Close)
}

/// ABORT.
pub fn abort() -> Command<Mem> {
    call(streams::Call::Abort)
}

/// STATUS.
pub fn status() -> Command<Mem> {
    Command::<Mem>::Status { slot: () }
}

/// The tests' memory: vectors.
pub struct Mem;

impl Memory for Mem {
    type Packet = Buf;
    type Packets = Heap;
    type Buffer = Bytes;
    type Bitmap = Vec<u64>;
    type Sent = Vec<fictionet_engine_tcp::send::Sent>;
    type Ip = Vec<Option<Owed<Self::Packet>>>;
    type User = Vec<Option<Event<Self>>>;
    type Deferred = Vec<Option<fictionet_engine_tcp::rules::Raw<Buf>>>;
}

/// The engine the unit tests use.
pub type Engine = TcpConnection<Mem>;

/// One connection's memory: 160 retransmission entries, 64 requests for
/// IP, 64 notices, 64 deferred segments, and the bitmaps.
pub fn parts() -> Parts<Mem> {
    Parts {
        packets: Heap,
        held: vec![0; HELD_WORDS],
        board: vec![0; BOARD_WORDS],
        sent: vec![fictionet_engine_tcp::send::Sent::EMPTY; 160],
        ip: (0..64).map(|_| None).collect(),
        user: (0..64).map(|_| None).collect(),
        deferred: (0..64).map(|_| None).collect(),
    }
}

/// The held bitmap's words: 64 octets of receive buffer each.
pub const HELD_WORDS: usize = 1024;
/// The SACK scoreboard's words: 64 octets of send buffer each, less two.
pub const BOARD_WORDS: usize = 1040;

/// A test connection's settings: the engine's configuration and the sizes
/// of the buffers its open hands over.
#[derive(Clone, Copy)]
pub struct Setup {
    pub config: Config,
    pub receive: usize,
    pub send: usize,
}

impl From<Config> for Setup {
    /// 65535-octet buffers each way.
    fn from(config: Config) -> Self {
        Setup {
            config,
            receive: 65535,
            send: 65535,
        }
    }
}

/// `config` with a receive buffer of `receive` octets.
pub fn with_receive(config: Config, receive: usize) -> Setup {
    Setup {
        receive,
        ..Setup::from(config)
    }
}

/// `config` with a send buffer of `send` octets.
pub fn with_send(config: Config, send: usize) -> Setup {
    Setup {
        send,
        ..Setup::from(config)
    }
}

/// The spec's defaults with every option off: no timestamps, window
/// scaling, SACK or ECN.
pub fn plain() -> Config {
    Config {
        timestamps_enabled: false,
        scale_enabled: false,
        sack_enabled: false,
        ecn_enabled: false,
        ..Config::default()
    }
}

/// Owned octets holding `bytes`.
pub fn octets(bytes: &[u8]) -> Octets<Buf> {
    Octets::new(Buf(Rc::from(bytes)))
}

/// A range of a buffer holding `bytes`, as a segment carries it.
pub fn piece(bytes: &[u8]) -> Piece<Buf> {
    Piece::new(Buf(Rc::from(bytes)))
}

/// A segment's text, both pieces in order.
pub fn text(payload: &Payload<Buf>) -> Vec<u8> {
    Vec::from(payload.bytes())
}

/// A peer segment with no options.
pub fn segment(seq: u32, ack: u32, bits: u8, window: u16, payload: &[u8]) -> Segment<Buf> {
    Segment {
        source_port: PEER_PORT,
        destination_port: LOCAL_PORT,
        seq,
        ack,
        flags: bits,
        window,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: if payload.is_empty() {
            Payload::empty()
        } else {
            Payload::one(piece(payload))
        },
    }
}

/// Whether `s` carries every bit of `bits`.
pub fn has(s: &Segment<Buf>, bits: u8) -> bool {
    s.flags & bits == bits
}

/// An arrival from a valid unicast source.
pub fn arrival(segment: Segment<Buf>, more: bool) -> Arrival<Mem> {
    Arrival::<Mem> {
        segment,
        broadcast_destination: false,
        source_valid: true,
        more,
        ce: false,
        return_route: None,
    }
}

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

/// One engine, its clock, and what it has told the application and asked
/// of IP besides segments, oldest first.
pub struct Host {
    pub tcp: Box<Engine>,
    /// The ISS every SYN the engine sends takes, whenever it is drawn.
    pub iss: u32,
    pub now: u64,
    pub notices: Vec<Told>,
    /// The text the application read and consumed since the notices were
    /// last taken (`told`).
    pub delivered: Vec<u8>,
    /// How much of `delivered` was read when the end of the stream was
    /// told.
    pub end_after: Option<usize>,
    pub other: Vec<IpRequest<Mem>>,
    /// Whether the application reads the ready text as it comes. An
    /// application that does not leaves it in the receive buffer, which
    /// closes the window as it fills (RFC 9293 section 3.8.6.2.2).
    pub reading: bool,
    /// The buffers' sizes an open hands over.
    pub receive: usize,
    pub send: usize,
}

impl Host {
    pub fn new(setup: impl Into<Setup>, iss: u32) -> Self {
        let setup = setup.into();
        let engine = Engine::new(setup.config, parts());
        Host {
            tcp: Box::new(engine.ok().expect("valid configuration")),
            iss,
            now: 0,
            notices: Vec::new(),
            delivered: Vec::new(),
            end_after: None,
            other: Vec::new(),
            reading: true,
            receive: setup.receive,
            send: setup.send,
        }
    }

    /// RFC 6528's offset for the clock now, so that an ISS drawn now is
    /// the host's `iss`.
    fn key_iss(&mut self) {
        let clock = (self.now as u32).wrapping_mul(250);
        self.tcp.set_iss_offset(self.iss.wrapping_sub(clock));
    }

    /// An active OPEN to the peer's socket with fresh buffers of the
    /// host's sizes.
    pub fn active_open(&self) -> Command<Mem> {
        self.active_open_with(OpenOptions::kept())
    }

    /// An active OPEN to the peer's socket with OPEN's other parameters
    /// `options`.
    pub fn active_open_with(&self, options: OpenOptions) -> Command<Mem> {
        Command::<Mem>::Open {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: Some(LOCAL),
                port: LOCAL_PORT,
                remote: Some(Socket {
                    address: PEER,
                    port: PEER_PORT,
                }),
                route: None,
                options,
            },
            receive: vec![0; self.receive],
            send: vec![0; self.send],
        }
    }

    /// A passive OPEN with fresh buffers of the host's sizes.
    pub fn passive_open(&self) -> Command<Mem> {
        self.passive_open_with(OpenOptions::kept())
    }

    /// A passive OPEN with OPEN's other parameters `options`.
    pub fn passive_open_with(&self, options: OpenOptions) -> Command<Mem> {
        Command::<Mem>::Listen {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: None,
                port: LOCAL_PORT,
                remote: None,
                route: None,
                options,
            },
            receive: vec![0; self.receive],
            send: vec![0; self.send],
        }
    }

    /// Gives one command at the clock. Answers whether the engine took it.
    pub fn command(&mut self, command: Command<Mem>) -> bool {
        let mut feed = Feed(VecDeque::from([Down(command)]));
        self.key_iss();
        SM::<Down<Command<Mem>>>::step(&mut *self.tcp, Time(self.now), &mut feed);
        self.drain_notices();
        feed.0.is_empty()
    }

    /// Gives one input from IP at the clock. Answers whether the engine
    /// took it.
    pub fn below(&mut self, below: IpUp<Mem>) -> bool {
        let mut feed = Feed(VecDeque::from([Up(below)]));
        self.key_iss();
        SM::<Up<IpUp<Mem>>>::step(&mut *self.tcp, Time(self.now), &mut feed);
        self.drain_notices();
        feed.0.is_empty()
    }

    /// Stops reading (`on`), or reads again: what is ready is read and
    /// consumed at once, as an application that comes back to it.
    pub fn hold(&mut self, on: bool) {
        self.reading = !on;
        self.drain_notices();
    }

    /// Delivers one peer segment, with no further arrivals behind it.
    pub fn arrive(&mut self, segment: Segment<Buf>) -> bool {
        self.below(received(arrival(segment, false)))
    }

    /// Moves the clock by `ms` and runs a step with no input, so due
    /// timers fire.
    pub fn advance(&mut self, ms: u64) {
        self.now += ms;
        let mut feed: Feed<Up<IpUp<Mem>>> = Feed(VecDeque::new());
        self.key_iss();
        SM::<Up<IpUp<Mem>>>::step(&mut *self.tcp, Time(self.now), &mut feed);
        self.drain_notices();
    }

    /// Takes every notice, and reads all the ready text where it lies and
    /// consumes it while the engine takes commands, as an application that
    /// reads at once.
    fn drain_notices(&mut self) {
        loop {
            while let Some(Up(notice)) = Source::<Up<Told>>::next(&mut *self.tcp) {
                if let Some(Report::ConnectionClosing) = report_of(&notice) {
                    self.end_after = Some(self.delivered.len());
                }
                self.notices.push(notice);
            }
            let ready = self.tcp.ready();
            if (ready == 0)
                || !self.reading
                || !fictionet_core::Room::<Down<Command<Mem>>>::room(&*self.tcp)
            {
                return;
            }
            let (first, second) = self.tcp.readable();
            self.delivered.extend_from_slice(first);
            self.delivered.extend_from_slice(second);
            let mut feed = Feed(VecDeque::from([Down(receive(ready))]));
            self.key_iss();
            SM::<Down<Command<Mem>>>::step(&mut *self.tcp, Time(self.now), &mut feed);
            assert!(feed.0.is_empty(), "the engine took the command");
        }
    }

    /// Takes every request queued for IP. Segments come back in order; the
    /// other requests go to `other`.
    pub fn sent(&mut self) -> Vec<Segment<Buf>> {
        self.outgoing().into_iter().map(|p| p.segment).collect()
    }

    /// Takes outgoing packets including the IP settings requested by TCP.
    pub fn outgoing(&mut self) -> Vec<Outgoing> {
        let mut out = Vec::new();
        while let Some(Down(output)) = Source::<Down<IpRequest<Mem>>>::next(&mut *self.tcp) {
            match output {
                datagrams::Request::Send(send) => out.push(Outgoing {
                    ect: send.tos & 3 == 2,
                    diffserv: send.tos >> 2,
                    ttl: send.hop_limit,
                    dont_fragment: send.dont_fragment,
                    source: send.source,
                    destination: send.destination,
                    segment: send.payload.segment,
                }),
                other => self.other.push(other),
            }
        }
        out
    }

    /// Takes the notices told so far, and forgets the text read with them.
    pub fn told(&mut self) -> Vec<Told> {
        self.delivered.clear();
        self.end_after = None;
        core::mem::take(&mut self.notices)
    }

    /// The octets read since the notices were last taken, in order.
    pub fn read(&self) -> Vec<u8> {
        self.delivered.clone()
    }

    /// Whether some notice told so far passes `test`.
    pub fn was_told(&self, test: fn(&Told) -> bool) -> bool {
        self.notices.iter().any(test)
    }
}

/// One segment for IP with what TCP asks of IP for it (`Request::Send`):
/// the ECT codepoint and the DSCP of its TOS, its TTL, Don't Fragment and
/// its addresses.
pub struct Outgoing {
    pub segment: Segment<Buf>,
    pub ect: bool,
    pub diffserv: u8,
    pub ttl: Option<u8>,
    pub dont_fragment: bool,
    pub source: Address,
    pub destination: Address,
}

/// An engine after a three-way handshake and the peer's sequence numbers:
/// the peer's next sequence number and what it has acknowledged.
pub struct Connected {
    pub host: Host,
    /// The engine's ISS.
    pub iss: u32,
    /// The next sequence number the peer sends.
    pub peer_next: u32,
}

/// Opens actively: the engine sends a SYN, the peer answers SYN-ACK with
/// `options`, the engine ACKs. Ends ESTABLISHED with nothing queued.
pub fn active(setup: impl Into<Setup>, iss: u32, peer_iss: u32, options: Options) -> Connected {
    let mut host = Host::new(setup, iss);
    assert!(host.command(host.active_open()));
    assert_eq!(host.tcp.state(), State::SynSent);
    let syn = host.sent();
    assert_eq!(syn.len(), 1, "one SYN");
    assert!(has(&syn[0], flags::SYN) && !has(&syn[0], flags::ACK));
    assert_eq!(syn[0].seq, iss);
    let mut answer = segment(
        peer_iss,
        iss.wrapping_add(1),
        flags::SYN | flags::ACK,
        65535,
        &[],
    );
    answer.options = options;
    assert!(host.arrive(answer));
    assert_eq!(host.tcp.state(), State::Established);
    let ack = host.sent();
    assert_eq!(ack.len(), 1, "one ACK of the SYN");
    assert!(has(&ack[0], flags::ACK) && !has(&ack[0], flags::SYN));
    assert_eq!(ack[0].ack, peer_iss.wrapping_add(1));
    host.told();
    Connected {
        host,
        iss,
        peer_next: peer_iss.wrapping_add(1),
    }
}

/// Opens passively: LISTEN, the peer's SYN with `options`, the engine's
/// SYN-ACK, the peer's ACK. Ends ESTABLISHED with nothing queued.
pub fn passive(setup: impl Into<Setup>, iss: u32, peer_iss: u32, options: Options) -> Connected {
    let mut host = Host::new(setup, iss);
    assert!(host.command(host.passive_open()));
    assert_eq!(host.tcp.state(), State::Listen);
    let mut syn = segment(peer_iss, 0, flags::SYN, 65535, &[]);
    syn.options = options;
    assert!(host.arrive(syn));
    assert_eq!(host.tcp.state(), State::SynReceived);
    let synack = host.sent();
    assert_eq!(synack.len(), 1, "one SYN-ACK");
    assert!(has(&synack[0], flags::SYN | flags::ACK));
    assert_eq!(synack[0].seq, iss);
    assert_eq!(synack[0].ack, peer_iss.wrapping_add(1));
    assert!(host.arrive(segment(
        peer_iss.wrapping_add(1),
        iss.wrapping_add(1),
        flags::ACK,
        65535,
        &[],
    )));
    assert_eq!(host.tcp.state(), State::Established);
    host.sent();
    host.told();
    Connected {
        host,
        iss,
        peer_next: peer_iss.wrapping_add(1),
    }
}

/// Finds the RFC's cumulative ACK without constraining other permitted output.
pub fn acknowledges(packets: &[Segment<Buf>], seq: u32, ack: u32) {
    assert!(
        packets
            .iter()
            .any(|p| { has(p, flags::ACK) && !has(p, flags::RST) && p.seq == seq && p.ack == ack }),
        "ACK with SEQ={seq} ACK={ack} required"
    );
}
