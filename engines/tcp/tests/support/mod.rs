//! Shared support for the scenario tests ported from smoltcp's TCP socket
//! tests. The test plays the peer: it drives one engine through its public
//! step API, builds the peer's segments by hand and reads both of the
//! engine's outputs (requests for IP and notices for the application).
//! Each test file uses part of it.
#![allow(dead_code)]

use std::boxed::Box;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec::Vec;

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Down, Piece, SM, Source, Time, Up};
use fictionet_engine_tcp::{
    Arrival, Below, Command, Config, IpOutput, Notice, Options, Outgoing, Payload, Route, Segment,
    Services, State, Tcp, flags, part_bytes,
};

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

/// The world: a fixed initial sequence number, so a test knows it.
pub struct World {
    pub iss: u32,
}

impl Services<Buf> for World {
    fn iss(&mut self, _now: u64) -> u32 {
        self.iss
    }
    fn buffer(&mut self, len: usize) -> Buf {
        Buf(Rc::from(std::vec![0u8; len]))
    }
    fn option_octets(&self, route: &Option<Route>) -> u32 {
        match route {
            Some(r) => 3 + 4 * r.len as u32 + 1,
            None => 0,
        }
    }
}

/// The engine with the sizes the unit tests use.
pub type Engine = Tcp<Buf, World, 8, 160, 1040, 65536, 1024, 64, 64, 64>;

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
    let mut out = Vec::from(part_bytes(&payload.first));
    out.extend_from_slice(part_bytes(&payload.second));
    out
}

/// A peer segment with no options.
pub fn segment(seq: u32, ack: u32, bits: u8, window: u16, payload: &[u8]) -> Segment<Buf> {
    Segment {
        seq,
        ack,
        flags: bits,
        window,
        urgent: 0,
        options: Options::absent(),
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
pub fn arrival(segment: Segment<Buf>, more: bool) -> Arrival<Buf> {
    Arrival {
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
    pub now: u64,
    pub notices: Vec<Notice<Buf>>,
    pub other: Vec<IpOutput<Buf>>,
}

impl Host {
    pub fn new(config: Config, iss: u32) -> Self {
        Host {
            tcp: Box::new(Engine::new(config, World { iss }).expect("valid configuration")),
            now: 0,
            notices: Vec::new(),
            other: Vec::new(),
        }
    }

    /// Gives one command at the clock. Answers whether the engine took it.
    pub fn command(&mut self, command: Command<Buf>) -> bool {
        let mut feed = Feed(VecDeque::from([Down(command)]));
        SM::<Down<Command<Buf>>>::step(&mut *self.tcp, Time(self.now), &mut feed);
        self.drain_notices();
        feed.0.is_empty()
    }

    /// Gives one input from IP at the clock. Answers whether the engine
    /// took it.
    pub fn below(&mut self, below: Below<Buf>) -> bool {
        let mut feed = Feed(VecDeque::from([Up(below)]));
        SM::<Up<Below<Buf>>>::step(&mut *self.tcp, Time(self.now), &mut feed);
        self.drain_notices();
        feed.0.is_empty()
    }

    /// Delivers one peer segment, with no further arrivals behind it.
    pub fn arrive(&mut self, segment: Segment<Buf>) -> bool {
        self.below(Below::Segment(arrival(segment, false)))
    }

    /// Moves the clock by `ms` and runs a step with no input, so due
    /// timers fire.
    pub fn advance(&mut self, ms: u64) {
        self.now += ms;
        let mut feed: Feed<Up<Below<Buf>>> = Feed(VecDeque::new());
        SM::<Up<Below<Buf>>>::step(&mut *self.tcp, Time(self.now), &mut feed);
        self.drain_notices();
    }

    fn drain_notices(&mut self) {
        while let Some(Up(notice)) = Source::<Up<Notice<Buf>>>::next(&mut *self.tcp) {
            self.notices.push(notice);
        }
    }

    /// Takes every request queued for IP. Segments come back in order; the
    /// other requests go to `other`.
    pub fn sent(&mut self) -> Vec<Segment<Buf>> {
        self.outgoing().into_iter().map(|p| p.segment).collect()
    }

    /// Takes outgoing packets including the IP settings requested by TCP.
    pub fn outgoing(&mut self) -> Vec<Outgoing<Buf>> {
        let mut out = Vec::new();
        while let Some(Down(output)) = Source::<Down<IpOutput<Buf>>>::next(&mut *self.tcp) {
            match output {
                IpOutput::Send(packet) => out.push(packet),
                other => self.other.push(other),
            }
        }
        out
    }

    /// Takes the notices told so far.
    pub fn told(&mut self) -> Vec<Notice<Buf>> {
        core::mem::take(&mut self.notices)
    }

    /// The octets delivered in the notices told so far, in order. Leaves
    /// the notices in place.
    pub fn read(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for n in &self.notices {
            if let Notice::Data(o) = n {
                out.extend_from_slice(o.bytes());
            }
        }
        out
    }

    /// Whether some notice told so far passes `test`.
    pub fn was_told(&self, test: fn(&Notice<Buf>) -> bool) -> bool {
        self.notices.iter().any(test)
    }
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
pub fn active(config: Config, iss: u32, peer_iss: u32, options: Options) -> Connected {
    let mut host = Host::new(config, iss);
    assert!(host.command(Command::ActiveOpen {
        broadcast_remote: false
    }));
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
pub fn passive(config: Config, iss: u32, peer_iss: u32, options: Options) -> Connected {
    let mut host = Host::new(config, iss);
    assert!(host.command(Command::PassiveOpen));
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
