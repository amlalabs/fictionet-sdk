//! Many connections on two hosts that talk through these tests, and a peer
//! the tests play by hand: listeners, SYN floods up to the backlog,
//! ephemeral ports, TIME-WAIT, interleaved segments and closed ports. Only
//! what RFC 9293 requires is checked, never exact bytes the RFCs leave
//! open.

use std::boxed::Box;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec::Vec;

use crate::{
    Arrival, Options, Payload, Report, Route, Segment, State, ToIp as Request, ToUser,
    UserCall as Call, flags,
};
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Piece, SM, Source, Stream, Time};

use super::*;
use index::Hashed;

/// Octets the engine and the test share.
#[derive(Clone)]
struct Buf(Rc<[u8]>);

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

#[derive(Clone)]
struct Heap;

/// The receive and send buffers an open hands over.
type Bytes = Vec<u8>;

impl Memory<Bytes, Vec<u64>> for Heap {
    fn buffers(&mut self) -> (Bytes, Bytes) {
        (std::vec![0; 8192], std::vec![0; 8192])
    }
    fn bitmaps(&mut self) -> (Vec<u64>, Vec<u64>) {
        (std::vec![0; 128], std::vec![0; 129])
    }
}

impl World<Buf> for Heap {
    fn buffer(&mut self, len: usize) -> Buf {
        Buf(Rc::from(std::vec![0u8; len]))
    }
    fn option_octets(&self, _: &Option<Route>) -> u32 {
        0
    }
}

struct Net {
    local: Vec<Address>,
}

impl Ip for Net {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        self.local.iter().any(|a| a.same(address))
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        self.local
            .iter()
            .copied()
            .find(|a| a.is_v4() == remote.is_v4())
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (1480, 1480)
    }
}

type Host = Tcp<Net, Buf, Bytes, Vec<u64>, 8, 128, Heap, 256, 32, 48, 32, 48>;

const A: Address = Address::V4(0x0a00_0001);
const B: Address = Address::V4(0x0a00_0002);
const C: Address = Address::V4(0x0a00_0003);

fn config() -> Config {
    Config {
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        reset_closed: true,
        recovery: false,
        ttl: 64,
    }
}

fn settings() -> Settings<Heap> {
    Settings {
        config: crate::Config::default(),
        world: Heap,
    }
}

fn host(addresses: &[Address], seed: u8) -> Box<Host> {
    let mut entropy = Stream::new([seed; 32]);
    let net = Net {
        local: addresses.to_vec(),
    };
    Box::new(Host::new(config(), net, settings(), &mut entropy).expect("valid settings"))
}

/// Runs `test` on a thread with room for the hosts' tables.
fn big(test: fn()) {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(test)
        .expect("thread")
        .join()
        .expect("test passed");
}

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

fn command(h: &mut Host, now: u64, c: Command<Buf, Bytes>) -> Answer {
    let mut feed = Feed(VecDeque::from([c]));
    let _ = SM::<Command<Buf, Bytes>>::step(h, Time(now), &mut feed);
    assert!(feed.0.is_empty(), "the command was taken");
    Source::<Answer>::next(h).expect("an answer")
}

fn listen(h: &mut Host, address: Option<Address>, port: u16, backlog: u16) -> Binding {
    match command(
        h,
        0,
        Command::Bind {
            address,
            port,
            backlog,
        },
    ) {
        Answer::Bound { result, .. } => result.expect("listening"),
        _ => panic!("not a listen answer"),
    }
}

fn connect(h: &mut Host, now: u64, port: u16, remote: Socket) -> Result<SocketPair, ConnectError> {
    match command(
        h,
        now,
        Command::Connect {
            address: None,
            port,
            remote,
        },
    ) {
        Answer::Connected(result) => result,
        _ => panic!("not a connect answer"),
    }
}

fn call(h: &mut Host, now: u64, pair: SocketPair, call: Call<Buf, Bytes>) -> Result<(), CallError> {
    match command(h, now, Command::Call { pair, call }) {
        Answer::Called { result, .. } => result,
        _ => panic!("not a call answer"),
    }
}

/// A request for IP, with its connection's pair.
struct Sent {
    pair: SocketPair,
    output: Request<Buf>,
}

fn arriving(sent: Sent) -> Option<IpInput<Buf>> {
    match sent.output {
        Request::Segment { segment: out, .. } => Some(IpInput::Segment(Incoming {
            source: sent.pair.local.address,
            destination: sent.pair.remote.address,
            source_port: sent.pair.local.port,
            destination_port: sent.pair.remote.port,
            arrival: Arrival {
                segment: out,
                broadcast_destination: false,
                source_valid: true,
                more: false,
                ce: false,
                return_route: None,
            },
        })),
        _ => None,
    }
}

fn sent(h: &mut Host) -> Vec<Sent> {
    let mut out = Vec::new();
    while let Some(IpOutput::Send { pair, request, .. }) = Source::<IpOutput<Buf>>::next(h) {
        out.push(Sent {
            pair,
            output: request,
        });
    }
    out
}

/// Everything the connection on `pair` has for its application, in order.
fn read_all(h: &mut Host, pair: &SocketPair) -> Vec<ToUser<Bytes>> {
    let mut out = Vec::new();
    while let Some(n) = h.read(pair) {
        out.push(n);
    }
    out
}

/// The text ready on the connection on `pair`, read where it lies and
/// consumed at `now`, after its notices are read.
fn data(h: &mut Host, now: u64, pair: &SocketPair) -> Vec<u8> {
    let _ = read_all(h, pair);
    let (first, second) = h.readable(pair);
    let mut out = first.to_vec();
    out.extend_from_slice(second);
    if !out.is_empty() {
        assert_eq!(call(h, now, *pair, Call::Receive(out.len() as u64)), Ok(()));
    }
    out
}

fn deliver(h: &mut Host, now: u64, inputs: Vec<IpInput<Buf>>) {
    let mut feed = Feed(VecDeque::from(inputs));
    let _ = SM::<IpInput<Buf>>::step(h, Time(now), &mut feed);
    assert!(feed.0.is_empty());
}

/// Moves segments both ways until neither host sends.
fn exchange(a: &mut Host, b: &mut Host, now: u64) {
    for _ in 0..1000 {
        let from_a: Vec<_> = sent(a).into_iter().filter_map(arriving).collect();
        let from_b: Vec<_> = sent(b).into_iter().filter_map(arriving).collect();
        if from_a.is_empty() & from_b.is_empty() {
            return;
        }
        deliver(b, now, from_a);
        deliver(a, now, from_b);
    }
    panic!("the hosts never settled");
}

fn octets(bytes: &[u8]) -> Octets<Buf> {
    Octets::new(Buf(Rc::from(bytes)))
}

fn peer(seq: u32, ack: Option<u32>, bits: u8, payload: &[u8]) -> Segment<Buf> {
    Segment {
        seq,
        ack: ack.unwrap_or(0),
        flags: bits | if ack.is_some() { flags::ACK } else { 0 },
        window: 65535,
        urgent: 0,
        options: Options::absent(),
        payload: if payload.is_empty() {
            Payload::empty()
        } else {
            Payload::one(Piece::new(Buf(Rc::from(payload))))
        },
    }
}

fn from(source: Address, port: u16, to: Address, to_port: u16, s: Segment<Buf>) -> IpInput<Buf> {
    IpInput::Segment(Incoming {
        source,
        destination: to,
        source_port: port,
        destination_port: to_port,
        arrival: Arrival {
            segment: s,
            broadcast_destination: false,
            source_valid: true,
            more: false,
            ce: false,
            return_route: None,
        },
    })
}

fn mirror(p: &SocketPair) -> SocketPair {
    SocketPair {
        local: p.remote,
        remote: p.local,
    }
}

#[test]
fn many_connections_carry_their_own_bytes() {
    big(|| {
        let mut a = host(&[A], 1);
        let mut b = host(&[B], 2);
        listen(&mut b, None, 80, 64);
        let server = Socket {
            address: B,
            port: 80,
        };
        let mut pairs = Vec::new();
        for _ in 0..50 {
            pairs.push(connect(&mut a, 0, 0, server).expect("a connection"));
        }
        exchange(&mut a, &mut b, 0);
        assert_eq!(a.connections(), 50);
        assert_eq!(b.connections(), 50);
        for p in &pairs {
            assert_eq!(a.state(p), Some(State::Established));
            assert_eq!(b.state(&mirror(p)), Some(State::Established));
            let port = p.local.port;
            assert!((49152..=65535).contains(&port));
        }
        // Ephemeral ports are all different (RFC 6056 section 2.2).
        let mut ports: Vec<u16> = pairs.iter().map(|p| p.local.port).collect();
        ports.sort_unstable();
        ports.dedup();
        assert_eq!(ports.len(), 50);
        // Each connection writes its own text, interleaved on the wire.
        for (i, p) in pairs.iter().enumerate() {
            let text = std::format!("connection {i} says hello");
            assert_eq!(
                call(
                    &mut a,
                    1,
                    *p,
                    Call::Send {
                        data: octets(text.as_bytes()),
                        urgent: false,
                        push: true,
                    }
                ),
                Ok(())
            );
        }
        exchange(&mut a, &mut b, 1);
        for (i, p) in pairs.iter().enumerate() {
            let text = std::format!("connection {i} says hello");
            assert_eq!(data(&mut b, 1, &mirror(p)), text.as_bytes());
        }
    });
}

#[test]
fn listeners_on_several_ports_and_addresses() {
    big(|| {
        let mut b = host(&[B, C], 3);
        listen(&mut b, Some(B), 80, 4);
        listen(&mut b, None, 81, 4);
        listen(&mut b, Some(C), 80, 4);
        // A wildcard on 80 overlaps both specific ones.
        assert_eq!(
            command(
                &mut b,
                0,
                Command::Bind {
                    address: None,
                    port: 80,
                    backlog: 4,
                }
            ),
            Answer::Bound {
                address: None,
                port: 80,
                result: Err(BindError::InUse),
            }
            .clone_listen()
        );
        let inputs = std::vec![
            from(A, 1000, B, 80, peer(100, None, flags::SYN, &[])),
            from(A, 1001, C, 80, peer(200, None, flags::SYN, &[])),
            from(A, 1002, B, 81, peer(300, None, flags::SYN, &[])),
            from(A, 1003, C, 81, peer(400, None, flags::SYN, &[])),
        ];
        deliver(&mut b, 0, inputs);
        assert_eq!(b.connections(), 4);
        // Each SYN gets its SYN-ACK from the socket it was sent to; other
        // requests (path discovery) may go along.
        let out = sent(&mut b);
        let mut answered = Vec::new();
        for s in &out {
            if let Request::Segment { segment: o, .. } = &s.output {
                assert_eq!(o.flags & (flags::SYN | flags::ACK), flags::SYN | flags::ACK);
                answered.push((
                    s.pair.local.address.same(&B),
                    s.pair.local.port,
                    s.pair.remote.port,
                ));
            }
        }
        answered.sort_unstable();
        assert_eq!(
            answered,
            std::vec![
                (false, 80, 1001),
                (false, 81, 1003),
                (true, 80, 1000),
                (true, 81, 1002)
            ]
        );
    });
}

impl Answer {
    /// A copy, for comparing listen answers.
    fn clone_listen(self) -> ListenAnswer {
        match self {
            Self::Bound {
                address,
                port,
                result,
            } => ListenAnswer(address.map(|a| a.same(&B)), port, result),
            _ => ListenAnswer(None, 0, Err(BindError::NoRoom)),
        }
    }
}

#[derive(Debug, PartialEq)]
struct ListenAnswer(Option<bool>, u16, Result<Binding, BindError>);

impl PartialEq<ListenAnswer> for Answer {
    fn eq(&self, other: &ListenAnswer) -> bool {
        (*self).clone_listen() == *other
    }
}

#[test]
fn syn_flood_fills_the_backlog_then_gets_resets() {
    big(|| {
        let mut b = host(&[B], 4);
        listen(&mut b, None, 80, 8);
        let mut inputs = Vec::new();
        for i in 0..12u16 {
            inputs.push(from(
                A,
                2000 + i,
                B,
                80,
                peer(1000 * u32::from(i), None, flags::SYN, &[]),
            ));
        }
        // IP takes what the host sends after each segment, so each reset
        // finds its slot free.
        let mut out = Vec::new();
        for input in inputs {
            deliver(&mut b, 0, std::vec![input]);
            out.extend(sent(&mut b));
        }
        assert_eq!(b.connections(), 8);
        let syn_acks = out
            .iter()
            .filter(|s| matches!(&s.output, Request::Segment { segment: o, .. } if o.flags & flags::SYN != 0))
            .count();
        assert_eq!(syn_acks, 8);
        // Past the backlog, a SYN is answered as no listener is: a reset
        // acknowledging it.
        let resets: Vec<_> = out
            .iter()
            .filter_map(|s| match &s.output {
                Request::Segment { segment: o, .. } if o.flags & flags::RST != 0 => {
                    Some((s.pair.remote.port, o.ack))
                }
                _ => None,
            })
            .collect();
        assert_eq!(
            resets,
            std::vec![(2008, 8001), (2009, 9001), (2010, 10001), (2011, 11001)]
        );
        assert_eq!(b.drops(DropReason::ReportWaiting), 0);
    });
}

#[test]
fn backlog_returns_once_the_handshake_completes() {
    big(|| {
        let mut a = host(&[A], 5);
        let mut b = host(&[B], 6);
        listen(&mut b, None, 80, 1);
        let server = Socket {
            address: B,
            port: 80,
        };
        let first = connect(&mut a, 0, 0, server).expect("first");
        exchange(&mut a, &mut b, 0);
        let second = connect(&mut a, 0, 0, server).expect("second");
        exchange(&mut a, &mut b, 0);
        assert_eq!(b.state(&mirror(&first)), Some(State::Established));
        assert_eq!(b.state(&mirror(&second)), Some(State::Established));
    });
}

#[test]
fn closed_port_answers_with_reset() {
    big(|| {
        let mut b = host(&[B], 7);
        // No ACK: <SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>.
        deliver(
            &mut b,
            0,
            std::vec![from(A, 3000, B, 99, peer(500, None, flags::SYN, &[]))],
        );
        let out = sent(&mut b);
        assert_eq!(out.len(), 1);
        let Request::Segment { segment: o, .. } = &out[0].output else {
            panic!("a reset")
        };
        assert!(o.flags & flags::RST != 0);
        assert_eq!(o.ack, 501);
        assert_eq!(out[0].pair.remote.port, 3000);
        // With ACK: <SEQ=SEG.ACK><CTL=RST>.
        deliver(
            &mut b,
            0,
            std::vec![from(A, 3000, B, 99, peer(7, Some(4242), 0, b"x"))],
        );
        let out = sent(&mut b);
        let Request::Segment { segment: o, .. } = &out[0].output else {
            panic!("a reset")
        };
        assert_eq!(o.seq, 4242);
        assert_eq!(o.flags & flags::ACK, 0);
        // A reset is never answered.
        deliver(
            &mut b,
            0,
            std::vec![from(A, 3000, B, 99, peer(7, None, flags::RST, &[]))],
        );
        assert!(sent(&mut b).is_empty());
        assert_eq!(b.connections(), 0);
    });
}

#[test]
fn a_listener_ignores_resets_and_resets_acks() {
    big(|| {
        let mut b = host(&[B], 8);
        listen(&mut b, None, 80, 4);
        deliver(
            &mut b,
            0,
            std::vec![from(A, 3000, B, 80, peer(7, None, flags::RST, &[]))],
        );
        assert!(sent(&mut b).is_empty());
        deliver(
            &mut b,
            0,
            std::vec![from(A, 3000, B, 80, peer(7, Some(99), 0, &[]))],
        );
        let out = sent(&mut b);
        assert_eq!(out.len(), 1);
        assert_eq!(b.connections(), 0);
    });
}

#[test]
fn time_wait_holds_the_pair_then_frees_it() {
    big(|| {
        let mut a = host(&[A], 9);
        let mut b = host(&[B], 10);
        listen(&mut b, None, 80, 4);
        let server = Socket {
            address: B,
            port: 80,
        };
        let pair = connect(&mut a, 0, 50000, server).expect("connection");
        exchange(&mut a, &mut b, 0);
        assert_eq!(call(&mut a, 1, pair, Call::Close), Ok(()));
        exchange(&mut a, &mut b, 1);
        assert_eq!(call(&mut b, 2, mirror(&pair), Call::Close), Ok(()));
        exchange(&mut a, &mut b, 2);
        assert_eq!(a.state(&pair), Some(State::TimeWait));
        assert!(
            read_all(&mut b, &mirror(&pair))
                .iter()
                .any(|n| matches!(n, ToUser::Report(Report::ClosedNormally)))
        );
        assert_eq!(b.connections(), 0);
        // The pair is taken while it waits.
        assert_eq!(
            connect(&mut a, 3, 50000, server),
            Err(ConnectError::Bind(BindError::InUse))
        );
        // After 2 MSL the connection closes and the port can be used again.
        deliver(&mut a, 300_000, Vec::new());
        assert!(
            read_all(&mut a, &pair)
                .iter()
                .any(|n| matches!(n, ToUser::Report(Report::ClosedNormally)))
        );
        assert_eq!(a.state(&pair), None);
        let again = connect(&mut a, 300_001, 50000, server).expect("the port again");
        exchange(&mut a, &mut b, 300_001);
        assert_eq!(a.state(&again), Some(State::Established));
    });
}

#[test]
fn calls_on_unknown_connections_are_answered() {
    big(|| {
        let mut a = host(&[A], 11);
        let pair = SocketPair {
            local: Socket {
                address: A,
                port: 1,
            },
            remote: Socket {
                address: B,
                port: 2,
            },
        };
        assert_eq!(
            call(&mut a, 0, pair, Call::Close),
            Err(CallError::Nonexistent)
        );
        assert_eq!(
            connect(
                &mut a,
                0,
                0,
                Socket {
                    address: Address::V4(0xe000_0001),
                    port: 80,
                }
            ),
            Err(ConnectError::BadRemote)
        );
    });
}

fn churn_pair(i: u32) -> SocketPair {
    SocketPair {
        local: Socket {
            address: A,
            port: 80,
        },
        remote: Socket {
            address: Address::V4(i),
            port: (i % 7) as u16,
        },
    }
}

/// Inserts and removes pairs at random, checking every live pair is found
/// at its row and every removed one is gone, as a map would.
fn churn<const H: usize>(mut index: Hashed<H>, rows: usize) {
    let mut live: Vec<(u32, usize)> = Vec::new();
    let mut seed: u64 = 1;
    for step in 0..20_000u32 {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let remove = (seed >> 33).is_multiple_of(3) && !live.is_empty() || live.len() == rows;
        if remove {
            let k = (seed >> 40) as usize % live.len();
            let (i, _) = live.swap_remove(k);
            index.remove(&churn_pair(i));
            assert_eq!(index.find(&churn_pair(i)), None);
        } else {
            let row = step as usize % 1000;
            assert!(index.insert(&churn_pair(step), row));
            live.push((step, row));
        }
        for (i, row) in &live {
            assert_eq!(index.find(&churn_pair(*i)), Some(*row));
        }
    }
}

#[test]
fn hashed_index_is_a_map() {
    churn(Hashed::<128>::empty(64, 7, 9).expect("fits"), 64);
}

#[test]
fn hashed_index_refuses_too_few_slots() {
    assert!(Hashed::<128>::empty(65, 7, 9).is_none());
    assert!(Hashed::<96>::empty(8, 7, 9).is_none());
}

#[test]
fn advice_goes_to_ip_as_udp_s_does() {
    big(|| {
        let mut a = host(&[A], 12);
        let advice = Advice {
            positive: false,
            local_address: A,
            remote: B,
            tos: 0,
        };
        assert!(matches!(
            command(&mut a, 0, Command::Advise(advice)),
            Answer::Advised(x) if x == advice
        ));
        assert!(matches!(
            Source::<IpOutput<Buf>>::next(&mut *a),
            Some(IpOutput::Advise(x)) if x == advice
        ));
        assert!(Source::<IpOutput<Buf>>::next(&mut *a).is_none());
    });
}

fn recovering(addresses: &[Address], seed: u8) -> Box<Host> {
    let mut entropy = Stream::new([seed; 32]);
    let net = Net {
        local: addresses.to_vec(),
    };
    let config = Config {
        recovery: true,
        ..config()
    };
    Box::new(Host::new(config, net, settings(), &mut entropy).expect("valid settings"))
}

#[test]
fn quiet_time_holds_resets_and_opens_until_one_msl() {
    big(|| {
        let mut b = recovering(&[B], 13);
        let syn = || from(A, 3000, B, 99, peer(500, None, flags::SYN, &[]));
        deliver(&mut b, 119_999, std::vec![syn()]);
        assert!(sent(&mut b).is_empty());
        deliver(&mut b, 120_000, std::vec![syn()]);
        let out = sent(&mut b);
        assert_eq!(out.len(), 1);
        let Request::Segment { segment: o, .. } = &out[0].output else {
            panic!("a reset")
        };
        assert!(o.flags & flags::RST != 0);
        assert_eq!(o.ack, 501);

        let mut a = recovering(&[A], 14);
        let server = Socket {
            address: B,
            port: 80,
        };
        assert_eq!(
            connect(&mut a, 119_999, 0, server),
            Err(ConnectError::Resources)
        );
        assert_eq!(a.connections(), 0);
        assert!(sent(&mut a).is_empty());
        assert!(connect(&mut a, 120_000, 0, server).is_ok());
        assert_eq!(a.connections(), 1);
        assert!(!sent(&mut a).is_empty());
    });
}

#[test]
fn recover_forgets_everything_and_keeps_quiet() {
    big(|| {
        let mut a = host(&[A], 15);
        let mut b = host(&[B], 16);
        listen(&mut b, None, 80, 4);
        let server = Socket {
            address: B,
            port: 80,
        };
        let pair = connect(&mut a, 0, 0, server).expect("a connection");
        exchange(&mut a, &mut b, 0);
        assert_eq!(b.connections(), 1);
        let mut one = One(Some(Command::Recover));
        let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(10), &mut one);
        assert_eq!(b.connections(), 0);
        assert!(sent(&mut b).is_empty());
        // Quiet until 10 + 120000: the old peer's segment gets nothing.
        deliver(
            &mut b,
            120_009,
            std::vec![from(A, pair.local.port, B, 80, peer(1, Some(1), 0, b"x"))],
        );
        assert!(sent(&mut b).is_empty());
        // After it, the listener is gone too: the port is closed.
        deliver(
            &mut b,
            120_010,
            std::vec![from(A, pair.local.port, B, 80, peer(1, Some(1), 0, b"x"))],
        );
        assert_eq!(sent(&mut b).len(), 1);
    });
}

/// The SYN-ACK the host sent to remote port `port`: its sequence number.
fn syn_ack_seq(out: &[Sent], port: u16) -> u32 {
    out.iter()
        .find_map(|s| match &s.output {
            Request::Segment { segment: o, .. }
                if s.pair.remote.port == port && o.flags & flags::SYN != 0 =>
            {
                Some(o.seq)
            }
            _ => None,
        })
        .expect("a SYN-ACK")
}

#[test]
fn an_old_child_never_frees_a_new_listener_s_backlog() {
    big(|| {
        let mut b = host(&[B], 17);
        let first = listen(&mut b, None, 80, 1);
        deliver(
            &mut b,
            0,
            std::vec![from(A, 1000, B, 80, peer(100, None, flags::SYN, &[]))],
        );
        let iss = syn_ack_seq(&sent(&mut b), 1000);
        let mut one = One(Some(Command::Unbind(first)));
        let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(0), &mut one);
        listen(&mut b, None, 80, 1);
        deliver(
            &mut b,
            0,
            std::vec![from(A, 1001, B, 80, peer(200, None, flags::SYN, &[]))],
        );
        let _ = sent(&mut b);
        // The old child was reset when its listener was unbound; its ACK
        // finds no connection.
        deliver(
            &mut b,
            1,
            std::vec![from(
                A,
                1000,
                B,
                80,
                peer(101, Some(iss.wrapping_add(1)), 0, &[])
            )],
        );
        let _ = sent(&mut b);
        // The new listener's one slot is still taken: a third SYN is refused.
        deliver(
            &mut b,
            2,
            std::vec![from(A, 1002, B, 80, peer(300, None, flags::SYN, &[]))],
        );
        let out = sent(&mut b);
        assert!(out.iter().all(|s| matches!(&s.output,
            Request::Segment { segment: o, .. } if o.flags & flags::RST != 0)));
        assert_eq!(out.len(), 1);
    });
}

#[test]
fn a_call_without_room_stays_with_the_host_until_taken() {
    big(|| {
        let mut a = host(&[A], 18);
        let mut b = host(&[B], 19);
        listen(&mut b, None, 80, 4);
        let server = Socket {
            address: B,
            port: 80,
        };
        let pair = connect(&mut a, 0, 0, server).expect("a connection");
        exchange(&mut a, &mut b, 0);
        let theirs = mirror(&pair);
        let _ = read_all(&mut b, &theirs);
        // The server's application asks for its status, reading none of
        // the answers, until a call finds its queue of notices full: that
        // call is held, not answered.
        let mut held = false;
        for now in 1..200u64 {
            let mut one = One(Some(Command::Call {
                pair: theirs,
                call: Call::Status,
            }));
            let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(now), &mut one);
            assert!(one.0.is_none(), "the host took the command");
            if Source::<Answer>::next(&mut *b).is_none() {
                held = true;
                break;
            }
        }
        assert!(held, "the queue of notices filled");
        // Reading one notice makes room for the held call alone.
        assert!(b.read(&theirs).is_some());
        let mut none: One<Command<Buf, Bytes>> = One(None);
        let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(49), &mut none);
        assert!(matches!(
            Source::<Answer>::next(&mut *b),
            Some(Answer::Called { result: Ok(()), .. })
        ));
        let mut one = One(Some(Command::Call {
            pair: theirs,
            call: Call::Send {
                data: octets(b"kept"),
                urgent: false,
                push: true,
            },
        }));
        let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(50), &mut one);
        assert!(one.0.is_none(), "the host took the command");
        assert!(
            Source::<Answer>::next(&mut *b).is_none(),
            "held, not answered"
        );
        // Reading makes room; the next step gives the call to the connection.
        let _ = read_all(&mut b, &theirs);
        let mut none: One<Command<Buf, Bytes>> = One(None);
        let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(51), &mut none);
        assert!(matches!(
            Source::<Answer>::next(&mut *b),
            Some(Answer::Called { result: Ok(()), .. })
        ));
        exchange(&mut a, &mut b, 52);
        assert!(data(&mut a, 52, &pair).ends_with(b"kept"));
    });
}

type Small = Tcp<Net, Buf, Bytes, Vec<u64>, 8, 2, Heap, 4, 32, 48, 32, 48>;

#[test]
fn a_syn_without_a_free_row_is_dropped_not_reset() {
    big(|| {
        let mut entropy = Stream::new([20; 32]);
        let net = Net {
            local: std::vec![B],
        };
        let mut b: Box<Small> =
            Box::new(Small::new(config(), net, settings(), &mut entropy).expect("valid"));
        let mut one = One(Some(Command::Bind {
            address: None,
            port: 80,
            backlog: 8,
        }));
        let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(0), &mut one);
        assert!(matches!(
            Source::<Answer>::next(&mut *b),
            Some(Answer::Bound { result: Ok(_), .. })
        ));
        for k in 0..3u16 {
            let mut feed = Feed(VecDeque::from([from(
                A,
                4000 + k,
                B,
                80,
                peer(10 * u32::from(k), None, flags::SYN, &[]),
            )]));
            let _ = SM::<IpInput<Buf>>::step(&mut *b, Time(0), &mut feed);
        }
        assert_eq!(b.connections(), 2);
        let mut resets = 0;
        let mut syn_acks = 0;
        while let Some(IpOutput::Send { request, .. }) = Source::<IpOutput<Buf>>::next(&mut *b) {
            if let Request::Segment { segment: o, .. } = request {
                if o.flags & flags::RST != 0 {
                    resets += 1;
                }
                if o.flags & flags::SYN != 0 {
                    syn_acks += 1;
                }
            }
        }
        assert_eq!((syn_acks, resets), (2, 0));
        assert_eq!(b.drops(DropReason::Full), 1);
    });
}

fn pair_to(remote: Address, port: u16) -> SocketPair {
    SocketPair {
        local: Socket {
            address: B,
            port: 80,
        },
        remote: Socket {
            address: remote,
            port,
        },
    }
}

/// Owner's "option 1" (T0 03:41): unbinding a listener resets each
/// connection it made that is still in SYN-RECEIVED; a connection past
/// SYN-RECEIVED keeps running, and the endpoint takes no new SYN.
#[test]
fn unbind_resets_the_children_still_in_syn_received() {
    big(|| {
        let mut b = host(&[B], 21);
        let listener = listen(&mut b, None, 80, 4);
        deliver(
            &mut b,
            0,
            std::vec![from(A, 1000, B, 80, peer(100, None, flags::SYN, &[]))],
        );
        let iss = syn_ack_seq(&sent(&mut b), 1000);
        deliver(
            &mut b,
            1,
            std::vec![
                from(A, 1000, B, 80, peer(101, Some(iss.wrapping_add(1)), 0, &[])),
                from(A, 1001, B, 80, peer(200, None, flags::SYN, &[])),
            ],
        );
        let _ = sent(&mut b);
        assert_eq!(b.state(&pair_to(A, 1000)), Some(State::Established));
        assert_eq!(b.state(&pair_to(A, 1001)), Some(State::SynReceived));
        let mut one = One(Some(Command::Unbind(listener)));
        let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(2), &mut one);
        let resets: Vec<_> = sent(&mut b)
            .into_iter()
            .filter(|s| matches!(&s.output, Request::Segment { segment: o, .. } if o.flags & flags::RST != 0))
            .map(|s| s.pair.remote.port)
            .collect();
        assert_eq!(resets, std::vec![1001], "only the embryonic child is reset");
        assert_eq!(b.state(&pair_to(A, 1000)), Some(State::Established));
        assert_ne!(b.state(&pair_to(A, 1001)), Some(State::SynReceived));
        deliver(
            &mut b,
            3,
            std::vec![from(A, 1002, B, 80, peer(300, None, flags::SYN, &[]))],
        );
        assert_eq!(
            b.state(&pair_to(A, 1002)),
            None,
            "the endpoint listens no more"
        );
    });
}

/// T0 03:41 (A): a child keeps its listener for life; the backlog slot
/// it held is given back once, when it leaves SYN-RECEIVED.
#[test]
fn a_child_gives_its_backlog_slot_back_once() {
    big(|| {
        let mut b = host(&[B], 22);
        listen(&mut b, None, 80, 1);
        deliver(
            &mut b,
            0,
            std::vec![from(A, 1000, B, 80, peer(100, None, flags::SYN, &[]))],
        );
        let iss = syn_ack_seq(&sent(&mut b), 1000);
        deliver(
            &mut b,
            1,
            std::vec![from(
                A,
                1000,
                B,
                80,
                peer(101, Some(iss.wrapping_add(1)), 0, &[])
            )],
        );
        let _ = sent(&mut b);
        // The slot is free: one more child is made, and only one.
        deliver(
            &mut b,
            2,
            std::vec![
                from(A, 1001, B, 80, peer(200, None, flags::SYN, &[])),
                from(A, 1002, B, 80, peer(300, None, flags::SYN, &[])),
            ],
        );
        let _ = sent(&mut b);
        assert_eq!(b.state(&pair_to(A, 1001)), Some(State::SynReceived));
        assert_eq!(b.state(&pair_to(A, 1002)), None);
        // The established child moves on; its old slot is not given twice.
        assert_eq!(
            call(&mut b, 3, pair_to(A, 1000), Call::Abort),
            Ok(()),
            "the established child is aborted"
        );
        let _ = sent(&mut b);
        deliver(
            &mut b,
            4,
            std::vec![from(A, 1003, B, 80, peer(400, None, flags::SYN, &[]))],
        );
        assert_eq!(
            b.state(&pair_to(A, 1003)),
            None,
            "the one slot is still taken"
        );
    });
}

/// T0 03:41 (C): the host keeps one clock, the latest step time; a step
/// given an earlier time runs at it, so a new connection never starts
/// behind the host.
#[test]
fn the_host_clock_never_moves_back() {
    big(|| {
        let mut b = host(&[B], 23);
        listen(&mut b, None, 80, 4);
        let mut none: Feed<IpInput<Buf>> = Feed(VecDeque::new());
        let _ = SM::<IpInput<Buf>>::step(&mut *b, Time(50_000), &mut none);
        deliver(
            &mut b,
            0,
            std::vec![from(A, 1000, B, 80, peer(100, None, flags::SYN, &[]))],
        );
        let _ = sent(&mut b);
        let wake = Wake::wake(&*b).expect("the SYN-ACK's retransmission");
        assert!(
            wake.0 > 50_000,
            "the child started at the host's clock: {wake:?}"
        );
    });
}

/// T0 03:46, M3 (RFC 1191 section 6.2, RFC 8201 section 5.2): a path MTU
/// reaches every live connection on the path, and, for an IPv4 cache
/// entry, only those whose diffserv is the entry's. A connection that
/// heard it has the path's MTU.
#[test]
fn a_path_mtu_reaches_every_connection_on_the_path() {
    big(|| {
        let mut b = host(&[B], 24);
        listen(&mut b, None, 80, 8);
        deliver(
            &mut b,
            0,
            std::vec![
                from(A, 1000, B, 80, peer(100, None, flags::SYN, &[])),
                from(A, 1001, B, 80, peer(200, None, flags::SYN, &[])),
                from(C, 1002, B, 80, peer(300, None, flags::SYN, &[])),
            ],
        );
        let _ = sent(&mut b);
        for pair in [pair_to(A, 1000), pair_to(A, 1001), pair_to(C, 1002)] {
            let _ = read_all(&mut b, &pair);
        }
        let invalid = |b: &mut Host, pair: SocketPair| {
            let heard = match b.find(&pair) {
                Some(at) => match b.connections.get(at) {
                    Some(row) => row.engine.tcb.path_mtu == 576,
                    None => false,
                },
                None => false,
            };
            if heard {
                if let Some(at) = b.find(&pair) {
                    if let Some(row) = b.connections.get_mut(at) {
                        row.engine.tcb.path_mtu = 1500;
                    }
                }
            }
            heard
        };
        let path = |dscp| IpInput::PathMtu {
            source: B,
            destination: A,
            dscp,
            mtu: 576,
        };
        deliver(&mut b, 1, std::vec![path(Some(8))]);
        assert!(!invalid(&mut b, pair_to(A, 1000)), "another DSCP's entry");
        assert_eq!(b.drops(DropReason::NoConnection), 1);
        deliver(&mut b, 2, std::vec![path(Some(0))]);
        assert!(invalid(&mut b, pair_to(A, 1000)));
        assert!(invalid(&mut b, pair_to(A, 1001)));
        assert!(!invalid(&mut b, pair_to(C, 1002)), "another path");
        deliver(&mut b, 3, std::vec![path(None)]);
        assert!(invalid(&mut b, pair_to(A, 1000)));
        assert!(invalid(&mut b, pair_to(A, 1001)));
        assert_eq!(b.drops(DropReason::NoConnection), 1);
    });
}

/// T0 04:35 and M7: a request leaves the host with its connection's
/// current DSCP and the receiver's permission, 40 octets plus the MSS its
/// SYN offered (RFC 1191 section 3.1), 576 when it offered none.
#[test]
fn a_request_leaves_with_its_dscp_and_the_receiver_s_permission() {
    big(|| {
        let mut b = host(&[B], 25);
        listen(&mut b, None, 80, 4);
        let mut offered = peer(100, None, flags::SYN, &[]);
        offered.options.mss = Some(1000);
        deliver(
            &mut b,
            0,
            std::vec![
                from(A, 1000, B, 80, offered),
                from(A, 1001, B, 80, peer(200, None, flags::SYN, &[])),
            ],
        );
        let leaving = |b: &mut Host| {
            let mut out = Vec::new();
            while let Some(IpOutput::Send {
                pair,
                diffserv,
                receiver_limit,
                ..
            }) = Source::<IpOutput<Buf>>::next(b)
            {
                out.push((pair.remote.port, diffserv, receiver_limit));
            }
            out.sort();
            out.dedup();
            out
        };
        assert_eq!(leaving(&mut b), std::vec![(1000, 0, 1040), (1001, 0, 576)]);
        assert_eq!(
            call(&mut b, 1, pair_to(A, 1000), Call::SetDiffserv(10)),
            Ok(())
        );
        // The SYN-ACK's retransmission leaves with the new DSCP.
        let mut none: Feed<IpInput<Buf>> = Feed(VecDeque::new());
        let _ = SM::<IpInput<Buf>>::step(&mut *b, Time(60_000), &mut none);
        let out = leaving(&mut b);
        assert!(out.contains(&(1000, 10, 1040)), "{out:?}");
        assert!(out.contains(&(1001, 0, 576)), "{out:?}");
    });
}

const B6: Address = Address::V6(0x2001_0db8_0000_0000_0000_0000_0000_0002);
const A6: Address = Address::V6(0x2001_0db8_0000_0000_0000_0000_0000_0001);

/// RFC 8200 section 5: an IPv6 receiver's permission is the IPv6 and TCP
/// headers (60 octets) plus the MSS its SYN offered, 1280 when it offered
/// none, and the same 1280 goes with a closed port's reset.
#[test]
fn an_ipv6_request_leaves_with_the_ipv6_receiver_s_permission() {
    big(|| {
        let mut b = host(&[B6], 27);
        listen(&mut b, None, 80, 4);
        let mut offered = peer(100, None, flags::SYN, &[]);
        offered.options.mss = Some(1000);
        deliver(
            &mut b,
            0,
            std::vec![
                from(A6, 1000, B6, 80, offered),
                from(A6, 1001, B6, 80, peer(200, None, flags::SYN, &[])),
                from(A6, 1002, B6, 81, peer(300, None, flags::SYN, &[])),
            ],
        );
        let mut out = Vec::new();
        while let Some(IpOutput::Send {
            pair,
            receiver_limit,
            ..
        }) = Source::<IpOutput<Buf>>::next(&mut *b)
        {
            out.push((pair.remote.port, receiver_limit));
        }
        out.sort();
        out.dedup();
        assert_eq!(out, std::vec![(1000, 1060), (1001, 1280), (1002, 1280)]);
    });
}

/// A connection made by hand from remote port `port` to the listener on
/// port 80, through to ESTABLISHED: its ISS.
fn established(b: &mut Host, port: u16, now: u64) -> u32 {
    deliver(
        b,
        now,
        std::vec![from(A, port, B, 80, peer(100, None, flags::SYN, &[]))],
    );
    let iss = syn_ack_seq(&sent(b), port);
    deliver(
        b,
        now,
        std::vec![from(
            A,
            port,
            B,
            80,
            peer(101, Some(iss.wrapping_add(1)), 0, &[])
        )],
    );
    let _ = read_all(b, &pair_to(A, port));
    assert_eq!(b.state(&pair_to(A, port)), Some(State::Established));
    iss
}

/// OPEN, a SYN request and a recovery are the host's own commands, never
/// calls on a connection (`TcpSpec.commandEvent`).
#[test]
fn open_and_recovery_are_not_calls_on_a_connection() {
    big(|| {
        let mut b = host(&[B], 28);
        listen(&mut b, None, 80, 4);
        let _ = established(&mut b, 1000, 0);
        let pair = pair_to(A, 1000);
        for c in [
            Call::OpenActive {
                local_address: None,
                remote_broadcast: false,
                route: None,
                receive: Vec::new(),
                send: Vec::new(),
            },
            Call::OpenPassive {
                local_address: None,
                receive: Vec::new(),
                send: Vec::new(),
            },
        ] {
            assert_eq!(call(&mut b, 1, pair, c), Err(CallError::NotACall));
        }
        assert_eq!(b.state(&pair), Some(State::Established));
    });
}

/// Fills the send buffer of the connection from remote port `port` (the
/// peer acknowledges nothing): the sequence number after the last octet
/// sent.
fn fill(b: &mut Host, port: u16, iss: u32, now: u64) -> u32 {
    let pair = pair_to(A, port);
    let full = std::vec![1u8; 8192];
    assert_eq!(
        call(
            b,
            now,
            pair,
            Call::Send {
                data: octets(&full),
                urgent: false,
                push: true,
            }
        ),
        Ok(())
    );
    let mut end = 0u32;
    for s in sent(b) {
        if let Request::Segment { segment: o, .. } = &s.output {
            if s.pair.remote.port == port {
                let past = o.seq.wrapping_add(o.payload.len() as u32).wrapping_sub(iss);
                end = end.max(past);
            }
        }
    }
    iss.wrapping_add(end)
}

/// Offers a write of `bytes` on `pair` and answers whether it was answered.
fn offer(b: &mut Host, now: u64, pair: SocketPair, bytes: &[u8]) -> Option<Answer> {
    let mut one = One(Some(Command::Call {
        pair,
        call: Call::Send {
            data: octets(bytes),
            urgent: false,
            push: true,
        },
    }));
    let _ = SM::<Command<Buf, Bytes>>::step(&mut *b, Time(now), &mut one);
    assert!(one.0.is_none(), "the host took the command");
    Source::<Answer>::next(&mut *b)
}

/// F0 07:25 (b), held in the row: a write refused only for send-buffer
/// room waits in its connection's row, unanswered, until an acknowledgment
/// frees the room. Other connections' calls are taken meanwhile; the held
/// connection takes no other call.
#[test]
fn a_write_without_send_buffer_room_waits_in_its_row() {
    big(|| {
        let mut b = host(&[B], 29);
        listen(&mut b, None, 80, 4);
        let iss = established(&mut b, 1000, 0);
        let _ = established(&mut b, 1001, 0);
        let pair = pair_to(A, 1000);
        let end = fill(&mut b, 1000, iss, 1);
        assert!(offer(&mut b, 2, pair, b"more").is_none(), "held");
        assert_eq!(
            call(&mut b, 3, pair_to(A, 1001), Call::SetNagle(false)),
            Ok(()),
            "another connection is not held up"
        );
        assert_eq!(
            call(&mut b, 4, pair, Call::SetNagle(false)),
            Err(CallError::Busy)
        );
        deliver(
            &mut b,
            5,
            std::vec![from(A, 1000, B, 80, peer(101, Some(end), 0, &[]))],
        );
        assert!(matches!(
            Source::<Answer>::next(&mut *b),
            Some(Answer::Called { result: Ok(()), .. })
        ));
    });
}

/// An abort is taken while its connection holds a write, and the held
/// write goes with the connection.
#[test]
fn an_abort_replaces_a_held_write() {
    big(|| {
        let mut b = host(&[B], 30);
        listen(&mut b, None, 80, 4);
        let iss = established(&mut b, 1000, 0);
        let pair = pair_to(A, 1000);
        let _ = fill(&mut b, 1000, iss, 1);
        assert!(offer(&mut b, 2, pair, b"more").is_none(), "held");
        assert_eq!(call(&mut b, 3, pair, Call::Abort), Ok(()));
        assert_ne!(b.state(&pair), Some(State::Established));
    });
}

/// `Tcp::new` refuses connection settings every connection engine
/// would refuse, so the host never stands with no connection it can make.
#[test]
fn the_host_refuses_settings_its_connections_refuse() {
    big(|| {
        let mut entropy = Stream::new([31; 32]);
        let net = Net {
            local: std::vec![B],
        };
        let mut refused = settings();
        refused.config.r1 = 0;
        assert!(Host::new(config(), net, refused, &mut entropy).is_none());
    });
}

/// What one hand-off to IP carried, as a reader sees it.
#[derive(Debug, PartialEq)]
enum Seen {
    Send {
        pair: SocketPair,
        diffserv: u8,
        receiver_limit: u32,
        segment: Option<(u32, u32, u8, Vec<u8>)>,
    },
    Advise(Advice),
}

fn seen_send(pair: SocketPair, request: &Request<Buf>, diffserv: u8, receiver_limit: u32) -> Seen {
    seen_text(
        pair,
        request,
        diffserv,
        receiver_limit,
        (request_bytes(request), &[]),
    )
}

fn request_bytes(request: &Request<Buf>) -> &[u8] {
    match request {
        Request::Segment { segment, .. } => segment.payload.bytes(),
        _ => &[],
    }
}

/// As `seen_send`, with the segment's text as it was read.
fn seen_text(
    pair: SocketPair,
    request: &Request<Buf>,
    diffserv: u8,
    receiver_limit: u32,
    text: (&[u8], &[u8]),
) -> Seen {
    let segment = match request {
        Request::Segment { segment: s, .. } => {
            let mut bytes = text.0.to_vec();
            bytes.extend_from_slice(text.1);
            Some((s.seq, s.ack, s.flags, bytes))
        }
        _ => None,
    };
    Seen::Send {
        pair,
        diffserv,
        receiver_limit,
        segment,
    }
}

/// Everything for IP, pulled by value, with what each pull carried.
fn pulled(h: &mut Host) -> (Vec<Seen>, Vec<Sent>) {
    let mut seen = Vec::new();
    let mut out = Vec::new();
    while let Some(o) = Source::<IpOutput<Buf>>::next(h) {
        match o {
            IpOutput::Send {
                pair,
                request,
                diffserv,
                receiver_limit,
            } => {
                seen.push(seen_send(pair, &request, diffserv, receiver_limit));
                out.push(Sent {
                    pair,
                    output: request,
                });
            }
            IpOutput::Advise(a) => seen.push(Seen::Advise(a)),
        }
    }
    (seen, out)
}

/// Everything for IP, read where it lies and then dropped there; what
/// crosses to the other host is a copy of what was read.
fn in_place(h: &mut Host) -> (Vec<Seen>, Vec<Sent>) {
    let mut seen = Vec::new();
    let mut out = Vec::new();
    while let Some(o) = h.front() {
        match o {
            Front::Send {
                pair,
                request,
                diffserv,
                receiver_limit,
                text,
            } => {
                seen.push(seen_text(pair, request, diffserv, receiver_limit, text));
                // The copy that crosses owns the text read in place.
                let mut output = request.clone();
                if let Request::Segment { segment, .. } = &mut output {
                    if !segment.payload.is_empty() {
                        let mut bytes = text.0.to_vec();
                        bytes.extend_from_slice(text.1);
                        segment.payload = Payload::one(Piece::new(Buf(Rc::from(bytes))));
                    }
                }
                out.push(Sent { pair, output });
            }
            Front::Advise(a) => seen.push(Seen::Advise(a)),
        }
        h.discard();
    }
    (seen, out)
}

/// Two worlds run the same script; one drains its hosts with `next`, the
/// other with `front` and `discard`. Every hand-off is the same, and so is
/// everything after it: the hosts are left alike each time.
#[test]
fn reading_in_place_hands_off_what_a_pull_does() {
    big(|| {
        type Drain = fn(&mut Host) -> (Vec<Seen>, Vec<Sent>);
        let script = |drain: Drain| {
            let mut a = host(&[A], 40);
            let mut b = host(&[B], 41);
            listen(&mut b, None, 80, 16);
            let server = Socket {
                address: B,
                port: 80,
            };
            let mut log = Vec::new();
            let mut pairs = Vec::new();
            for _ in 0..12 {
                pairs.push(connect(&mut a, 0, 0, server).expect("a connection"));
            }
            let advice = Advice {
                positive: false,
                local_address: A,
                remote: B,
                tos: 0,
            };
            let _ = command(&mut a, 0, Command::Advise(advice));
            // A segment to a closed port: the reset takes its turn.
            deliver(
                &mut b,
                0,
                std::vec![from(A, 3000, B, 99, peer(500, None, flags::SYN, &[]))],
            );
            for now in 0..40u64 {
                if now == 3 {
                    for (i, p) in pairs.iter().enumerate() {
                        let text = std::format!("connection {i}");
                        let _ = call(
                            &mut a,
                            now,
                            *p,
                            Call::Send {
                                data: octets(text.as_bytes()),
                                urgent: false,
                                push: true,
                            },
                        );
                    }
                }
                if now == 9 {
                    let _ = call(&mut a, now, pairs[0], Call::Close);
                }
                let (seen_a, from_a) = drain(&mut a);
                let (seen_b, from_b) = drain(&mut b);
                log.push((seen_a, seen_b));
                deliver(
                    &mut b,
                    now,
                    from_a.into_iter().filter_map(arriving).collect(),
                );
                deliver(
                    &mut a,
                    now,
                    from_b.into_iter().filter_map(arriving).collect(),
                );
            }
            let texts: Vec<Vec<u8>> = pairs.iter().map(|p| data(&mut b, 40, &mirror(p))).collect();
            (log, texts)
        };
        let (moved, moved_texts) = script(pulled);
        let (read, read_texts) = script(in_place);
        assert!(moved.iter().any(|(a, b)| !a.is_empty() & !b.is_empty()));
        let advised = |s: &Seen| matches!(s, Seen::Advise(_));
        let reset = |s: &Seen| matches!(s, Seen::Send { segment: Some((_, _, bits, _)), .. } if bits & flags::RST != 0);
        assert!(moved.iter().any(|(a, _)| a.iter().any(advised)));
        assert!(moved.iter().any(|(_, b)| b.iter().any(reset)));
        assert_eq!(moved, read);
        assert_eq!(moved_texts, read_texts);
        assert!(moved_texts.iter().all(|t| !t.is_empty()));
    });
}
