//! What TCP costs through two engines connected back to back. One call is
//! one exchange:
//!
//! - `segment`: the application writes 1460 octets on A; A sends one
//!   segment; B takes it, delivers it and sends an ACK; A takes the ACK.
//! - `stream`: the application writes 14600 octets on A; A sends ten
//!   segments; B takes them as one batch, delivers them and acknowledges
//!   every second one; A takes the ACKs.
//! - `small_writes`: 200 one-octet writes on A with Nagle off, each copied
//!   into the send buffer and sent as it is written; B takes the 200
//!   segments as one batch and A takes the ACK.
//! - `held_runs`: A sends 61 segments of 100 octets. B first takes every
//!   second one, from the second on, so it holds 30 runs of text above a
//!   gap and reports them in SACK blocks (those ACKs are lost on the way);
//!   then it takes the other 31 and delivers all 6100 octets.
//!
//! divan times each call and the shared table gives the counts per call,
//! driver included. A second table gives the engines' own instructions per
//! call, from a separate replay on a fresh pair: there the counter runs only
//! inside the engines' steps and output reads, so the driver's buffers and
//! moves are left out. Its start and stop around each engine call are
//! system calls, so no counter runs in the pair divan times. The replay
//! runs only under `cargo bench`.

use fictionet_engine_tcp::send::Owed;
use std::collections::VecDeque;
use std::rc::Rc;
use std::sync::Mutex;

use divan::Bencher;
use fictionet_bench_support::{Bench, Counter};
use fictionet_core::Address;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Down, SM, Source, Time, Up};
use fictionet_engine_tcp::{
    Arrival, Call, Command, Config, Endpoint, Event, Incoming, IpRequest, IpUp, Memory,
    OpenOptions, PROTOCOL, Parts, Segment, SendParams, Socket, State, TcpConnection, Upward,
};
use fictionet_interface_datagrams as datagrams;

/// A's address and port, and B's.
const A: Socket = Socket {
    address: Address::V4(0x0a00_0001),
    port: 49152,
};
const B: Socket = Socket {
    address: Address::V4(0x0a00_0002),
    port: 80,
};

/// A segment as IP hands it up, from `source` to `destination`.
fn received(source: Address, destination: Address, arrival: Arrival<Mem>) -> IpUp<Mem> {
    IpUp::<Mem>::Upward(Upward::Transport {
        protocol: PROTOCOL,
        d: Incoming::<Mem> {
            options: fictionet_engine_tcp::Options4::NONE,
            source,
            destination,
            arrival,
        },
    })
}

/// The arrival a segment IP hands up carries, if the item is one.
fn arrival_mut(item: &mut IpUp<Mem>) -> Option<&mut Arrival<Mem>> {
    match item {
        datagrams::Up::Upward(Upward::Transport { d, .. }) => Some(&mut d.arrival),
        _ => None,
    }
}

fn main() {
    println!(
        "bytes: engine {}, segment {}, arrival {}, below {}, ip output {}, notice {}",
        size_of::<Engine>(),
        size_of::<Segment<Buf>>(),
        size_of::<Arrival<Mem>>(),
        size_of::<IpUp<Mem>>(),
        size_of::<IpRequest<Mem>>(),
        size_of::<Event<Mem>>(),
    );
    fictionet_bench_support::main();
    let rows = ENGINE_ROWS
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    // `cargo bench` passes `--bench`; `cargo test --benches` runs each
    // benchmark once and counts nothing.
    if rows.is_empty() || !std::env::args().any(|argument| argument == "--bench") {
        return;
    }
    println!();
    println!(
        "Engine instructions per call, driver left out, the counter's own start and stop \
         taken off ({REPLAY} calls on a fresh pair):"
    );
    for row in rows.iter() {
        println!("  {row}");
    }
}

static ENGINE_ROWS: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// The calls the engine-only replay makes.
const REPLAY: u64 = 2000;

/// Whether this run counts: `cargo bench` passes `--bench`.
fn benching() -> bool {
    std::env::args().any(|argument| argument == "--bench")
}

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

impl fictionet_core::pool::Packet for Buf {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if (start > end) | (end > self.0.len()) {
            return None;
        }
        Some(Buf(Rc::from(&self.0[start..end])))
    }
}

/// The packet pool: fresh octets from the heap.
struct Heap;

impl fictionet_core::pool::Packets for Heap {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(Buf(Rc::from(vec![0u8; len])))
    }
}

/// The receive and send buffers an open hands over, and the bitmap words.
type Bytes = Box<[u8]>;
type Words = Box<[u64]>;

/// The engine's memory: boxed bitmaps, and 256 retransmission entries,
/// 128 requests for IP, 64 notices and 128 deferred segments inline.
struct Mem;

impl Memory for Mem {
    type Packet = Buf;
    type Packets = Heap;
    type Buffer = Bytes;
    type Bitmap = Words;
    type Sent = [fictionet_engine_tcp::send::Sent; 256];
    type Ip = [Option<Owed<Self::Packet>>; 128];
    type User = [Option<Event<Mem>>; 64];
    type Deferred = [Option<fictionet_engine_tcp::rules::Raw<Buf>>; 128];
}

type Engine = TcpConnection<Mem>;

/// An engine with bitmaps for 65536 octets received and 66558 sent, whose
/// ISS is `iss` plus the clock.
fn engine(config: Config, iss: u32) -> Box<Engine> {
    let parts = Parts {
        packets: Heap,
        held: vec![0u64; 1024].into_boxed_slice(),
        board: vec![0u64; 1040].into_boxed_slice(),
        sent: [fictionet_engine_tcp::send::Sent::EMPTY; 256],
        ip: core::array::from_fn(|_| None),
        user: core::array::from_fn(|_| None),
        deferred: core::array::from_fn(|_| None),
    };
    let config = Config {
        iss_offset: iss,
        ..config
    };
    Box::new(Engine::new(config, parts).ok().expect("valid"))
}

/// A 65535-octet buffer for an open.
fn buffer() -> Bytes {
    vec![0u8; 65535].into_boxed_slice()
}

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

/// Counts inside the engines alone, when it has a counter: started before
/// each engine call and stopped after it.
struct Meter {
    counter: Option<Counter>,
    toggles: u64,
}

impl Meter {
    /// Counts nothing: the meter of the pair divan times.
    const fn off() -> Self {
        Meter {
            counter: None,
            toggles: 0,
        }
    }

    /// Counts, where a counter can be had: the replay's meter.
    fn counting() -> Self {
        Meter {
            counter: Counter::open(),
            toggles: 0,
        }
    }

    fn engine<R>(&mut self, call: impl FnOnce() -> R) -> R {
        match &self.counter {
            Some(counter) => {
                self.toggles += 1;
                counter.enable();
                let result = call();
                counter.disable();
                result
            }
            None => call(),
        }
    }

    /// Starts the count again from zero.
    fn reset(&mut self) {
        if let Some(counter) = &self.counter {
            counter.reset();
        }
        self.toggles = 0;
    }

    /// The engines' instructions so far, less the counter's own start and
    /// stop around each engine call. Only instructions: the start and stop
    /// are system calls, which disturb the cycles around them.
    fn instructions(&self) -> Option<f64> {
        let counted = self.counter.as_ref()?.read().instructions as f64;
        Some(counted - toggle_cost()? * self.toggles as f64)
    }
}

/// The user-space instructions one start and stop of a counter counts.
fn toggle_cost() -> Option<f64> {
    let counter = Counter::open()?;
    let times = 10_000;
    for _ in 0..times {
        counter.enable();
        counter.disable();
    }
    Some(counter.read().instructions as f64 / times as f64)
}

struct Pair {
    a: Box<Engine>,
    b: Box<Engine>,
    now: u64,
    ab: Feed<Up<IpUp<Mem>>>,
    ba: Feed<Up<IpUp<Mem>>>,
    commands: Feed<Down<Command<Mem>>>,
    delivered: u64,
    meter: Meter,
}

impl Pair {
    fn new(a: Config, b: Config, meter: Meter) -> Self {
        let a = engine(a, 1000);
        let b = engine(b, 2_000_000);
        let mut pair = Pair {
            a,
            b,
            now: 0,
            ab: Feed(VecDeque::new()),
            ba: Feed(VecDeque::new()),
            commands: Feed(VecDeque::new()),
            delivered: 0,
            meter,
        };
        pair.command_b(Command::<Mem>::Listen {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: None,
                port: B.port,
                remote: None,
                route: None,
                options: OpenOptions::kept(),
            },
            receive: buffer(),
            send: buffer(),
        });
        pair.command_a(Command::<Mem>::Open {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: Some(A.address),
                port: A.port,
                remote: Some(B),
                route: None,
                options: OpenOptions::kept(),
            },
            receive: buffer(),
            send: buffer(),
        });
        for _ in 0..4 {
            pair.exchange();
        }
        assert_eq!(pair.a.state(), State::Established);
        assert_eq!(pair.b.state(), State::Established);
        pair
    }

    fn command_a(&mut self, command: Command<Mem>) {
        self.commands.0.push_back(Down(command));
        let (a, now, commands) = (&mut *self.a, Time(self.now), &mut self.commands);
        self.meter
            .engine(|| SM::<Down<Command<Mem>>>::step(a, now, commands));
        assert!(self.commands.0.is_empty(), "A took the command");
    }

    fn command_b(&mut self, command: Command<Mem>) {
        self.commands.0.push_back(Down(command));
        let (b, now, commands) = (&mut *self.b, Time(self.now), &mut self.commands);
        self.meter
            .engine(|| SM::<Down<Command<Mem>>>::step(b, now, commands));
        assert!(self.commands.0.is_empty(), "B took the command");
    }

    fn write_a(&mut self, data: Octets<Buf>) {
        self.command_a(Command::<Mem>::Stream {
            slot: (),
            call: Call::<Mem>::Send {
                data,
                params: SendParams::flags(false, true),
            },
        });
    }

    /// Moves every segment one way: from `from`'s IP queue to the back of
    /// `to`. Gives how many it moved.
    fn carry(meter: &mut Meter, from: &mut Engine, to: &mut Feed<Up<IpUp<Mem>>>) -> usize {
        let mut moved = 0;
        while let Some(Down(output)) =
            meter.engine(|| Source::<Down<IpRequest<Mem>>>::next(&mut *from))
        {
            if let datagrams::Request::Send(send) = output {
                to.0.push_back(Up(received(
                    send.source,
                    send.destination,
                    arrival(send.payload.segment),
                )));
                moved += 1;
            }
        }
        moved
    }

    /// Marks a batch: every arrival but the last says more follow.
    fn batch(to: &mut Feed<Up<IpUp<Mem>>>) {
        let count = to.0.len();
        for (i, item) in to.0.iter_mut().enumerate() {
            let Some(a) = arrival_mut(&mut item.0) else {
                continue;
            };
            a.more = i + 1 < count;
        }
    }

    /// The application takes every ready octet where it lies (it only
    /// counts them) and consumes them, when the engine takes commands; then
    /// the notices are read. Gives the octets consumed.
    fn drain_notices(meter: &mut Meter, engine: &mut Engine, now: Time) -> u64 {
        let ready = meter.engine(|| engine.ready());
        let mut consumed = 0;
        if ready > 0 {
            let mut feed = Feed(VecDeque::from([Down(Command::<Mem>::Stream {
                slot: (),
                call: Call::<Mem>::Receive { count: ready },
            })]));
            meter.engine(|| SM::<Down<Command<Mem>>>::step(&mut *engine, now, &mut feed));
            if feed.0.is_empty() {
                consumed = ready;
            }
        }
        while meter
            .engine(|| Source::<Up<Event<Mem>>>::next(&mut *engine))
            .is_some()
        {}
        consumed
    }

    /// B takes what is in its feed; its outputs go to A, or are lost.
    fn step_b(&mut self, lose_outputs: bool) {
        self.delivered += Self::take(
            &mut self.meter,
            &mut self.b,
            Time(self.now),
            &mut self.ab,
            &mut self.ba,
        );
        if lose_outputs {
            self.ba.0.clear();
        }
    }

    /// A takes what is in its feed; its outputs go to B's.
    fn step_a(&mut self) {
        Self::take(
            &mut self.meter,
            &mut self.a,
            Time(self.now),
            &mut self.ba,
            &mut self.ab,
        );
    }

    /// `engine` takes every arrival in `feed` as one batch, its outputs
    /// moved to `out` whenever it stops for room. Gives the octets it
    /// delivered.
    fn take(
        meter: &mut Meter,
        engine: &mut Engine,
        now: Time,
        feed: &mut Feed<Up<IpUp<Mem>>>,
        out: &mut Feed<Up<IpUp<Mem>>>,
    ) -> u64 {
        Self::batch(feed);
        let mut delivered = 0;
        loop {
            let left = feed.0.len();
            meter.engine(|| SM::<Up<IpUp<Mem>>>::step(&mut *engine, now, &mut *feed));
            delivered += Self::drain_notices(meter, engine, now);
            Self::carry(meter, engine, out);
            if feed.0.is_empty() {
                return delivered;
            }
            assert!(feed.0.len() < left, "the engine takes arrivals");
        }
    }

    fn exchange(&mut self) {
        Self::carry(&mut self.meter, &mut self.a, &mut self.ab);
        self.step_b(false);
        self.step_a();
        self.now += 1;
    }

    /// Exchanges, letting delayed ACKs fire, until every write is sent and
    /// acknowledged.
    fn settle(&mut self) {
        for _ in 0..100 {
            self.now += 200;
            self.exchange();
            if self.a.unsent() + self.a.in_flight() == 0 {
                return;
            }
        }
        panic!("every write is acknowledged");
    }

    /// Records the engines' counts per call, over `calls` calls.
    fn record(&self, name: &str, calls: u64) {
        let line = match self.meter.instructions() {
            Some(count) if calls > 0 => format!("{name:14}  {:>12.1}", count / calls as f64),
            _ => format!("{name:14}  not counted"),
        };
        ENGINE_ROWS
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .push(line);
    }
}

fn arrival(segment: Segment<Buf>) -> Arrival<Mem> {
    Arrival::<Mem> {
        segment,
        broadcast_destination: false,
        source_valid: true,
        more: false,
        ce: false,
        return_route: None,
    }
}

/// How many segments in `feed` carry text.
fn text_segments(feed: &Feed<Up<IpUp<Mem>>>) -> usize {
    feed.0
        .iter()
        .filter(|item| {
            matches!(
                &item.0,
                datagrams::Up::Upward(Upward::Transport { d, .. })
                    if !d.arrival.segment.payload.is_empty()
            )
        })
        .count()
}

/// Runs `call` [`REPLAY`] times on a fresh pair from `pair` whose meter
/// counts, and records the engines' counts per call as `name`. Only under
/// `cargo bench`; gives the pair, its work checked by the caller.
fn replay<S>(
    name: &str,
    pair: impl FnOnce(Meter) -> (Pair, S),
    mut call: impl FnMut(&mut Pair, &mut S),
) -> Option<(Pair, S)> {
    if !benching() {
        return None;
    }
    let (mut pair, mut state) = pair(Meter::counting());
    pair.meter.reset();
    for _ in 0..REPLAY {
        call(&mut pair, &mut state);
    }
    pair.record(name, REPLAY);
    Some((pair, state))
}

/// One write of `size` octets, one exchange.
fn write_and_exchange(bencher: Bencher, name: &str, config: Config, size: usize) {
    let block: Rc<[u8]> = Rc::from(vec![7u8; size]);
    let call = |pair: &mut Pair, (): &mut ()| {
        pair.write_a(Octets::new(Buf(block.clone())));
        pair.exchange();
    };
    if let Some((mut pair, ())) = replay(name, |meter| (Pair::new(config, config, meter), ()), call)
    {
        pair.settle();
        assert_eq!(
            pair.delivered,
            REPLAY * size as u64,
            "every octet delivered"
        );
    }
    let mut pair = Pair::new(config, config, Meter::off());
    let calls = Bench::new(bencher)
        .case(name)
        .bytes(size)
        .run(|| call(&mut pair, &mut ()));
    pair.settle();
    assert_eq!(pair.delivered, calls * size as u64, "every octet delivered");
}

#[divan::bench]
fn segment(bencher: Bencher) {
    let config = Config {
        timestamps_enabled: false,
        ..Config::default()
    };
    write_and_exchange(bencher, "segment", config, 1460);
}

#[divan::bench]
fn stream(bencher: Bencher) {
    let config = Config {
        ack_delay: Some(200),
        ..Config::default()
    };
    write_and_exchange(bencher, "stream", config, 14600);
}

#[divan::bench]
fn small_writes(bencher: Bencher) {
    const WRITES: usize = 200;
    let config = Config {
        nagle: false,
        ..Config::default()
    };
    let block: Rc<[u8]> = Rc::from(vec![7u8; 1]);
    let call = |pair: &mut Pair, (): &mut ()| {
        let mut sent = 0;
        for _ in 0..WRITES {
            pair.write_a(Octets::new(Buf(block.clone())));
            sent += Pair::carry(&mut pair.meter, &mut pair.a, &mut pair.ab);
        }
        pair.step_b(false);
        pair.step_a();
        pair.now += 1;
        sent
    };
    let new = |meter| (Pair::new(config, config, meter), ());
    if let Some((mut pair, ())) = replay("small_writes", new, |pair, state| {
        call(pair, state);
    }) {
        pair.settle();
        assert_eq!(
            pair.delivered,
            REPLAY * WRITES as u64,
            "every octet delivered"
        );
    }
    let mut pair = Pair::new(config, config, Meter::off());
    let calls = Bench::new(bencher)
        .items(WRITES)
        .run(|| call(&mut pair, &mut ()));
    pair.settle();
    assert_eq!(
        pair.delivered,
        calls * WRITES as u64,
        "every octet delivered"
    );
}

#[divan::bench]
fn held_runs(bencher: Bencher) {
    const SEGMENTS: usize = 61;
    const SIZE: usize = 100;
    // No timestamps, so each segment carries exactly B's MSS of text.
    let a = Config {
        timestamps_enabled: false,
        ..Config::default()
    };
    let b = Config {
        local_mss: SIZE as u64,
        ..Config::default()
    };
    let block: Rc<[u8]> = Rc::from(vec![7u8; SEGMENTS * SIZE]);
    // A pair whose congestion window has grown until one write goes out
    // whole, each write acknowledged before the next.
    let warm = |meter| {
        let mut pair = Pair::new(a, b, meter);
        let mut whole = false;
        for _ in 0..200 {
            pair.write_a(Octets::new(Buf(block.clone())));
            Pair::carry(&mut pair.meter, &mut pair.a, &mut pair.ab);
            whole = text_segments(&pair.ab) == SEGMENTS;
            for _ in 0..100 {
                pair.exchange();
                if pair.a.unsent() + pair.a.in_flight() == 0 {
                    break;
                }
            }
            assert_eq!(pair.a.unsent() + pair.a.in_flight(), 0);
            if whole {
                break;
            }
        }
        assert!(whole, "the congestion window opens to the whole write");
        let base = pair.delivered;
        (
            pair,
            Held {
                base,
                calls: 0,
                held: 0,
            },
        )
    };
    let call = |pair: &mut Pair, state: &mut Held| {
        pair.write_a(Octets::new(Buf(block.clone())));
        Pair::carry(&mut pair.meter, &mut pair.a, &mut pair.ab);
        // The text segments by their place, odd and even; any segment
        // without text goes with the even ones.
        let mut sent = 0;
        let (mut odd, mut even) = (Vec::new(), Vec::new());
        for item in pair.ab.0.drain(..) {
            let datagrams::Up::Upward(Upward::Transport { d, .. }) = &item.0 else {
                continue;
            };
            let a = &d.arrival;
            if a.segment.payload.is_empty() {
                even.push(item);
                continue;
            }
            if sent % 2 == 1 {
                odd.push(item);
            } else {
                even.push(item);
            }
            sent += 1;
        }
        pair.ab.0.extend(odd);
        pair.step_b(true);
        state.held += u64::from(
            (sent == SEGMENTS)
                && (pair.delivered == state.base + state.calls * (SEGMENTS * SIZE) as u64),
        );
        pair.ab.0.extend(even);
        pair.step_b(false);
        pair.step_a();
        pair.now += 1;
        state.calls += 1;
        sent
    };
    let check = |mut pair: Pair, state: Held| {
        pair.settle();
        assert_eq!(
            state.held, state.calls,
            "each write goes out whole and nothing is delivered while the first segment is missing"
        );
        assert_eq!(
            pair.delivered - state.base,
            state.calls * (SEGMENTS * SIZE) as u64,
            "every octet delivered"
        );
    };
    if let Some((pair, state)) = replay("held_runs", warm, |pair, state| {
        call(pair, state);
    }) {
        check(pair, state);
    }
    let (mut pair, mut state) = warm(Meter::off());
    let ran = Bench::new(bencher)
        .bytes(SEGMENTS * SIZE)
        .run(|| call(&mut pair, &mut state));
    assert_eq!(ran, state.calls);
    check(pair, state);
}

/// What `held_runs` checks over its calls.
struct Held {
    /// The octets B had delivered before the first call.
    base: u64,
    calls: u64,
    /// The calls whose write went out whole and whose first delivery waited
    /// for the missing segment.
    held: u64,
}
