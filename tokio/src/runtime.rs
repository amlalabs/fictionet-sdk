//! One host's tasks, clock and sockets, as a state machine.

use crate::shared::{Phase, Shared, Stream, Task, lock};
use fictionet_core::{FromIter, Piece, SM, Source, Time};
use fictionet_engines::{
    tcp::{self, Conn, Tcp, TcpSocket},
    udp::{self, Udp},
};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    future::Future,
    net::{IpAddr, SocketAddr},
    ops::Bound,
    pin::Pin,
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    },
    task::{Context, Poll, Wake, Waker},
    time::Duration,
};

/// What tasks hold: the host's clock, and the way to start tasks and make
/// sockets. Cloning it gives another handle to the same host.
#[derive(Clone)]
pub struct Handle {
    pub(crate) shared: Arc<Mutex<Shared>>,
}

impl Handle {
    /// The world's time at the step now running, in microseconds.
    pub fn now(&self) -> Time {
        Time(lock(&self.shared).now)
    }

    /// Finishes once the world's clock has moved on by `duration`.
    pub fn sleep(&self, duration: Duration) -> impl Future<Output = ()> + Send + use<> {
        let micros = u64::try_from(duration.as_micros()).unwrap_or(u64::MAX);
        Sleep {
            at: lock(&self.shared).now.saturating_add(micros),
            name: None,
            shared: self.shared.clone(),
        }
    }

    /// Starts a task. It first runs at the host's next step, after the
    /// tasks started before it.
    pub fn spawn(&self, task: impl Future<Output = ()> + Send + 'static) {
        let mut state = lock(&self.shared);
        state.spawned.push(Box::pin(task));
        state.stir();
    }

    /// Finishes once a task has started a task or used a socket since the
    /// host's last step, which means the host wants a step now. A loop that
    /// steps the world on the real clock waits on this and on the time the
    /// world next wants; see [`Runtime`].
    pub fn touched(&self) -> impl Future<Output = ()> + Send + use<> {
        let shared = self.shared.clone();
        std::future::poll_fn(move |cx| {
            let mut state = lock(&shared);
            if state.stirred {
                Poll::Ready(())
            } else {
                state.driver = Some(cx.waker().clone());
                Poll::Pending
            }
        })
    }
}

struct Sleep {
    shared: Arc<Mutex<Shared>>,
    at: u64,
    name: Option<u64>,
}

impl Future for Sleep {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        let shared = self.shared.clone();
        let mut state = lock(&shared);
        if state.now >= self.at {
            if let Some(name) = self.name.take() {
                state.sleepers.remove(&(self.at, name));
            }
            return Poll::Ready(());
        }
        let name = match self.name {
            Some(name) => name,
            None => state.name(),
        };
        self.name = Some(name);
        state.sleepers.insert((self.at, name), cx.waker().clone());
        Poll::Pending
    }
}

impl Drop for Sleep {
    fn drop(&mut self) {
        if let Some(name) = self.name {
            lock(&self.shared).sleepers.remove(&(self.at, name));
        }
    }
}

/// Set when a task should be polled again.
struct Woken(AtomicBool);

impl Wake for Woken {
    fn wake(self: Arc<Self>) {
        self.0.store(true, Ordering::Release);
    }
}

struct Running {
    future: Task,
    woken: Arc<Woken>,
}

/// A host that runs async tasks.
///
/// It holds the host's TCP and UDP engines and is a machine over their
/// wires: it takes and gives `tcp::Segment`s, and takes `udp::IpInput`s and
/// gives `udp::IpOutput`s. A step feeds the engines, tells the sockets what
/// the engines reported, and polls every task that was woken, in the order
/// the tasks were started, until none is. Then it carries what the tasks
/// wrote and asked for back to the engines.
///
/// Tasks started with [`Handle::spawn`] run only inside a step, so the same
/// world gives the same packets on every run. The sockets can also be used
/// by tasks on a real tokio runtime, started with `tokio::spawn`, which may
/// then use tokio's own timers and any library that needs that runtime.
/// The world is then stepped on the real clock whenever [`Handle::touched`]
/// finishes or the time it asked for comes, and its runs are no longer
/// repeatable. Either way a host that holds tasks cannot be cloned, so a
/// world with a `Runtime` in it cannot be forked.
///
/// `B` is the world's byte type, `R` the TCP engine's random seeds and `S`
/// its socket, as in [`Tcp`]. `PORTS` is the UDP engine's count of ports.
pub struct Runtime<B, R, S, const PORTS: usize> {
    tcp: Tcp<B, R, S>,
    udp: Udp<B, PORTS>,
    settings: tcp::Settings,
    shared: Arc<Mutex<Shared>>,
    tasks: BTreeMap<u64, Running>,
    started: u64,
    conns: BTreeMap<Conn, u64>,
    /// Requests this host turned away, until TCP reports each one over.
    refused: BTreeSet<Conn>,
    /// The stream whose connection TCP is opening. TCP names a connection
    /// only once it is established, so one opens at a time.
    opening: Option<u64>,
    /// Local ports of connections this host opened.
    ephemeral: BTreeSet<u16>,
    port: u16,
    /// Whether the UDP engine's one place for an outgoing datagram is taken.
    sending: bool,
    turn: u16,
}

impl<B, R, S, const PORTS: usize> Runtime<B, R, S, PORTS> {
    /// A host at `address`, which must be the address `tcp` was made with.
    /// Every connection it accepts or opens uses `settings`; their receive
    /// buffer is also how many unread bytes a stream holds for its task. A
    /// UDP socket receives only on a port `udp` was made with.
    pub fn new(
        address: IpAddr,
        tcp: Tcp<B, R, S>,
        udp: Udp<B, PORTS>,
        settings: tcp::Settings,
    ) -> Self {
        Self {
            tcp,
            udp,
            settings,
            shared: Arc::new(Mutex::new(Shared {
                now: 0,
                address,
                names: 0,
                stirred: false,
                driver: None,
                sleepers: BTreeMap::new(),
                spawned: Vec::new(),
                listeners: BTreeMap::new(),
                streams: BTreeMap::new(),
                connects: VecDeque::new(),
                touched: BTreeSet::new(),
                datagrams: BTreeMap::new(),
            })),
            tasks: BTreeMap::new(),
            started: 0,
            conns: BTreeMap::new(),
            refused: BTreeSet::new(),
            opening: None,
            ephemeral: BTreeSet::new(),
            port: FIRST_PORT,
            sending: false,
            turn: 0,
        }
    }

    /// A handle for this host's tasks.
    pub fn handle(&self) -> Handle {
        Handle {
            shared: self.shared.clone(),
        }
    }

    /// Moves the clock and wakes the sleeps that are due.
    fn tick(&mut self, now: Time) {
        let mut state = lock(&self.shared);
        state.now = state.now.max(now.0);
        while let Some(entry) = state.sleepers.first_entry() {
            if entry.key().0 > now.0 {
                break;
            }
            entry.remove().wake();
        }
    }

    /// Polls each woken task once, oldest first.
    fn poll(&mut self) -> bool {
        let spawned = std::mem::take(&mut lock(&self.shared).spawned);
        for future in spawned {
            self.tasks.insert(
                self.started,
                Running {
                    future,
                    woken: Arc::new(Woken(AtomicBool::new(true))),
                },
            );
            self.started = self.started.saturating_add(1);
        }
        let woken: Vec<u64> = self
            .tasks
            .iter()
            .filter(|(_, task)| task.woken.0.load(Ordering::Acquire))
            .map(|(name, _)| *name)
            .collect();
        for name in &woken {
            if let Some(task) = self.tasks.get_mut(name) {
                task.woken.0.store(false, Ordering::Release);
                let waker = Waker::from(task.woken.clone());
                let mut cx = Context::from_waker(&waker);
                if task.future.as_mut().poll(&mut cx).is_ready() {
                    self.tasks.remove(name);
                }
            }
        }
        !woken.is_empty()
    }

    /// The next local port for a connection this host opens.
    fn free_port(&mut self, state: &Shared) -> Option<u16> {
        for _ in FIRST_PORT..=u16::MAX {
            let port = self.port;
            self.port = if port == u16::MAX {
                FIRST_PORT
            } else {
                port.saturating_add(1)
            };
            if !self.ephemeral.contains(&port) && !state.listeners.contains_key(&port) {
                return Some(port);
            }
        }
        None
    }

    /// Marks a connection's stream over and forgets a stream no task holds.
    /// A connection with no name here, that this host did not turn away, is
    /// the one being opened.
    fn end(&mut self, state: &mut Shared, conn: Conn, reset: bool) {
        let name = match self.conns.remove(&conn) {
            Some(name) => Some(name),
            None if self.refused.remove(&conn) => None,
            None => self.opening.take(),
        };
        if let Some(name) = name
            && let Some(stream) = state.streams.get_mut(&name)
        {
            let unheld = stream.dropped || (stream.inbound && stream.phase == Phase::Opening);
            if !stream.inbound {
                self.ephemeral.remove(&stream.local.port());
            }
            stream.conn = None;
            stream.phase = Phase::Over;
            stream.reset = reset;
            stream.ended = true;
            stream.wake();
            if unheld {
                state.streams.remove(&name);
            }
        }
    }
}

/// The first of the ports connections are opened from (RFC 6335).
const FIRST_PORT: u16 = 49152;

impl<B, R, S, const PORTS: usize> Runtime<B, R, S, PORTS>
where
    B: AsRef<[u8]> + From<Vec<u8>>,
    R: Source<u64>,
    S: TcpSocket,
{
    fn command(&mut self, now: Time, command: tcp::Command<B>) {
        SM::<tcp::Command<B>>::step(&mut self.tcp, now, &mut FromIter(core::iter::once(command)));
    }

    /// Tells the sockets what TCP reported.
    fn hear_tcp(&mut self, now: Time) -> bool {
        let shared = self.shared.clone();
        let mut guard = lock(&shared);
        let state = &mut *guard;
        let mut did = false;
        while let Some(event) = Source::<tcp::Event<B>>::next(&mut self.tcp) {
            did = true;
            match event {
                tcp::Event::Request { conn, syn } => {
                    if syn.local.ip() == state.address
                        && state.listeners.contains_key(&syn.local.port())
                    {
                        let name = state.name();
                        let mut stream = Stream::new(true, syn.local, syn.remote);
                        stream.conn = Some(conn);
                        state.streams.insert(name, stream);
                        self.conns.insert(conn, name);
                        let settings = self.settings;
                        self.command(now, tcp::Command::Accept { conn, settings });
                    } else {
                        self.refused.insert(conn);
                        self.command(now, tcp::Command::Reject { conn });
                    }
                }
                tcp::Event::Established { conn, local, .. } => {
                    let name = match self.conns.get(&conn) {
                        Some(name) => Some(*name),
                        None => {
                            let name = self.opening.take();
                            if let Some(name) = name {
                                self.conns.insert(conn, name);
                            }
                            name
                        }
                    };
                    match name.and_then(|name| Some((name, state.streams.get_mut(&name)?))) {
                        Some((name, stream)) => {
                            stream.conn = Some(conn);
                            stream.phase = Phase::Open;
                            stream.wake();
                            if stream.inbound && !stream.dropped {
                                match state.listeners.get_mut(&local.port()) {
                                    Some(listener) => {
                                        listener.ready.push_back(name);
                                        if let Some(waker) = listener.waker.take() {
                                            waker.wake();
                                        }
                                    }
                                    None => stream.dropped = true,
                                }
                            }
                            if stream.dropped {
                                state.touched.insert(name);
                            }
                            let more = self.settings.receive_buffer;
                            self.command(now, tcp::Command::Read { conn, more });
                        }
                        None => self.command(now, tcp::Command::Reset { conn }),
                    }
                }
                tcp::Event::Writable { conn, more } => {
                    if let Some(stream) = self
                        .conns
                        .get(&conn)
                        .and_then(|name| state.streams.get_mut(name))
                    {
                        stream.credit = stream.credit.saturating_add(more);
                        if let Some(waker) = stream.writer.take() {
                            waker.wake();
                        }
                    }
                }
                tcp::Event::Data { conn, bytes } => {
                    if let Some(name) = self.conns.get(&conn)
                        && let Some(stream) = state.streams.get_mut(name)
                    {
                        if stream.dropped {
                            stream.taken = stream.taken.saturating_add(bytes.len());
                            state.touched.insert(*name);
                        } else {
                            stream.inbox.extend(bytes.as_ref());
                            if let Some(waker) = stream.reader.take() {
                                waker.wake();
                            }
                        }
                    }
                }
                tcp::Event::End { conn } => {
                    if let Some(stream) = self
                        .conns
                        .get(&conn)
                        .and_then(|name| state.streams.get_mut(name))
                    {
                        stream.ended = true;
                        if let Some(waker) = stream.reader.take() {
                            waker.wake();
                        }
                    }
                }
                tcp::Event::Reset { conn } => self.end(state, conn, true),
                tcp::Event::Closed { conn } => self.end(state, conn, false),
            }
        }
        did
    }

    /// Hands the arrived datagram to the socket bound to its port.
    fn hear_udp(&mut self) -> bool {
        let mut state = lock(&self.shared);
        let mut did = false;
        while let Some(udp::Event::Received {
            source,
            header,
            payload,
            ..
        }) = Source::<udp::Event<B>>::next(&mut self.udp)
        {
            did = true;
            if let Some(socket) = state.datagrams.get_mut(&header.destination)
                && socket.inbox.is_none()
            {
                let from = SocketAddr::new(IpAddr::V4(source.into()), header.source);
                socket.inbox = Some((from, payload.as_ref().to_vec()));
                if let Some(waker) = socket.receiver.take() {
                    waker.wake();
                }
            }
        }
        did
    }

    /// Carries what the tasks wrote and asked for to the engines.
    fn tell(&mut self, now: Time) -> bool {
        let shared = self.shared.clone();
        let mut guard = lock(&shared);
        let state = &mut *guard;
        let mut did = false;
        for name in std::mem::take(&mut state.touched) {
            let Some(stream) = state.streams.get_mut(&name) else {
                continue;
            };
            match (stream.conn, stream.phase) {
                (Some(conn), Phase::Open) => {
                    if !stream.outbox.is_empty() {
                        let bytes = std::mem::take(&mut stream.outbox);
                        stream.credit = stream.credit.saturating_sub(bytes.len());
                        let bytes = B::from(bytes);
                        self.command(now, tcp::Command::Write { conn, bytes });
                        did = true;
                    }
                    if stream.dropped {
                        stream.taken = stream.taken.saturating_add(stream.inbox.len());
                        stream.inbox.clear();
                    }
                    if stream.taken > 0 {
                        let more = std::mem::take(&mut stream.taken);
                        self.command(now, tcp::Command::Read { conn, more });
                        did = true;
                    }
                    if (stream.shutdown || stream.dropped) && !stream.close_sent {
                        stream.close_sent = true;
                        self.command(now, tcp::Command::Close { conn });
                        did = true;
                    }
                }
                (None, Phase::Over) if stream.dropped => {
                    state.streams.remove(&name);
                }
                _ => {}
            }
        }
        while self.opening.is_none()
            && let Some(name) = state.connects.front().copied()
        {
            match state.streams.get(&name) {
                Some(stream) if !stream.dropped => {
                    let remote = stream.remote;
                    let Some(port) = self.free_port(state) else {
                        break;
                    };
                    let local = SocketAddr::new(state.address, port);
                    if let Some(stream) = state.streams.get_mut(&name) {
                        stream.local = local;
                    }
                    state.connects.pop_front();
                    self.ephemeral.insert(port);
                    self.opening = Some(name);
                    let settings = self.settings;
                    self.command(
                        now,
                        tcp::Command::Open {
                            local,
                            remote,
                            settings,
                        },
                    );
                    did = true;
                }
                _ => {
                    state.connects.pop_front();
                    state.streams.remove(&name);
                }
            }
        }
        if !self.sending
            && let IpAddr::V4(source) = state.address
        {
            // Sockets take turns, starting after the one that sent last.
            let port = state
                .datagrams
                .range((Bound::Excluded(self.turn), Bound::Unbounded))
                .chain(state.datagrams.range(..=self.turn))
                .find(|(_, socket)| socket.outbox.is_some())
                .map(|(port, _)| *port);
            if let Some(port) = port
                && let Some(socket) = state.datagrams.get_mut(&port)
                && let Some((to, bytes)) = socket.outbox.take()
            {
                self.turn = port;
                if let Some(waker) = socket.sender.take() {
                    waker.wake();
                }
                if let IpAddr::V4(destination) = to.ip() {
                    let command = udp::Command::Send {
                        source: source.octets(),
                        destination: destination.octets(),
                        source_port: port,
                        destination_port: to.port(),
                        payload: Piece::new(B::from(bytes)),
                    };
                    self.udp.step(now, &mut FromIter(core::iter::once(command)));
                    self.sending = true;
                }
                did = true;
            }
        }
        did
    }

    /// Runs until the engines have nothing to report and no task is woken.
    fn run(&mut self, now: Time) -> bool {
        self.tick(now);
        let mut did = false;
        loop {
            lock(&self.shared).stirred = false;
            let heard = self.hear_tcp(now) | self.hear_udp();
            let polled = self.poll();
            let told = self.tell(now);
            if !(heard || polled || told) {
                return did;
            }
            did = true;
        }
    }

    /// When the host next wants a step: now if it did anything, else at
    /// TCP's next timer or the earliest sleep.
    fn wants(&mut self, now: Time, did: bool) -> Option<Time> {
        let tcp = SM::<tcp::Command<B>>::step(
            &mut self.tcp,
            now,
            &mut FromIter(core::iter::empty::<tcp::Command<B>>()),
        );
        if did {
            return Some(now);
        }
        let sleep = lock(&self.shared)
            .sleepers
            .keys()
            .next()
            .map(|(at, _)| Time(*at));
        [tcp, sleep].into_iter().flatten().min()
    }
}

impl<B, R, S, const PORTS: usize> SM<tcp::Segment<B>> for Runtime<B, R, S, PORTS>
where
    B: AsRef<[u8]> + From<Vec<u8>>,
    R: Source<u64>,
    S: TcpSocket,
{
    fn step<I: Source<tcp::Segment<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let took = SM::<tcp::Segment<B>>::step(&mut self.tcp, now, inputs);
        let did = self.run(now) || took.is_some_and(|at| at <= now);
        self.wants(now, did)
    }
}

impl<B, R, S, const PORTS: usize> SM<udp::IpInput<B>> for Runtime<B, R, S, PORTS>
where
    B: AsRef<[u8]> + From<Vec<u8>>,
    R: Source<u64>,
    S: TcpSocket,
{
    fn step<I: Source<udp::IpInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let took = self.udp.step(now, inputs).is_some();
        let did = self.run(now) || took;
        self.wants(now, did)
    }
}

impl<B, R, S, const PORTS: usize> Source<tcp::Segment<B>> for Runtime<B, R, S, PORTS>
where
    B: AsRef<[u8]> + From<Vec<u8>>,
    R: Source<u64>,
    S: TcpSocket,
{
    fn next(&mut self) -> Option<tcp::Segment<B>> {
        Source::<tcp::Segment<B>>::next(&mut self.tcp)
    }
}

impl<B, R, S, const PORTS: usize> Source<udp::IpOutput<B>> for Runtime<B, R, S, PORTS>
where
    B: AsRef<[u8]>,
{
    fn next(&mut self) -> Option<udp::IpOutput<B>> {
        // Whatever the engine held for IP has now left it.
        self.sending = false;
        Source::<udp::IpOutput<B>>::next(&mut self.udp)
    }
}
