//! [`ConnectionProc`]: one TCP connection as a proc of its own.

use std::net::SocketAddr;
use std::task::Poll;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Discard, Env as LayerEnv, Layer, LayerWork, Pool, StreamCommand,
    StreamEvent, Timetable, Top, Works,
};
use fictionet::stdlib::network::charges::{Charges, Draws};
use fictionet::stdlib::network::ip::Header;
use fictionet::stdlib::network::{ConnectionWake, Flow, InUse, Network};
use fictionet::time::{Duration, Instant};
use fictionet::world::{BudgetId, Closed, Env, LinkEnd, ProcId, Step};
use fictionet::{Packet, Stream};
use fictionet_buf::Fork;
use smoltcp::socket::PollAt;
use smoltcp::socket::tcp::{self as stcp, State as TcpState};
use smoltcp::wire::{IpRepr, TcpPacket, TcpRepr, TcpSum};

use super::accept::{AckSaid, Handshaking};
use super::engine::{DATA_MAX, Output, PACKET_SLOT, Sequences, echo_congestion, smol, unsmol};
use super::{ClosedPort, EGRESS_PACKETS, Handshake, SegmentsIn, Settings, segment_options};

#[cfg(feature = "explore")]
pub mod exploration;

/// One TCP connection as a proc of its own: its socket, and the stack `C`
/// above it, called in one chain, with its own budget node and timers. It
/// is the connection arm of the stdlib's [`Proc`](crate::stdlib::Proc).
/// `O` is the type of the options its listener puts on its segments.
///
/// The proc is made once the connection's handshake is done, by
/// [`open`], in the step of whoever holds the socket then: the inbox the
/// network sends its segments to is made in its node, and its [`Flow`] is
/// in the network's connection table, before that step ends. It posts the
/// segments it sends to the network's inbox. It asks the world for one
/// wake, at the earliest of its socket's next time and its stack's timers.
/// It ends, giving its flow back, once its socket is closed and its stack
/// is done: a connection in TIME-WAIT is the proc living on. Cancelled, it
/// resets the connection and gives its flow back.
///
/// # Memory
///
/// What it holds is charged to its own node: the bytes its socket keeps,
/// the segments it has not posted, and what waits between the socket and
/// the stack. It charges for a segment's bytes before its socket takes
/// them, and for a write's before the socket queues it. A write its stack
/// hands over is paid by its own budget from then on, whoever paid for it
/// before. A charge its node refuses drops the segment, which the peer
/// sends again, or keeps the write, and the proc waits for room alone: the
/// other connections go on.
/// It gives back what it no longer holds at the end of each step. Its
/// socket's stores draw their blocks from a budget and a pool of its own
/// with no limit, which its node's charges stand for, and a fork makes its
/// own of both. The segments it writes are in blocks of the network's,
/// paid by the network: once posted they are the network's, so what it
/// counts never moves outside its own step, and it counts those it has not
/// posted by their capacity. What a step comes to hold without asking
/// first, such as the replies its socket writes and what its stack makes,
/// is charged at its end; when the node has no room for it, the next step
/// takes no bytes and runs no stack until it does, so the proc holds past
/// its charges at most what one step made.
///
/// The work `C` hands out ([`Layer::Work`]) is a step of the proc's
/// world. The proc keeps it in a [`Works`] table, steps it with its own
/// `Env`, so what the work charges and waits for is the connection's, and
/// gives each result back to the stack. Work still running when the stack
/// ends, breaks or the proc is cancelled is cancelled.
///
/// What it holds is about a kilobyte, so it keeps it behind one `Box`, and
/// the proc slot stays the size of a pointer for this arm.
pub struct ConnectionProc<C: Layer, O, W = ()>(Box<Connection<C, O, W>>);

/// What a connection proc holds.
struct Connection<C: Layer, O, W> {
    socket: stcp::Socket<O>,
    /// The socket's clock and MTU, and the initial sequence numbers it no
    /// longer draws once its handshake is done.
    cx: smoltcp::iface::Context,
    /// The machine's key for initial sequence numbers, to make the context
    /// of a fork.
    sequences: Sequences,
    local: SocketAddr,
    remote: SocketAddr,
    /// Its place in the network's connection table.
    flow: Flow,
    /// The read end of its inbox, which the network sends its segments to.
    from_net: LinkEnd,
    /// The post end of its inbox, which its flow holds in the table.
    post: LinkEnd,
    /// The post end of the network's inbox, where its segments go.
    to_net: LinkEnd,
    /// ECN was offered in the SYN.
    ecn: bool,
    /// Echo congestion until the peer acknowledges it with CWR.
    congestion_echo: bool,
    /// What a segment this connection does not take gets.
    closed_port: ClosedPort,
    ignore_malformed_options: bool,
    /// How long a connection whose stack is done waits in FIN-WAIT-2 for
    /// the peer's FIN.
    orphan_timeout: Duration,
    /// When it stops waiting.
    gives_up: Option<Instant>,
    /// The segments the socket wrote, and the blocks it writes them in.
    output: Output,
    /// The stack above, its timers, the event it refused and the command
    /// the socket has no room for yet.
    stack: C,
    timers: Timetable<C::Timer>,
    up: Option<StreamEvent>,
    down: Option<StreamCommand>,
    /// The work the stack handed over that has not finished.
    works: Works<C::Work>,
    /// Bytes the socket took from the stack, not yet said.
    written: u64,
    /// The end of the peer's bytes went up.
    ended_up: bool,
    /// The reset went up.
    reset_up: bool,
    /// The stack ended its side: the FIN goes once what it wrote is
    /// acknowledged.
    shut: bool,
    /// The socket was told to close or reset, as its stack ended.
    closed: bool,
    /// The stack gave up on the connection.
    broken: bool,
    /// It waited in FIN-WAIT-2 for as long as it waits, and is forgotten.
    given_up: bool,
    /// The stack's random stream, its own.
    entropy: Stream,
    /// What its stack charges the bytes it makes to, and what its socket's
    /// stores take blocks from: its own, with no limit, since its node's
    /// charges stand for what they hold.
    budget: Budget,
    /// What it holds, charged to its node: each charge with its bytes. A
    /// charge is given back whole, so the node may stand for up to one
    /// charge more than it holds, until the next step that gives back.
    charges: Charges,
    /// What a layer of its stack wakes, to have the proc step it again.
    wake: W,
    /// Its handshake and its listener's answer, when the listener has one.
    handshaking: Option<Box<Handshaking>>,
    /// The rule of the proc an exploration takes out, to show its check
    /// finds it.
    #[cfg(feature = "explore")]
    mutation: Option<ConnectionMutation>,
}

/// A rule of the connection proc an exploration takes out, to show that
/// its check finds the proc without it.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum ConnectionMutation {
    /// Charges what it comes to hold after it holds it, not before: the
    /// bytes of the segments it takes and of the writes it queues, and it
    /// drives its stack whatever its charges cover.
    ChargesAfter,
    /// Leaves a segment it takes paid by the network that wrote it, so
    /// what its socket keeps of it counts on no budget of its own.
    NoRepay,
}

/// The most rounds of the stack one step makes before it lets the rest of
/// the world run: each round moves bytes up, runs the stack, and moves its
/// commands down.
const ROUNDS: usize = 64;

/// The most calls to the stack's timers and `advance` in one round.
const STEPS: usize = 1024;

/// The stack gave up on the connection.
struct Broken;

/// A budget with no limit and a pool of packet blocks drawn from it, for
/// one connection: its node's charges stand for what they hold.
pub(super) fn own_blocks() -> (Budget, Pool) {
    let budget = Budget::unlimited();
    let pool = Pool::new(&budget, PACKET_SLOT, EGRESS_PACKETS);
    (budget, pool)
}

/// What a connection proc is made of, once its handshake is done or in a
/// test that makes its socket.
pub(super) struct Parts<C, O> {
    /// The connection's socket, established or further on, whose stores
    /// take their blocks from `budget` and a pool drawn from it.
    pub(super) socket: stcp::Socket<O>,
    /// The machine's key for initial sequence numbers.
    pub(super) sequences: Sequences,
    pub(super) local: SocketAddr,
    pub(super) remote: SocketAddr,
    pub(super) flow: Flow,
    pub(super) to_net: LinkEnd,
    /// ECN was offered in the SYN.
    pub(super) ecn: bool,
    pub(super) settings: Settings,
    pub(super) wire: super::Wire,
    pub(super) stack: C,
    pub(super) entropy: Stream,
    /// The connection's own budget, with no limit.
    pub(super) budget: Budget,
    /// Its handshake and its listener's answer, when the listener has one.
    pub(super) handshaking: Option<Box<Handshaking>>,
}

/// Opens the connection proc of `parts`, in the step of `env`'s proc, which
/// holds the connection until then: makes its inbox in `node`, of at most
/// `room` bytes, takes its flow in the network's connection table with the
/// inbox's post end, and spawns the proc into `node` with the inbox's read
/// end. So a segment for the connection that comes after this step finds
/// it, and what waits for it counts against its node.
///
/// The proc is woken by `wake` ([`ConnectionWake`]).
///
/// Refused, with nothing made, when another connection holds the flow.
pub(super) fn open<S, P, C, O, W>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    parts: Parts<C, O>,
    wake: W,
) -> Result<ProcId, InUse>
where
    S: Network,
    P: From<ConnectionProc<C, O, W>>,
    C: Layer,
{
    let flow = parts.flow;
    open_with(env, node, room, flow, |from_net, post, now| {
        ConnectionProc::new(parts, wake, from_net, post, now)
    })
}

/// Opens a connection proc on `flow` as [`open`] does, made by `make` from
/// the read end of its inbox, the post end its flow holds, and the time.
fn open_with<S, P, C, O, W>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    flow: Flow,
    make: impl FnOnce(LinkEnd, LinkEnd, Instant) -> ConnectionProc<C, O, W>,
) -> Result<ProcId, InUse>
where
    S: Network,
    P: From<ConnectionProc<C, O, W>>,
    C: Layer,
{
    let (read, post) = env.inbox_in(node, Some(room));
    if let Err(taken) = env.state().network().take(flow, post) {
        env.close(read);
        return Err(taken);
    }
    let now = env.now();
    let id = env.spawn_in(node, make(read, post, now));
    env.give(read, id);
    Ok(id)
}

impl<C: Layer, O, W> ConnectionProc<C, O, W> {
    /// The connection proc of `parts`, woken by `wake`, reading its inbox
    /// at `from_net`, whose post end `post` holds its flow, made at `now`.
    fn new(parts: Parts<C, O>, wake: W, from_net: LinkEnd, post: LinkEnd, now: Instant) -> Self {
        let Parts {
            socket,
            sequences,
            local,
            remote,
            flow,
            to_net,
            ecn,
            settings,
            wire,
            stack,
            entropy,
            budget,
            handshaking,
        } = parts;
        ConnectionProc(Box::new(Connection {
            socket,
            cx: sequences.context(local.ip(), now),
            sequences,
            local,
            remote,
            flow,
            from_net,
            post,
            to_net,
            ecn,
            congestion_echo: false,
            closed_port: settings.closed_port,
            ignore_malformed_options: settings.ignore_malformed_options,
            orphan_timeout: settings.orphan_timeout,
            gives_up: None,
            output: Output::for_connection(wire),
            stack,
            timers: Timetable::new(),
            up: None,
            down: None,
            works: Works::new(),
            written: 0,
            ended_up: false,
            reset_up: false,
            shut: false,
            closed: false,
            broken: false,
            given_up: false,
            entropy,
            budget,
            charges: Charges::default(),
            wake,
            handshaking,
            #[cfg(feature = "explore")]
            mutation: None,
        }))
    }

    /// The stack above the connection.
    pub fn stack(&self) -> &C {
        &self.0.stack
    }

    /// The connection's handshake, as its listener's answer saw it, when
    /// the listener has one.
    pub fn handshake(&self) -> Option<&Handshake> {
        self.0.handshaking.as_deref().map(Handshaking::handshake)
    }

    /// The connection's local and remote ends.
    pub fn ends(&self) -> (SocketAddr, SocketAddr) {
        (self.0.local, self.0.remote)
    }
}

impl<C: Layer, O: stcp::SegmentOptions, W> ConnectionProc<C, O, W> {
    /// Where the connection is among TCP's states.
    pub fn state(&self) -> TcpState {
        self.0.socket.state()
    }
}

impl<S, P, C, O, W> Step<S, P> for ConnectionProc<C, O, W>
where
    S: Network,
    C: Layer<Lower = ByteStream, Upper = Top>,
    C::Work: LayerWork<S, P, Output = C::Done>,
    O: SegmentsIn<S>,
    W: ConnectionWake<S, P>,
{
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let c = &mut *self.0;
        let now = env.now();
        c.cx.set_now(smol(now));
        // The stack runs in every step, so this step serves every wake
        // before it, and the next wake readies the proc again.
        if let Some(stack) = c.wake.stack() {
            stack.clear();
        }
        c.wake.arm(env);
        // What the last step came to hold and could not charge for is
        // charged first. Until it is, the proc runs no stack and takes no
        // bytes, so it holds past its charges at most what one step made
        // without asking first, and it waits for room alone.
        let covered = !c.charges_first() || c.charges.cover(env, c.holds());
        loop {
            match env.recv(c.from_net) {
                Ok(Some(packet)) => c.ingress(packet, env),
                Ok(None) => break,
                Err(Closed) => break,
            }
        }
        // A stack that used its rounds and moved nothing the core can see
        // goes on with more rounds in this step: going again is for work
        // the core sees, and the stack has not stopped.
        let busy = loop {
            if c.broken || !covered {
                break false;
            }
            match c.drive(env) {
                Ok(true) if !env.worked() => continue,
                Ok(busy) => break busy,
                Err(Broken) => {
                    c.broken = true;
                    c.socket.abort();
                    break false;
                }
            }
        };
        // A stack that broke or ended has no use for the results of its
        // work: the work is cancelled and gives back what it holds.
        if c.broken || c.stack.is_terminal() {
            c.works.cancel(env);
        }
        c.settle(now);
        c.egress(env);
        // A socket that gave up in egress, by its own timer, is closed
        // after the stack was fed: the stack hears of it in this step, as
        // nothing would step the proc again.
        if c.socket.state() == TcpState::Closed && !c.reset_up && !c.broken {
            if c.feed(env).is_err() {
                c.broken = true;
            }
            c.works.cancel(env);
        }
        c.post(env);
        if c.over() {
            c.wake.forget(env);
            c.charges.release(env, 0);
            env.state().network().give_back(&c.flow, c.post);
            return Poll::Ready(());
        }
        c.charge(env);
        if let Some(at) = c.next(now) {
            env.wake_at(at).expect("the next time is later than now");
        }
        // A stack that still moved when its rounds ran out goes on in this
        // turn, as long as the core sees the work it did.
        if busy {
            env.again();
        }
        Poll::Pending
    }

    /// Resets the connection, gives back what it holds and gives its flow
    /// back. Its RST goes to the network if the inbox has room for it, and
    /// is dropped if not, as a host going away sends what it can.
    fn cancel(self, env: &mut Env<'_, S, P>) {
        let mut c = self.0;
        c.works.cancel(env);
        c.wake.forget(env);
        c.cx.set_now(smol(env.now()));
        c.socket.abort();
        c.egress(env);
        c.post(env);
        c.charges.release(env, 0);
        env.state().network().give_back(&c.flow, c.post);
    }
}

impl<C: Layer, O, W> Connection<C, O, W> {
    /// Calls the stack with an environment for the step of `world`, which
    /// reaches the proc's node: what a layer charges there is the
    /// connection's, and waits as the proc does. A layer's waker wakes the
    /// proc's wake, if it has one.
    fn call<S, P, R>(
        &mut self,
        world: &mut Env<'_, S, P>,
        body: impl FnOnce(&mut C, &mut LayerEnv<'_, C::Report, C::Timer>) -> R,
    ) -> R
    where
        W: ConnectionWake<S, P>,
    {
        let draws = Draws::new(&mut self.entropy);
        let mut discard = Discard;
        let now = world.now();
        let env = LayerEnv::new(now, &draws, &self.budget, &mut discard, &mut self.timers)
            .reaching(world.room());
        let mut env = match self.wake.stack() {
            Some(stack) => env.waking(stack),
            None => env,
        };
        body(&mut self.stack, &mut env)
    }

    /// Posts the segments written so far to the network's inbox, in order,
    /// while it has room. One it has no room for waits, with those after
    /// it, and the proc with them.
    fn post<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        while let Some(packet) = self.output.take_ready() {
            if let Err(packet) = env.send(self.to_net, packet) {
                self.output.put_back(packet);
                return;
            }
        }
    }
}

impl<C, O, W> Connection<C, O, W>
where
    C: Layer<Lower = ByteStream, Upper = Top>,
    O: stcp::SegmentOptions,
{
    /// The bytes it holds: everything drawn on its own budget, which is
    /// what its socket keeps, what waits between the socket and the stack,
    /// and what the stack keeps of its own, each once, and the segments it
    /// has not posted, by their capacity. A layer that charges its node
    /// through its room draws nothing here, so nothing is counted twice.
    fn holds(&self) -> usize {
        self.budget.used() + self.output.unposted()
    }

    /// Whether it charges for what it holds before it comes to hold it,
    /// as it always does outside an exploration.
    fn charges_first(&self) -> bool {
        #[cfg(feature = "explore")]
        {
            self.mutation != Some(ConnectionMutation::ChargesAfter)
        }
        #[cfg(not(feature = "explore"))]
        {
            true
        }
    }

    /// Whether it makes its own budget pay for each segment it takes, as it
    /// always does outside an exploration.
    fn repays(&self) -> bool {
        #[cfg(feature = "explore")]
        {
            self.mutation != Some(ConnectionMutation::NoRepay)
        }
        #[cfg(not(feature = "explore"))]
        {
            true
        }
    }

    /// Settles what is charged to its node to what it holds at the end of
    /// a step: gives back what it holds no longer, and charges for what it
    /// came to hold without a charge first, such as a reply, if there is
    /// room.
    fn charge<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        let holds = self.holds();
        self.charges.release(env, holds);
        let _ = self.charges.cover(env, holds);
    }

    /// Takes one segment the network sent this connection. One that
    /// carries bytes is charged for first: refused, it is dropped, and the
    /// peer sends it again.
    fn ingress<S: Network, P>(&mut self, packet: Packet, env: &mut Env<'_, S, P>)
    where
        O: SegmentsIn<S>,
        W: ConnectionWake<S, P>,
    {
        // With the output allowance used up the segment is dropped, as no
        // reply to it could leave: the peer sends it again.
        if self.output.full() {
            return;
        }
        let sum = match packet.checksums().transport {
            true => TcpSum::Verified,
            false => TcpSum::Check,
        };
        let size = packet.chunk().capacity();
        let mut packet = packet.into_chunk();
        let Some(ip) = Header::parse_whole(&packet) else {
            return;
        };
        let offset = (packet.get(ip.payload.start + 12)).map(|&byte| usize::from(byte >> 4) * 4);
        if offset.is_some_and(|offset| ip.payload.len() > offset)
            && self.charges_first()
            && !self.charges.cover(env, self.holds() + size)
        {
            return;
        }
        // The segment is the connection's from here, and what its socket
        // keeps of it counts on the connection's own budget, not on the
        // network's that wrote it. A block the segment alone holds moves
        // its payment in place.
        if self.repays() && !packet.repay(&self.budget) {
            return;
        }
        let Ok(ip_repr) = IpRepr::parse(&packet) else {
            return;
        };
        let t = &packet[ip.payload.clone()];
        let Ok(mut repr) = TcpRepr::parse_with(
            &TcpPacket::new_unchecked(t),
            &ip.src.into(),
            &ip.dst.into(),
            self.ignore_malformed_options,
            sum,
        ) else {
            return;
        };
        let wire = self.output.wire();
        repr.ignore_extensions(wire.window_scale, wire.sack);
        let flags = t[13];
        if self.ecn {
            let ip_ecn = if ip.src.is_ipv4() {
                packet[1] & 3
            } else {
                packet[1] >> 4 & 3
            };
            if flags & 0x80 != 0 {
                self.congestion_echo = false;
            }
            if ip_ecn == 3 {
                self.congestion_echo = true;
            }
        }
        let machine = self.flow.port.machine;
        let blocks = env.state().network().blocks().clone();
        let mut ids = || env.state().network().next_ipv4_id(machine);
        if !self.socket.accepts(&mut self.cx, &ip_repr, &repr) {
            if self.closed_port == ClosedPort::Reset && flags & 4 == 0 {
                let (ip, tcp) = stcp::Socket::rst_reply(&ip_repr, &repr);
                let _ = self
                    .output
                    .emit_with(ip, tcp, None, &mut ids, Some(&blocks));
            }
            return;
        }
        let before = self.socket.state();
        let tcp = TcpPacket::new_unchecked(t);
        let start = ip.payload.start + usize::from(tcp.header_len());
        let payload = packet.slice(start..start + repr.payload.len());
        // The socket's reply waits for the listener's answer, when the
        // segment completes a handshake it has a say in: a connection it
        // refuses or drops sends nothing of its own.
        let mut reply = self
            .socket
            .process(&mut self.cx, &ip_repr, &repr, tcp.options(), &payload);
        // A RST in SYN-RECEIVED sends a socket that listened back to
        // LISTEN. This socket is one accepted connection's, so the
        // connection is over.
        if self.socket.state() == TcpState::Listen {
            self.socket.abort();
        }
        let after = self.socket.state();
        let completed = before == TcpState::SynReceived
            && !matches!(after, TcpState::SynReceived | TcpState::Closed);
        // The listener's answer says whether it takes the connection whose
        // handshake this ACK completed. One it refuses or drops is
        // forgotten without a word of its own, and its stack never runs
        // again: the program never hears of it.
        let said = match self.handshaking.as_mut() {
            Some(handshaking) if completed => handshaking.completed::<S, O>(
                env.state(),
                &self.flow.port,
                self.remote,
                segment_options(t),
                repr.payload.len(),
            ),
            _ => AckSaid::Take(None),
        };
        let options = match said {
            AckSaid::Take(options) => options,
            refused => return self.refuse_handshake(env, &ip_repr, &repr, refused),
        };
        // The handshake of a connection a machine accepted is done: the
        // program that listens hears of it now. Its ring waits in the
        // program's inbox, and so counts on the program's node, for as long
        // as the connection waits to be taken. A program with no room for
        // one more has the connection refused with a RST.
        if completed && let Some((accepted, ring)) = env.state().network().established(&self.flow) {
            if env.send(ring, Packet::new(Vec::new())).is_err() {
                return self.refuse_handshake(env, &ip_repr, &repr, AckSaid::Reset(Vec::new()));
            }
            env.state().network().queue_accepted(accepted);
            // What the program takes the connection through, if anything,
            // goes to it in the step of the ring that tells it.
            self.wake.established(env, &accepted);
        }
        if let Some((ip, tcp)) = reply {
            let mut ids = || env.state().network().next_ipv4_id(machine);
            let _ = self
                .output
                .emit_with(ip, tcp, None, &mut ids, Some(&blocks));
        }
        // The reply was written before the answer's options, so it goes
        // before them.
        if let Some(options) = options {
            let irs = self
                .handshaking
                .as_ref()
                .expect("only an answer gives options")
                .handshake()
                .irs;
            self.socket.set_segment_options(options);
            self.socket
                .process_handshake_data(irs.wrapping_add(1), tcp.options());
        }
        if flags & 1 != 0
            && before != after
            && matches!(
                after,
                TcpState::CloseWait | TcpState::Closing | TcpState::TimeWait
            )
        {
            // An accepted FIN is acknowledged at once.
            self.socket.set_ack_delay(None);
        }
    }

    /// Gives up the connection whose handshake the segment `repr` completed,
    /// as `refused` says: with a RST in answer to it, or without a word. Its
    /// stack never runs again, and the program never hears of it.
    fn refuse_handshake<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
        refused: AckSaid<O>,
    ) {
        if let AckSaid::Reset(options) = refused {
            let machine = self.flow.port.machine;
            let blocks = env.state().network().blocks().clone();
            let mut ids = || env.state().network().next_ipv4_id(machine);
            let (ip, tcp) = stcp::Socket::rst_reply_with(ip_repr, repr, &options);
            let _ = self
                .output
                .emit_with(ip, tcp, None, &mut ids, Some(&blocks));
        }
        self.socket.forget();
        self.closed = true;
        self.broken = true;
    }

    /// The next event for the stack: one it refused, what the socket took
    /// of its writes, the peer's bytes, their end, or the reset.
    fn next_event(&mut self) -> Option<StreamEvent> {
        if let Some(event) = self.up.take() {
            return Some(event);
        }
        if self.written > 0 {
            return Some(StreamEvent::Written(std::mem::take(&mut self.written)));
        }
        if self.reset_up {
            return None;
        }
        match self.socket.pop(DATA_MAX) {
            Ok(Some(chunk)) => Some(StreamEvent::Data(chunk)),
            Ok(None) => None,
            Err(stcp::RecvError::Finished) if !self.ended_up => {
                self.ended_up = true;
                Some(StreamEvent::Ended)
            }
            Err(_) if self.socket.state() == TcpState::Closed => {
                self.reset_up = true;
                Some(StreamEvent::Reset)
            }
            Err(_) => None,
        }
    }

    /// Offers the stack what came up. Returns whether anything moved.
    fn feed<S, P>(&mut self, env: &mut Env<'_, S, P>) -> Result<bool, Broken>
    where
        W: ConnectionWake<S, P>,
    {
        let mut moved = false;
        while let Some(event) = self.next_event() {
            match self.call(env, |stack, env| stack.on_event(env, event)) {
                Ok(Admit::Taken | Admit::Closed(_)) => moved = true,
                Ok(Admit::Partial(rest)) => {
                    self.up = Some(rest);
                    moved = true;
                }
                Ok(Admit::Blocked(event)) => {
                    self.up = Some(event);
                    break;
                }
                Err(_) => return Err(Broken),
            }
        }
        Ok(moved)
    }

    /// Fires the stack's timers that are due and advances it until nothing
    /// moves. Returns whether anything moved.
    fn run<S, P>(&mut self, env: &mut Env<'_, S, P>) -> Result<bool, Broken>
    where
        W: ConnectionWake<S, P>,
    {
        let now = env.now();
        let mut moved = false;
        for _ in 0..STEPS {
            let due = self.timers.take_due(now);
            let step = self.call(env, |stack, env| {
                if let Some(timer) = due {
                    stack.on_timer(env, timer)?;
                }
                Ok::<_, C::Error>(stack.advance(env)? || due.is_some())
            });
            match step {
                Ok(true) => moved = true,
                Ok(false) => break,
                Err(_) => return Err(Broken),
            }
        }
        // A timer armed for a time not later than now ends the stack.
        if self.timers.take_refused().is_some() {
            return Err(Broken);
        }
        if self.stack.is_terminal() {
            self.timers.clear();
        }
        Ok(moved)
    }

    /// Hands the stack's commands to the socket: as much of each write as
    /// the send buffer has room for, charged to the node first, then its
    /// end or its reset. Returns whether anything moved.
    fn drain<S, P>(&mut self, env: &mut Env<'_, S, P>) -> bool
    where
        W: ConnectionWake<S, P>,
    {
        let mut moved = false;
        loop {
            let command = match self.down.take() {
                Some(command) => command,
                None => match self.call(env, |stack, env| stack.take_command(env)) {
                    Some(command) => command,
                    None => return moved,
                },
            };
            match command {
                StreamCommand::Write(mut chunk) => {
                    // The write is the connection's from here, wherever it
                    // waits, so its own budget pays for it, and what it
                    // holds counts it. Bytes it pays for already stay as
                    // they are.
                    if !chunk.repay(&self.budget) {
                        unreachable!("a connection's own budget has no limit");
                    }
                    // As much as the send buffer has room for, as a piece
                    // of the chunk; the rest waits for the peer's ACKs.
                    let room = self.socket.send_capacity() - self.socket.send_queue();
                    let n = chunk.len().min(room);
                    if n == 0 && !chunk.is_empty() {
                        self.down = Some(StreamCommand::Write(chunk));
                        return moved;
                    }
                    // The write waits here, counted, until its node has
                    // room for it.
                    if self.charges_first() && !self.charges.cover(env, self.holds()) {
                        self.down = Some(StreamCommand::Write(chunk));
                        return moved;
                    }
                    let whole = n == chunk.len();
                    let head = if whole {
                        std::mem::take(&mut chunk)
                    } else {
                        chunk.slice(0..n)
                    };
                    let handshaking = matches!(
                        self.socket.state(),
                        TcpState::SynSent | TcpState::SynReceived
                    );
                    match self.socket.push(head) {
                        Ok(()) => {
                            if !whole {
                                chunk.advance(n);
                            }
                            self.written += n as u64;
                            moved |= n > 0;
                        }
                        // The connection may not send any more: the bytes
                        // go nowhere, and the stack hears of it as the
                        // socket closes.
                        Err((stcp::SendError::InvalidState, _)) if !handshaking => {
                            moved = true;
                            continue;
                        }
                        // A block to gather it was refused, or the
                        // handshake is not done yet, as for a connection
                        // accepted in SYN-RECEIVED: it waits.
                        Err((_, head)) => {
                            if whole {
                                chunk = head;
                            }
                            self.down = Some(StreamCommand::Write(chunk));
                            return moved;
                        }
                    }
                    if !chunk.is_empty() {
                        self.down = Some(StreamCommand::Write(chunk));
                        return moved;
                    }
                }
                StreamCommand::End => {
                    self.shut = true;
                    moved = true;
                }
                StreamCommand::Reset => {
                    self.socket.abort();
                    self.closed = true;
                    moved = true;
                }
                StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => {
                    match never {}
                }
            }
        }
    }

    /// Moves bytes between the socket and the stack, and steps the stack's
    /// work, until nothing moves, or its rounds run out: then it returns
    /// true, as it has more to do.
    fn drive<S, P>(&mut self, env: &mut Env<'_, S, P>) -> Result<bool, Broken>
    where
        C::Work: LayerWork<S, P, Output = C::Done>,
        W: ConnectionWake<S, P>,
    {
        for _ in 0..ROUNDS {
            let mut moved = self.feed(env)?;
            moved |= self.run(env)?;
            moved |= self.work(env)?;
            moved |= self.drain(env);
            if !moved {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Takes the stack's new work and steps all of its work once, giving
    /// each result back to the stack. Returns whether anything moved.
    fn work<S, P>(&mut self, env: &mut Env<'_, S, P>) -> Result<bool, Broken>
    where
        C::Work: LayerWork<S, P, Output = C::Done>,
        W: ConnectionWake<S, P>,
    {
        if self.stack.is_terminal() {
            return Ok(false);
        }
        let mut works = std::mem::take(&mut self.works);
        let stack = &mut self.stack;
        let took = works.take(env, || stack.take_work());
        let stepped = works.step(env, |env, done| {
            self.call(env, |stack, env| stack.on_done(env, done))
        });
        self.works = works;
        match stepped {
            Ok(finished) => Ok(took || finished),
            Err(_) => Err(Broken),
        }
    }

    /// Closes the socket as the stack asks. Its FIN goes once every byte
    /// it wrote is acknowledged. A stack that is done with the connection
    /// closes it, with a FIN after what it wrote, or a RST when bytes it
    /// never read are left, as `close(2)` does. One left in FIN-WAIT-2 is
    /// forgotten after the orphan timeout without a word, since the peer
    /// may never send its FIN.
    fn settle(&mut self, now: Instant) {
        if self.shut && !self.closed && self.socket.send_queue() == 0 {
            self.closed = true;
            self.socket.close();
        }
        if !(self.broken || self.stack.is_terminal()) {
            return;
        }
        if !self.closed {
            self.closed = true;
            if self.up.is_some() || self.socket.recv_queue() > 0 {
                self.socket.abort();
            } else {
                self.socket.close();
            }
        }
        if self.socket.state() != TcpState::FinWait2 {
            self.gives_up = None;
            return;
        }
        let at = *self.gives_up.get_or_insert(now + self.orphan_timeout);
        self.given_up |= at <= now;
    }

    /// Has the socket send what is due of `mode`'s traffic, one segment at
    /// most: whether the output took it, and whether a segment was written.
    fn dispatch<S: Network, P>(
        &mut self,
        mode: stcp::DispatchMode,
        env: &mut Env<'_, S, P>,
    ) -> (Result<(), ()>, bool) {
        let machine = self.flow.port.machine;
        let blocks = env.state().network().blocks().clone();
        let mut ids = || env.state().network().next_ipv4_id(machine);
        let mut emitted = false;
        let output = &mut self.output;
        let sent = self
            .socket
            .dispatch(&mut self.cx, mode, |_, (ip, tcp, piece)| {
                output.emit_with(ip, tcp, piece, &mut ids, Some(&blocks))?;
                emitted = true;
                Ok(())
            });
        (sent, emitted)
    }

    /// Writes every segment the socket has to send, while the output has
    /// room, with IPv4 identifications from the machine's counter when it
    /// shares one, marking congestion for the peer while it is echoed.
    fn egress<S: Network, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        O: SegmentsIn<S>,
    {
        loop {
            let (sent, mut emitted) = self.dispatch(stcp::DispatchMode::All, env);
            // Data may wait for memory while an ACK or a probe still leaves.
            if sent.is_err() && self.output.waiting_data() && !self.output.full() {
                emitted |= self.dispatch(stcp::DispatchMode::Control, env).1;
            }
            if !emitted {
                break;
            }
        }
        let (echo, local, remote) = (self.ecn && self.congestion_echo, self.local, self.remote);
        let (handshaking, port) = (&mut self.handshaking, self.flow.port);
        self.output.ready_sent(|packet| {
            // Every segment but a RST echoes the congestion.
            if echo
                && let Some(ip) = Header::parse_whole(packet)
                && packet[ip.payload.start + 13] & 0x04 == 0
            {
                echo_congestion(packet, ip.payload, local.ip(), remote.ip());
            }
            // The listener's answer sees each SYN-ACK sent again.
            if let Some(handshaking) = handshaking {
                handshaking.sent::<S, O>(packet, env.state(), &port);
            }
        });
    }

    /// When the connection next needs time: the earliest of its socket's
    /// next time, its stack's timers and the end of its wait in
    /// FIN-WAIT-2. A socket that has something to send now waits for the
    /// room it lacked instead, which readies the proc when it comes.
    fn next(&mut self, now: Instant) -> Option<Instant> {
        let mode = if self.output.waiting_data() {
            stcp::DispatchMode::Control
        } else {
            stcp::DispatchMode::All
        };
        let socket = match self.socket.poll_at(&mut self.cx, mode) {
            PollAt::Ingress | PollAt::Now => None,
            PollAt::Time(at) => Some(unsmol(at)),
        };
        [socket, self.timers.next(), self.gives_up]
            .into_iter()
            .flatten()
            .filter(|&at| at > now)
            .min()
    }

    /// Whether the connection is over: its socket closed or forgotten in
    /// FIN-WAIT-2, its stack done, and every segment it sent posted.
    fn over(&self) -> bool {
        let socket = self.given_up || self.socket.state() == TcpState::Closed;
        let stack = self.broken || self.reset_up || self.stack.is_terminal();
        socket && stack && !self.output.holds()
    }
}

/// An event for a fork of a connection: its bytes copied and charged to
/// `budget`, the fork's, sharing nothing with the original's.
fn fork_event(event: &StreamEvent, budget: &Budget) -> StreamEvent {
    match event {
        StreamEvent::Data(chunk) => StreamEvent::Data(copy(chunk, budget)),
        StreamEvent::Written(n) => StreamEvent::Written(*n),
        StreamEvent::Ended => StreamEvent::Ended,
        StreamEvent::Reset => StreamEvent::Reset,
        StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match *never {},
    }
}

/// A command for a fork of a connection, as [`fork_event`] makes an event.
fn fork_command(command: &StreamCommand, budget: &Budget) -> StreamCommand {
    match command {
        StreamCommand::Write(chunk) => StreamCommand::Write(copy(chunk, budget)),
        StreamCommand::End => StreamCommand::End,
        StreamCommand::Reset => StreamCommand::Reset,
        StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => match *never {},
    }
}

/// A copy of `chunk` charged to `budget`, a fork's own, which has no limit.
fn copy(
    chunk: &fictionet::stdlib::layer::Chunk,
    budget: &Budget,
) -> fictionet::stdlib::layer::Chunk {
    fictionet::stdlib::layer::Chunk::copy_of(budget, chunk)
        .expect("a fork's own budget has no limit")
}

/// A fork of the connection goes its own way from here: its socket, its
/// stack and what waits between them are copies, in a budget and a pool
/// of its own, and its random stream draws what the original's would
/// next. Its charges are the fork's, made with the forked world's counts,
/// so nothing it does changes the room the original has.
impl<C, O, W> Fork for ConnectionProc<C, O, W>
where
    C: Layer + Fork,
    C::Timer: Fork,
    C::Work: Fork,
    O: Fork,
    W: Fork,
{
    fn fork(&self) -> ConnectionProc<C, O, W> {
        let c = &*self.0;
        let (budget, pool) = own_blocks();
        // The context reads the original's clock exactly, before the start
        // of the world's time too, as a copy read relative to now does.
        let mut cx = c.sequences.context(c.local.ip(), unsmol(c.cx.now()));
        cx.set_now(c.cx.now());
        ConnectionProc(Box::new(Connection {
            socket: c.socket.fork_in(budget.clone(), &pool),
            cx,
            sequences: c.sequences.clone(),
            local: c.local,
            remote: c.remote,
            flow: c.flow,
            from_net: c.from_net,
            post: c.post,
            to_net: c.to_net,
            ecn: c.ecn,
            congestion_echo: c.congestion_echo,
            closed_port: c.closed_port,
            ignore_malformed_options: c.ignore_malformed_options,
            orphan_timeout: c.orphan_timeout,
            gives_up: c.gives_up,
            output: c.output.fork_for_connection(),
            stack: c.stack.fork_into(&budget),
            timers: c.timers.fork(),
            up: (c.up.as_ref()).map(|event| fork_event(event, &budget)),
            down: (c.down.as_ref()).map(|command| fork_command(command, &budget)),
            works: c.works.fork_into(&budget),
            written: c.written,
            ended_up: c.ended_up,
            reset_up: c.reset_up,
            shut: c.shut,
            closed: c.closed,
            broken: c.broken,
            given_up: c.given_up,
            entropy: c.entropy.fork(),
            budget,
            charges: c.charges.fork(),
            wake: c.wake.fork(),
            handshaking: c.handshaking.fork(),
            #[cfg(feature = "explore")]
            mutation: c.mutation,
        }))
    }
}

/// What decides how an event held for the stack goes on: its kind, its
/// bytes and its count.
#[cfg(feature = "explore")]
fn event_key(event: &Option<StreamEvent>) -> Option<(u8, &[u8], u64)> {
    event.as_ref().map(|event| match event {
        StreamEvent::Data(chunk) => (0, &chunk[..], 0),
        StreamEvent::Written(n) => (1, &[][..], *n),
        StreamEvent::Ended => (2, &[][..], 0),
        StreamEvent::Reset => (3, &[][..], 0),
        StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match *never {},
    })
}

/// What decides how a command waiting for the socket goes on: its kind
/// and its bytes.
#[cfg(feature = "explore")]
fn command_key(command: &Option<StreamCommand>) -> Option<(u8, &[u8])> {
    command.as_ref().map(|command| match command {
        StreamCommand::Write(chunk) => (0, &chunk[..]),
        StreamCommand::End => (1, &[][..]),
        StreamCommand::Reset => (2, &[][..]),
        StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => match *never {},
    })
}

/// The world's now in a rebased proc's socket count, where the rebase puts
/// it at zero.
#[cfg(feature = "explore")]
fn key_now() -> smoltcp::time::Instant {
    smoltcp::time::Instant::from_micros(0)
}

/// Two connection procs are equal when they go on the same: the same
/// socket, read relative to the world's now, so they compare as read from
/// a rebased world (see the [`Rebase`](fictionet::world::Rebase) below);
/// the same ends, flow and settings; the same segments unposted; the same
/// stack, timers, work and what waits between the stack and the socket;
/// the same flags, random stream, bytes drawn on their own budget, and
/// charges. The machine's key for initial sequence numbers is not read:
/// it is the same for every connection of a machine, and a connection
/// whose handshake is done draws no more from it.
///
/// A socket with a timestamp clock has no state relative to a time, so
/// this panics on one: see [`stcp::Socket::explore_state`].
#[cfg(feature = "explore")]
impl<C, O, W> PartialEq for ConnectionProc<C, O, W>
where
    C: Layer + PartialEq,
    C::Work: PartialEq,
    O: stcp::SegmentOptions,
{
    fn eq(&self, other: &ConnectionProc<C, O, W>) -> bool {
        let (a, b) = (&*self.0, &*other.0);
        a.socket.explore_state(key_now()) == b.socket.explore_state(key_now())
            && a.local == b.local
            && a.remote == b.remote
            && a.flow == b.flow
            && a.from_net == b.from_net
            && a.post == b.post
            && a.to_net == b.to_net
            && a.ecn == b.ecn
            && a.congestion_echo == b.congestion_echo
            && a.closed_port == b.closed_port
            && a.ignore_malformed_options == b.ignore_malformed_options
            && a.orphan_timeout == b.orphan_timeout
            && a.gives_up == b.gives_up
            && a.output == b.output
            && a.stack == b.stack
            && a.timers == b.timers
            && event_key(&a.up) == event_key(&b.up)
            && command_key(&a.down) == command_key(&b.down)
            && a.works == b.works
            && a.written == b.written
            && a.ended_up == b.ended_up
            && a.reset_up == b.reset_up
            && a.shut == b.shut
            && a.closed == b.closed
            && a.broken == b.broken
            && a.given_up == b.given_up
            && a.entropy == b.entropy
            && a.budget.used() == b.budget.used()
            && a.charges == b.charges
            && a.mutation == b.mutation
    }
}

#[cfg(feature = "explore")]
impl<C, O, W> Eq for ConnectionProc<C, O, W>
where
    C: Layer + Eq,
    C::Work: Eq,
    O: stcp::SegmentOptions,
{
}

#[cfg(feature = "explore")]
impl<C, O, W> std::hash::Hash for ConnectionProc<C, O, W>
where
    C: Layer + std::hash::Hash,
    C::Timer: std::hash::Hash,
    C::Work: std::hash::Hash,
    O: stcp::SegmentOptions,
{
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let c = &*self.0;
        c.socket.explore_state(key_now()).hash(state);
        c.flow.hash(state);
        c.from_net.hash(state);
        c.post.hash(state);
        c.to_net.hash(state);
        c.gives_up.hash(state);
        c.output.hash(state);
        c.stack.hash(state);
        c.timers.hash(state);
        event_key(&c.up).hash(state);
        command_key(&c.down).hash(state);
        c.works.hash(state);
        c.written.hash(state);
        (
            c.ended_up, c.reset_up, c.shut, c.closed, c.broken, c.given_up,
        )
            .hash(state);
        c.entropy.hash(state);
        c.budget.used().hash(state);
        c.charges.hash(state);
        c.mutation.hash(state);
    }
}

/// Its ends, its times, its charges' node and its stack's and work's own
/// go to the basis. The socket counts time in microseconds from the
/// world's start, which has no room for the basis's far origin, so its
/// instants and its context's clock move in its own count instead: the
/// world's now reads as zero there, as it reads as the origin in the
/// world's.
#[cfg(feature = "explore")]
impl<C, O, W> fictionet::world::Rebase for ConnectionProc<C, O, W>
where
    C: Layer + fictionet::world::Rebase,
    C::Work: fictionet::world::Rebase,
    O: stcp::SegmentOptions,
{
    fn rebase(&mut self, basis: &mut fictionet::world::Basis) {
        let c = &mut *self.0;
        // How long before the world's now the proc last stepped.
        let stepped = unsmol(c.cx.now());
        let mut rebased = stepped;
        basis.time(&mut rebased);
        let origin = fictionet::world::Basis::origin().since_start().as_micros();
        let before = (origin as i128 - rebased.since_start().as_micros() as i128) as i64;
        let now = c.cx.now().total_micros() + before;
        let shift = |at: smoltcp::time::Instant| {
            smoltcp::time::Instant::from_micros(at.total_micros() - now)
        };
        c.socket.shift_times(shift);
        c.cx.set_now(shift(c.cx.now()));
        c.from_net.rebase(basis);
        c.post.rebase(basis);
        c.to_net.rebase(basis);
        c.gives_up.rebase(basis);
        c.stack.rebase(basis);
        c.timers.rebase(basis);
        c.works.rebase(basis);
        c.charges.rebase(basis);
    }
}

#[cfg(test)]
mod tests {
    use crate::world::Turn;

    use std::convert::Infallible;
    use std::net::{IpAddr, Ipv4Addr};

    use fictionet::stdlib::layer::{Audit, Chunk};
    use fictionet::stdlib::network::tcp::{Answered, NoSegments, Wire};
    use fictionet::stdlib::network::{MachineId, NetState, Port, Protocol};
    use fictionet::stdlib::{Proc, Procs};
    use fictionet::world::World;
    use fictionet::{Seed, SeededEntropy};

    use super::super::engine::new_socket;
    use super::*;

    /// The clients' address, and the servers'.
    const CLIENT: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
    const SERVER: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2));
    /// The port of the server whose echo the tests read.
    const ECHO_PORT: u16 = 7;
    /// What a talking client says, one message after the echo of the last.
    const SAID: [&[u8]; 2] = [b"one", b"two"];
    /// Each socket's receive and send buffer, and each inbox's room.
    const BUFFER: usize = 64 * 1024;
    /// What a node with no limit to speak of holds.
    const UNLIMITED: usize = usize::MAX / 4;

    /// What one side of a test connection does.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Audit, Fork)]
    enum Role {
        /// Says each of [`SAID`] once the echo of the one before is back,
        /// then ends its side.
        Talk,
        /// Echoes every byte, and ends its side when the peer does.
        Echo,
        /// Writes this many bytes, and never ends.
        Flood(usize),
        /// Writes this many bytes, ends its side, and reads what the peer
        /// sends until the peer ends.
        Send(usize),
        /// Takes no byte the peer sends.
        Hoard,
        /// Takes every byte the peer sends, and keeps it.
        Keep,
        /// Makes a kilobyte of its own every millisecond, and keeps it,
        /// whatever the peer sends.
        Grow,
    }

    /// The stack above a test connection. It is done once it has ended
    /// its side and heard the peer's end, or a reset.
    #[derive(Audit, Fork)]
    struct Peer {
        role: Role,
        /// Every byte heard, in order.
        heard: Vec<u8>,
        /// Bytes to send.
        out: Vec<u8>,
        /// A talker's next message, and whether it waits for an echo.
        next: usize,
        waiting: bool,
        ended_out: bool,
        ended_in: bool,
        reset: bool,
        /// What a keeper read, in the chunks it came in: charged to the
        /// connection's own budget for as long as it keeps them.
        kept: Vec<Chunk>,
        /// A grower armed its timer.
        armed: bool,
    }

    impl Peer {
        fn new(role: Role) -> Peer {
            Peer {
                role,
                heard: Vec::new(),
                out: Vec::new(),
                next: 0,
                waiting: false,
                ended_out: false,
                ended_in: false,
                reset: false,
                kept: Vec::new(),
                armed: false,
            }
        }
    }

    impl Layer for Peer {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            match event {
                StreamEvent::Data(bytes) if self.role == Role::Keep => {
                    self.kept.push(bytes);
                    return Ok(Admit::Taken);
                }
                StreamEvent::Data(_) if self.role == Role::Hoard => {
                    return Ok(Admit::Blocked(event));
                }
                StreamEvent::Data(bytes) => {
                    self.heard.extend_from_slice(&bytes);
                    match self.role {
                        Role::Echo => self.out.extend_from_slice(&bytes),
                        Role::Talk if self.heard.len() == SAID[..=self.next].concat().len() => {
                            self.next += 1;
                            self.waiting = false;
                        }
                        _ => {}
                    }
                }
                StreamEvent::Ended => self.ended_in = true,
                StreamEvent::Reset => self.reset = true,
                StreamEvent::Written(_) => {}
                StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => {
                    match never {}
                }
            }
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Option<StreamCommand> {
            match self.role {
                Role::Talk if !self.waiting && self.next < SAID.len() => {
                    self.waiting = true;
                    self.out.extend_from_slice(SAID[self.next]);
                }
                Role::Flood(bytes) if !self.ended_out => {
                    // Its one write, after which it says nothing more.
                    self.ended_out = true;
                    self.out = vec![0; bytes];
                }
                Role::Send(bytes) if self.next == 0 => {
                    self.next = 1;
                    self.out = (0..bytes).map(|i| i as u8).collect();
                }
                _ => {}
            }
            if !self.out.is_empty() {
                let bytes = std::mem::take(&mut self.out);
                return Some(StreamCommand::Write(Chunk::unpaid(bytes)));
            }
            let said_all = match self.role {
                Role::Talk => self.next == SAID.len(),
                Role::Echo => self.ended_in,
                Role::Send(_) => self.next == 1,
                Role::Flood(_) | Role::Hoard | Role::Keep | Role::Grow => false,
            };
            if said_all && !self.ended_out && !self.reset {
                self.ended_out = true;
                return Some(StreamCommand::End);
            }
            None
        }

        /// A grower arms its timer the first time it is advanced.
        fn advance(&mut self, env: &mut LayerEnv<'_, Infallible>) -> Result<bool, Infallible> {
            if self.role != Role::Grow || self.armed {
                return Ok(false);
            }
            self.armed = true;
            let _ = env.arm((), env.now() + Duration::from_millis(1));
            // Arming is no change.
            Ok(false)
        }

        /// A grower makes a kilobyte of its own, charged to its stack's
        /// budget, and arms its timer again.
        fn on_timer(
            &mut self,
            env: &mut LayerEnv<'_, Infallible>,
            (): (),
        ) -> Result<(), Infallible> {
            let grown = Chunk::copy_of(env.budget(), &[0; 1024])
                .expect("a connection's own budget has no limit");
            self.kept.push(grown);
            let _ = env.arm((), env.now() + Duration::from_millis(1));
            Ok(())
        }

        fn take_event(&mut self) -> Option<Infallible> {
            None
        }

        fn is_terminal(&self) -> bool {
            match self.role {
                Role::Talk | Role::Echo | Role::Send(_) => {
                    self.reset || (self.ended_out && self.ended_in)
                }
                Role::Flood(_) | Role::Hoard | Role::Keep | Role::Grow => self.reset,
            }
        }
    }

    /// Hands the segment `from` has to send, if any, to `to`, during a
    /// handshake, where no segment has a reply sent at once.
    fn hand_over<O: stcp::SegmentOptions>(
        from: &mut stcp::Socket<O>,
        from_cx: &mut smoltcp::iface::Context,
        to: &mut stcp::Socket<O>,
        to_cx: &mut smoltcp::iface::Context,
    ) {
        let _ = from.dispatch(from_cx, stcp::DispatchMode::All, |_, (ip, tcp, _)| {
            assert!(to.accepts(to_cx, &ip, &tcp));
            assert!(
                to.process(to_cx, &ip, &tcp, &[], &Chunk::default())
                    .is_none()
            );
            Ok::<_, ()>(())
        });
    }

    /// One side of a connection whose handshake is done: its socket, with
    /// the budget its stores take blocks from.
    struct Side<O = NoSegments> {
        socket: stcp::Socket<O>,
        budget: Budget,
    }

    /// The client's and the server's side of a connection from `client`
    /// to `server` whose handshake is done, at `now`.
    fn established<O: stcp::SegmentOptions>(
        sequences: &Sequences,
        client: SocketAddr,
        server: SocketAddr,
        now: Instant,
    ) -> (Side<O>, Side<O>) {
        let side = || {
            let (budget, pool) = own_blocks();
            let socket = new_socket(BUFFER, &budget, &pool).with_options::<O>(None);
            Side { socket, budget }
        };
        let (mut c, mut s) = (side(), side());
        let mut client_cx = sequences.context(client.ip(), now);
        let mut server_cx = sequences.context(server.ip(), now);
        s.socket.listen(server.port()).unwrap();
        c.socket.connect(&mut client_cx, server, client).unwrap();
        // SYN, SYN-ACK, ACK.
        for _ in 0..3 {
            hand_over(&mut c.socket, &mut client_cx, &mut s.socket, &mut server_cx);
            hand_over(&mut s.socket, &mut server_cx, &mut c.socket, &mut client_cx);
        }
        assert_eq!(c.socket.state(), TcpState::Established);
        assert_eq!(s.socket.state(), TcpState::Established);
        (c, s)
    }

    /// The flow of a connection from `local` to `remote` on `machine`.
    fn flow(machine: MachineId, local: SocketAddr, remote: SocketAddr) -> Flow {
        Flow {
            port: Port {
                machine,
                protocol: Protocol::Tcp,
                number: local.port(),
            },
            local: local.ip(),
            remote,
        }
    }

    /// The parts of the proc of `side`, from `local` to `remote` on
    /// `machine`, posting its segments to `to_net`.
    fn parts<C, O>(
        side: Side<O>,
        (local, remote): (SocketAddr, SocketAddr),
        machine: MachineId,
        to_net: LinkEnd,
        sequences: &Sequences,
        stack: C,
    ) -> Parts<C, O> {
        Parts {
            socket: side.socket,
            sequences: sequences.clone(),
            local,
            remote,
            flow: flow(machine, local, remote),
            to_net,
            ecn: false,
            settings: Settings::default(),
            wire: Wire::default(),
            stack,
            entropy: Stream::new(Seed::from_u64(u64::from(local.port()))),
            budget: side.budget,
            handshaking: None,
        }
    }

    /// The flow a segment belongs to, by its destination, on the machine
    /// with that address.
    fn flow_of(packet: &Packet, machines: &[(IpAddr, MachineId)]) -> Option<Flow> {
        let ip = Header::parse_whole(packet)?;
        let (_, machine) = machines.iter().find(|(addr, _)| *addr == ip.dst)?;
        let t = &packet[ip.payload];
        let local = SocketAddr::new(ip.dst, u16::from_be_bytes([t[2], t[3]]));
        let remote = SocketAddr::new(ip.src, u16::from_be_bytes([t[0], t[1]]));
        Some(flow(*machine, local, remote))
    }

    /// The source port and payload of a TCP segment.
    fn payload(packet: &Packet) -> (u16, &[u8]) {
        let ip = Header::parse_whole(packet).expect("a whole packet");
        let t = &packet[ip.payload];
        let from = u16::from_be_bytes([t[0], t[1]]);
        (from, &t[usize::from(t[12] >> 4) * 4..])
    }

    /// A world that forks, with two machines on one cable.
    #[derive(Fork)]
    struct Lan {
        network: NetState,
        machines: [(IpAddr, MachineId); 2],
        /// The post end of the cable's inbox, once the cable made it.
        to_net: Option<LinkEnd>,
        /// The cable drops every packet.
        cut: bool,
        /// The payload of every segment the echo server sent, in order.
        from_echo: Vec<u8>,
        /// Every side the opener opened, and the opens refused.
        opened: Vec<Opened>,
        refused: Vec<InUse>,
        /// What the cable does to the first segments that carry bytes.
        hostile: Option<Hostile>,
        /// The segment the cable holds back to send after the next.
        held: Option<Packet>,
    }

    /// One side of a connection the opener opened.
    #[derive(Clone, Copy, Debug, Fork)]
    struct Opened {
        flow: Flow,
        proc: ProcId,
        node: BudgetId,
    }

    /// A move of a cable that misbehaves, made once, on the first segments
    /// that carry bytes.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
    enum Hostile {
        /// Delivers the first such segment after the second.
        Reorder,
        /// Answers the first such segment with a RST forged in its
        /// receiver's name, then delivers it.
        ForgeReset,
    }

    impl Lan {
        fn new() -> Lan {
            let mut network = NetState::default();
            let machines = [
                (CLIENT, network.add_machine()),
                (SERVER, network.add_machine()),
            ];
            Lan {
                network,
                machines,
                to_net: None,
                cut: false,
                from_echo: Vec::new(),
                opened: Vec::new(),
                refused: Vec::new(),
                hostile: None,
                held: None,
            }
        }

        /// The machine with `addr`.
        fn machine(&self, addr: IpAddr) -> MachineId {
            let (_, machine) = self.machines.iter().find(|(a, _)| *a == addr).unwrap();
            *machine
        }

        /// The side the opener opened on `port` of the machine at `addr`.
        fn side(&self, addr: IpAddr, port: u16) -> Option<Opened> {
            let machine = self.machine(addr);
            (self.opened.iter())
                .find(|side| side.flow.port.machine == machine && side.flow.port.number == port)
                .copied()
        }
    }

    impl Network for Lan {
        fn network(&mut self) -> &mut NetState {
            &mut self.network
        }
    }

    /// One test connection: its ports and what each side does.
    #[derive(Clone, Copy, Debug, Fork)]
    struct Pair {
        client_port: u16,
        server_port: u16,
        client: Role,
        server: Role,
    }

    impl Pair {
        /// A client that talks to an echo server.
        const ECHO: Pair = Pair {
            client_port: 40_000,
            server_port: ECHO_PORT,
            client: Role::Talk,
            server: Role::Echo,
        };
    }

    /// Hands `packet` to the connection it is for, if one holds its flow.
    /// A segment the connection has no room for is dropped, and its peer
    /// sends it again.
    fn deliver(env: &mut Env<'_, Lan, Proc<OnCable>>, packet: Packet) {
        let lan = env.state();
        if let Some(flow) = flow_of(&packet, &lan.machines)
            && let Some(post) = lan.network.connection(&flow)
        {
            let _ = env.send(post, packet);
        }
    }

    /// The test world's own procs.
    #[derive(Fork)]
    enum Host {
        /// The cable between the two machines: it hands each segment
        /// posted to its inbox to the connection it is for.
        Cable(Option<LinkEnd>),
        /// Opens each of `pairs`, both sides with handshakes done, each
        /// side's proc in a node of its own under this one's, of `each`
        /// bytes for a server and of no limit to speak of for a client.
        /// With `twice`, it opens each server a second time on its flow.
        Open {
            pairs: Vec<Pair>,
            each: usize,
            twice: bool,
        },
        /// Makes a node of `limit` bytes, and an opener of `pairs` in it.
        Under {
            limit: usize,
            pairs: Vec<Pair>,
            each: usize,
        },
    }

    impl Step<Lan, Proc<OnCable>> for Host {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Lan, Proc<OnCable>>) -> Poll<()> {
            match self {
                Host::Cable(read) => {
                    let read = *read.get_or_insert_with(|| {
                        let (read, post) = env.inbox(None);
                        env.state().to_net = Some(post);
                        read
                    });
                    while let Ok(Some(packet)) = env.recv(read) {
                        let lan = env.state();
                        if lan.cut {
                            continue;
                        }
                        let (from, bytes) = payload(&packet);
                        if from == ECHO_PORT {
                            lan.from_echo.extend_from_slice(bytes);
                        }
                        if bytes.is_empty() {
                            deliver(env, packet);
                            continue;
                        }
                        match lan.hostile {
                            None => deliver(env, packet),
                            Some(Hostile::Reorder) => match lan.held.take() {
                                None => lan.held = Some(packet),
                                Some(first) => {
                                    lan.hostile = None;
                                    deliver(env, packet);
                                    deliver(env, first);
                                }
                            },
                            Some(Hostile::ForgeReset) => {
                                lan.hostile = None;
                                let ip = Header::parse_whole(&packet).expect("a whole packet");
                                let receiver = lan.machine(ip.dst);
                                let forged = super::super::refuse(env, receiver, &packet)
                                    .expect("a segment with bytes is not a RST");
                                deliver(env, forged);
                                deliver(env, packet);
                            }
                        }
                    }
                    Poll::Pending
                }
                Host::Open { pairs, each, twice } => {
                    let sequences = Sequences::new(&SeededEntropy::new(Seed::from_u64(7)));
                    let to_net = env.state().to_net.expect("the cable made its inbox");
                    let (client_machine, server_machine) =
                        (env.state().machine(CLIENT), env.state().machine(SERVER));
                    for pair in pairs.iter() {
                        let client = SocketAddr::new(CLIENT, pair.client_port);
                        let server = SocketAddr::new(SERVER, pair.server_port);
                        let (c, s) = established(&sequences, client, server, env.now());
                        let c = parts(
                            c,
                            (client, server),
                            client_machine,
                            to_net,
                            &sequences,
                            Peer::new(pair.client),
                        );
                        let node = env.child_budget(UNLIMITED);
                        let proc = open(env, node, BUFFER, c, ()).expect("the client's flow is free");
                        env.state().opened.push(Opened {
                            flow: flow(client_machine, client, server),
                            proc,
                            node,
                        });
                        let ends = (server, client);
                        let s = parts(
                            s,
                            ends,
                            server_machine,
                            to_net,
                            &sequences,
                            Peer::new(pair.server),
                        );
                        let node = env.child_budget(*each);
                        let id = open(env, node, BUFFER, s, ()).expect("the server's flow is free");
                        env.state().opened.push(Opened {
                            flow: flow(server_machine, server, client),
                            proc: id,
                            node,
                        });
                        if *twice {
                            let (_, again) = established(&sequences, client, server, env.now());
                            let again = parts(
                                again,
                                ends,
                                server_machine,
                                to_net,
                                &sequences,
                                Peer::new(pair.server),
                            );
                            let node = env.child_budget(*each);
                            let refused =
                                open(env, node, BUFFER, again, ()).expect_err("the flow is taken");
                            env.state().refused.push(refused);
                        }
                    }
                    Poll::Pending
                }
                Host::Under { limit, pairs, each } => {
                    let node = env.child_budget(*limit);
                    let opener = Host::Open {
                        pairs: std::mem::take(pairs),
                        each: *each,
                        twice: false,
                    };
                    env.spawn_in(node, Proc::Own(opener));
                    Poll::Pending
                }
            }
        }
    }

    /// The procs of a world of connections on a cable.
    struct OnCable;

    impl Procs for OnCable {
        type Own = Host;
        type Stack = Peer;
        type Segments = NoSegments;
        type Wake = ();
        type Socket = fictionet::stdlib::NoStack<fictionet::stdlib::layer::Datagrams<SocketAddr>>;
        type Element = fictionet::stdlib::network::net::Elem;
        type Machine = fictionet::stdlib::network::net::NoMachine;
    }

    /// A world with its cable, then the opener `opener`, each stepped once.
    fn lan(opener: Host) -> World<Lan, Proc<OnCable>> {
        let mut world: World<Lan, Proc<OnCable>> = World::new(Lan::new());
        world.spawn(None, Proc::Own(Host::Cable(None)));
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        world.spawn(None, Proc::Own(opener));
        world
    }

    /// Steps `world` to each time it asks for, until no proc waits for a
    /// time or the next time is past `until`.
    fn run_until(world: &mut World<Lan, Proc<OnCable>>, until: Instant) {
        while let Some(at) = world.deadline().filter(|&at| at <= until) {
            assert_eq!(world.step(at), Ok(Turn::Settled));
        }
    }

    /// The server side the opener opened on `port`.
    fn served(world: &World<Lan, Proc<OnCable>>, port: u16) -> Opened {
        (world.state().side(SERVER, port)).expect("the opener opened a server there")
    }

    /// Whether the server of the connection on `port` is live.
    fn live(world: &World<Lan, Proc<OnCable>>, port: u16) -> bool {
        world.part(served(world, port).proc).is_some()
    }

    /// What `node` holds: nothing once it is gone.
    fn node_used(world: &World<Lan, Proc<OnCable>>, node: BudgetId) -> usize {
        (world.view().nodes())
            .find(|n| n.id == node)
            .map_or(0, |n| n.used)
    }

    /// What the node of the server on `port` holds.
    fn used(world: &World<Lan, Proc<OnCable>>, port: u16) -> usize {
        node_used(world, served(world, port).node)
    }

    /// A fork of a connection whose stack keeps what it read pays for what
    /// its stack keeps with its own budget, as the original does.
    #[test]
    fn a_fork_pays_for_what_its_stack_keeps() {
        const PORT: u16 = 16;
        let mut world = lan(Host::Open {
            pairs: vec![Pair {
                client_port: 40_005,
                server_port: PORT,
                client: Role::Flood(8 * 1024),
                server: Role::Keep,
            }],
            each: UNLIMITED,
            twice: false,
        });
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        let fork = world.fork();
        let keeper = |world: &World<Lan, Proc<OnCable>>| match world
            .part(world.state().side(SERVER, PORT)?.proc)
        {
            Some(Proc::Connection(c)) => Some((c.0.stack.kept.len(), c.0.budget.used())),
            _ => None,
        };
        let (kept, used) = keeper(&world).expect("the keeper lives");
        assert!(kept > 0, "the keeper kept what it read");
        assert_eq!(keeper(&fork), Some((kept, used)));
    }

    #[test]
    fn a_fork_carries_both_live_connections_and_each_world_goes_its_own_way() {
        let echo = || {
            lan(Host::Open {
                pairs: vec![Pair::ECHO],
                each: UNLIMITED,
                twice: false,
            })
        };
        // The world, and a twin that no fork is made of.
        let (mut world, mut twin) = (echo(), echo());
        // The first message goes and comes back, one proc step at a time,
        // since a cable with no delay finishes the talk in one world step.
        for w in [&mut world, &mut twin] {
            w.advance(w.now()).unwrap();
            while w.state().from_echo != SAID[0] {
                let stepped = w.step_one().expect("a proc moves the talk on");
                assert_eq!(stepped.misstep, None);
            }
        }
        let mut fork = world.fork();

        // The fork's cable is cut: its talk stops with the second message
        // unanswered, and its connections stay, charging their own nodes.
        fork.state_mut().cut = true;
        while fork.step_one().is_some() {}
        let end = fork.now() + Duration::from_secs(600);
        run_until(&mut fork, end);
        assert_eq!(fork.state().from_echo, SAID[0]);
        assert!(live(&fork, ECHO_PORT));
        assert!(used(&fork, ECHO_PORT) > 0);

        // The original goes on as its twin does, step for step: nothing the
        // fork did changed it. It finishes, past TIME-WAIT, and gives both
        // flows back.
        for w in [&mut world, &mut twin] {
            while w.step_one().is_some() {}
        }
        let nodes = |w: &World<Lan, Proc<OnCable>>| w.view().nodes().collect::<Vec<_>>();
        assert_eq!(nodes(&world), nodes(&twin));
        run_until(&mut world, end);
        run_until(&mut twin, end);
        assert_eq!(nodes(&world), nodes(&twin));
        assert_eq!(world.state().from_echo, SAID.concat());
        assert!(!live(&world, ECHO_PORT));
        let (client, server) = (
            SocketAddr::new(CLIENT, Pair::ECHO.client_port),
            SocketAddr::new(SERVER, ECHO_PORT),
        );
        let lan = world.state();
        let flows = [
            flow(lan.machine(CLIENT), client, server),
            flow(lan.machine(SERVER), server, client),
        ];
        for flow in flows {
            assert_eq!(world.state().network.connection(&flow), None);
        }
    }

    #[test]
    fn a_second_proc_on_a_held_flow_is_refused_and_the_first_still_answers() {
        let mut world = lan(Host::Open {
            pairs: vec![Pair::ECHO],
            each: UNLIMITED,
            twice: true,
        });
        let end = world.now() + Duration::from_secs(600);
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        assert_eq!(world.state().refused.len(), 1);
        run_until(&mut world, end);
        assert_eq!(world.state().from_echo, SAID.concat());
        assert!(!live(&world, ECHO_PORT));
    }

    /// The proc of the server on `port`.
    fn server(world: &World<Lan, Proc<OnCable>>, port: u16) -> &ConnectionProc<Peer, NoSegments> {
        let Some(Proc::Connection(server)) = world.part(served(world, port).proc) else {
            panic!("the server on port {port} is a live connection proc");
        };
        server
    }

    #[test]
    fn a_connection_that_fills_its_node_waits_alone() {
        const HOARD_PORT: u16 = 9;
        const KEEP_PORT: u16 = 11;
        const EACH: usize = 16 * 1024;
        let flood = |client_port, server_port, server| Pair {
            client_port,
            server_port,
            client: Role::Flood(BUFFER),
            server,
        };
        let mut world = lan(Host::Under {
            limit: 1 << 20,
            pairs: vec![
                flood(40_001, HOARD_PORT, Role::Hoard),
                flood(40_002, KEEP_PORT, Role::Keep),
                Pair::ECHO,
            ],
            each: EACH,
        });
        let end = world.now() + Duration::from_secs(600);
        run_until(&mut world, end);
        // A server that leaves what it is sent in its socket, and one that
        // reads it and keeps it, each hold what their node has room for and
        // wait for more, every byte they keep charged there.
        for port in [HOARD_PORT, KEEP_PORT] {
            assert!(live(&world, port));
            let held = used(&world, port);
            assert!(
                held > 0 && held <= EACH,
                "port {port} holds {held} of {EACH}"
            );
            let server = server(&world, port);
            assert!(server.0.holds() <= server.0.charges.bytes());
        }
        // The keeper's bytes are its stack's, not its socket's: the node
        // stops it from reading all that was sent.
        let kept: usize = server(&world, KEEP_PORT)
            .stack()
            .kept
            .iter()
            .map(Chunk::len)
            .sum();
        assert!(kept > 0 && kept < BUFFER, "it kept {kept} of {BUFFER}");
        // The echo beside them under the same parent talks, closes and is
        // gone.
        assert_eq!(world.state().from_echo, SAID.concat());
        assert!(!live(&world, ECHO_PORT));
    }

    #[test]
    fn a_stack_that_grows_past_its_node_holds_past_its_charges_at_most_one_step() {
        const GROW_PORT: u16 = 13;
        const EACH: usize = 16 * 1024;
        /// What the grower makes in one step: one kilobyte, on one timer.
        const ONE_STEP: usize = 1024;
        let grow = Pair {
            client_port: 40_003,
            server_port: GROW_PORT,
            client: Role::Hoard,
            server: Role::Grow,
        };
        let mut world = lan(Host::Under {
            limit: 1 << 20,
            pairs: vec![grow],
            each: EACH,
        });
        // A second of the grower's timer, after every proc's step.
        let end = world.now() + Duration::from_secs(1);
        while let Some(at) = world.deadline().filter(|&at| at <= end) {
            world.advance(at).unwrap();
            while world.step_one().is_some() {
                if let Some(opened) = world.state().side(SERVER, GROW_PORT)
                    && let Some(Proc::Connection(grower)) = world.part(opened.proc)
                {
                    let past = grower.0.holds().saturating_sub(grower.0.charges.bytes());
                    assert!(past <= ONE_STEP, "it holds {past} bytes past its charges");
                }
            }
        }
        // Its node stopped it: it waits for room, having made no more than
        // its node holds and one step.
        let grower = server(&world, GROW_PORT);
        assert!(grower.0.charges.bytes() <= EACH);
        let grown = grower.stack().kept.len() * 1024;
        assert!(
            grown > 0 && grown <= EACH + ONE_STEP,
            "it made {grown} bytes"
        );
    }

    /// A write the socket has no room for waits in the proc, counted on the
    /// proc's own budget and charged to its node while it waits, whoever
    /// paid for its bytes before the stack handed it over: this stack's
    /// writes are paid by nothing.
    #[test]
    fn a_write_that_waits_for_room_is_charged_to_its_node() {
        const FLOOD_PORT: u16 = 15;
        let mut world = lan(Host::Open {
            pairs: vec![Pair {
                client_port: 40_004,
                server_port: FLOOD_PORT,
                client: Role::Hoard,
                server: Role::Flood(4 * BUFFER),
            }],
            each: UNLIMITED,
            twice: false,
        });
        let end = world.now() + Duration::from_secs(10);
        run_until(&mut world, end);
        let flooder = server(&world, FLOOD_PORT);
        let waiting = match &flooder.0.down {
            Some(StreamCommand::Write(chunk)) => chunk.len(),
            _ => 0,
        };
        // The hoarder reads nothing, so once its receive buffer and the
        // flooder's send buffer are full, the rest of the one write waits.
        assert!(waiting > 0, "the rest of the write waits in the proc");
        // What the proc counts as held is its own budget's: the waiting
        // bytes are on it beside the queued ones, and its node's charges
        // cover all of it.
        let queued = flooder.0.socket.send_queue();
        let counted = flooder.0.budget.used();
        assert!(
            counted >= queued + waiting,
            "its budget counts {counted} bytes for {queued} queued and {waiting} waiting"
        );
        let holds = flooder.0.holds();
        let charged = flooder.0.charges.bytes();
        assert!(
            charged >= holds,
            "its node is charged {charged} bytes for the {holds} it holds"
        );
        assert!(used(&world, FLOOD_PORT) >= charged);
    }

    /// What the client of the hostile tests sends the echo server, and its
    /// port.
    const SENT: usize = 8 * 1024;
    const SENDER_PORT: u16 = 40_006;

    /// The side of the hostile tests' connection on the machine at `addr`.
    fn ends(world: &World<Lan, Proc<OnCable>>, addr: IpAddr) -> Opened {
        let port = if addr == CLIENT {
            SENDER_PORT
        } else {
            ECHO_PORT
        };
        (world.state().side(addr, port)).expect("the opener opened both sides")
    }

    /// A world whose client sends [`SENT`] bytes to the echo server over a
    /// cable that makes `hostile`'s move, if any.
    fn hostile(hostile: Option<Hostile>) -> World<Lan, Proc<OnCable>> {
        let mut world = lan(Host::Open {
            pairs: vec![Pair {
                client_port: SENDER_PORT,
                server_port: ECHO_PORT,
                client: Role::Send(SENT),
                server: Role::Echo,
            }],
            each: UNLIMITED,
            twice: false,
        });
        world.state_mut().hostile = hostile;
        world
    }

    /// Checks that `side` is over: its proc gone, its flow given back, and
    /// nothing left charged to its node.
    fn assert_over(world: &World<Lan, Proc<OnCable>>, side: Opened) {
        assert!(world.part(side.proc).is_none(), "{side:?} still lives");
        assert_eq!(world.state().network.connection(&side.flow), None);
        let left = node_used(world, side.node);
        assert_eq!(left, 0, "{side:?} left {left} bytes charged");
    }

    #[test]
    fn a_connection_whose_first_segments_come_reordered_finishes_and_gives_everything_back() {
        let mut world = hostile(Some(Hostile::Reorder));
        let end = world.now() + Duration::from_secs(600);
        run_until(&mut world, end);
        assert_eq!(world.state().hostile, None, "the cable reordered");
        assert!(world.state().from_echo.len() >= SENT, "the echo came back");
        for addr in [CLIENT, SERVER] {
            assert_over(&world, ends(&world, addr));
        }
    }

    #[test]
    fn a_connection_reset_by_a_forged_rst_gives_everything_back() {
        let mut world = hostile(Some(Hostile::ForgeReset));
        let end = world.now() + Duration::from_secs(600);
        run_until(&mut world, end);
        assert_eq!(world.state().hostile, None, "the cable forged a RST");
        // The forged RST answered the client's first bytes in the
        // server's name, so the client's side is reset and over, and the
        // server never hears the client end its side.
        assert_over(&world, ends(&world, CLIENT));
        assert!(!server(&world, ECHO_PORT).stack().ended_in);
    }

    #[test]
    fn a_connection_cancelled_mid_transfer_gives_everything_back_on_both_sides() {
        let mut world = hostile(None);
        world.advance(world.now()).unwrap();
        while world.state().from_echo.is_empty() {
            let stepped = world.step_one().expect("the transfer moves on");
            assert_eq!(stepped.misstep, None);
        }
        let server = served(&world, ECHO_PORT);
        assert!(world.part(server.proc).is_some());
        world.cancel(server.proc);
        let end = world.now() + Duration::from_secs(600);
        run_until(&mut world, end);
        // The server's RST reaches the client, which is reset too.
        for addr in [CLIENT, SERVER] {
            assert_over(&world, ends(&world, addr));
        }
    }

    /// What each live connection proc of `world` holds, by its id.
    fn holdings(world: &World<Lan, Proc<OnCable>>) -> Vec<(ProcId, usize)> {
        let ids: Vec<ProcId> = world.view().procs().map(|p| p.id).collect();
        ids.into_iter()
            .filter_map(|id| match world.part(id) {
                Some(Proc::Connection(c)) => Some((id, c.0.holds())),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn what_a_connection_holds_changes_only_in_its_own_step() {
        let mut world = lan(Host::Open {
            pairs: vec![
                Pair {
                    client_port: 40_001,
                    server_port: 11,
                    client: Role::Flood(BUFFER),
                    server: Role::Keep,
                },
                Pair::ECHO,
            ],
            each: UNLIMITED,
            twice: false,
        });
        // The segments a connection posts go to the cable and on to the
        // other side, which takes their bytes and drops them, each in its
        // own step: none of that is the poster's to count.
        let end = world.now() + Duration::from_secs(10);
        let mut steps = 0;
        while let Some(at) = world.deadline().filter(|&at| at <= end) {
            world.advance(at).unwrap();
            loop {
                let before = holdings(&world);
                let Some(stepped) = world.step_one() else {
                    break;
                };
                assert_eq!(stepped.misstep, None);
                steps += 1;
                let after = holdings(&world);
                for (id, held) in before.into_iter().filter(|(id, _)| *id != stepped.id) {
                    if let Some(&(_, now)) = after.iter().find(|(other, _)| *other == id) {
                        assert_eq!(
                            now, held,
                            "{id:?} went from {held} to {now} bytes in the step of {:?}",
                            stepped.id
                        );
                    }
                }
            }
        }
        assert!(steps > 0);
        assert_eq!(world.state().from_echo, SAID.concat());
    }

    /// Names two machines in the network's state.
    struct Machines;

    impl<S: Network, P> Step<S, P> for Machines {
        type Output = [MachineId; 2];

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<[MachineId; 2]> {
            let network = env.state().network();
            Poll::Ready([network.add_machine(), network.add_machine()])
        }
    }

    /// Makes an inbox whose read end is the caller's.
    struct Inbox;

    impl<S, P> Step<S, P> for Inbox {
        type Output = (LinkEnd, LinkEnd);

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<(LinkEnd, LinkEnd)> {
            Poll::Ready(env.inbox(None))
        }
    }

    /// Opens a connection proc of its parts in a node of its own, woken by
    /// `W`.
    struct Start<C, O, W>(Option<Parts<C, O>>, std::marker::PhantomData<W>);

    impl<S: Network, P, C: Layer, O, W: Default> Step<S, P> for Start<C, O, W>
    where
        P: From<ConnectionProc<C, O, W>>,
    {
        type Output = Result<ProcId, InUse>;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<ProcId, InUse>> {
            let parts = self.0.take().expect("a start is stepped once");
            let node = env.child_budget(UNLIMITED);
            Poll::Ready(open(env, node, BUFFER, parts, W::default()))
        }
    }

    /// Hands each segment posted to the inbox it reads to the connection
    /// it is for, until `until`, and ends with the payload of what the
    /// echo server sent.
    struct Carry {
        read: LinkEnd,
        machines: [(IpAddr, MachineId); 2],
        until: Instant,
        from_echo: Vec<u8>,
    }

    impl<S: Network, P> Step<S, P> for Carry {
        type Output = Vec<u8>;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Vec<u8>> {
            if env.now() >= self.until {
                return Poll::Ready(std::mem::take(&mut self.from_echo));
            }
            while let Ok(Some(packet)) = env.recv(self.read) {
                let (from, bytes) = payload(&packet);
                if from == ECHO_PORT {
                    self.from_echo.extend_from_slice(bytes);
                }
                if let Some(flow) = flow_of(&packet, &self.machines)
                    && let Some(post) = env.state().network().connection(&flow)
                {
                    let _ = env.send(post, packet);
                }
            }
            env.wake_at(self.until).expect("the end is later than now");
            Poll::Pending
        }
    }

    /// How many of its flows the network's connection table holds.
    struct Held([Flow; 2]);

    impl<S: Network, P> Step<S, P> for Held {
        type Output = usize;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<usize> {
            let network = env.state().network();
            Poll::Ready(
                self.0
                    .iter()
                    .filter(|f| network.connection(f).is_some())
                    .count(),
            )
        }
    }

    #[test]
    fn two_connection_procs_in_a_run_hold_a_conversation_and_give_their_flows_back() {
        fictionet::block_on(fictionet::lab(Seed::from_u64(3), |fcx| async move {
            let sequences = Sequences::new(&SeededEntropy::new(Seed::from_u64(7)));
            let client = SocketAddr::new(CLIENT, Pair::ECHO.client_port);
            let server = SocketAddr::new(SERVER, ECHO_PORT);
            let (c, s) = established::<Answered>(&sequences, client, server, fcx.now());
            let [client_machine, server_machine] = fcx.run(Machines).await;
            let (read, to_net) = fcx.run(Inbox).await;
            let stack = |role| -> fictionet::RunBoxed { fictionet::RunBoxed::new(Peer::new(role)) };
            for (side, ends, machine, role) in [
                (c, (client, server), client_machine, Role::Talk),
                (s, (server, client), server_machine, Role::Echo),
            ] {
                let parts = parts(side, ends, machine, to_net, &sequences, stack(role));
                fcx.run(Start::<_, _, fictionet::RunWake>(
                    Some(parts),
                    std::marker::PhantomData,
                ))
                .await
                .expect("the flow is free");
            }
            let machines = [(CLIENT, client_machine), (SERVER, server_machine)];
            let from_echo = fcx
                .run(Carry {
                    read,
                    machines,
                    until: fcx.now() + Duration::from_secs(600),
                    from_echo: Vec::new(),
                })
                .await;
            assert_eq!(from_echo, SAID.concat());
            let flows = [
                flow(client_machine, client, server),
                flow(server_machine, server, client),
            ];
            assert_eq!(fcx.run(Held(flows)).await, 0);
            Ok(())
        }))
        .unwrap();
    }

    /// What a [`Poked`] stack shares with a task: the bytes the task has
    /// it write, and the waker it got from its environment.
    #[derive(Default)]
    struct Poke {
        write: Vec<u8>,
        waker: Option<std::task::Waker>,
    }

    /// A stack that writes only what a task outside the proc hands it, as
    /// a stack whose other side is async code does, and keeps its waker.
    struct Poked(std::sync::Arc<std::sync::Mutex<Poke>>);

    impl Audit for Poked {
        fn audit(&self, _: &mut fictionet_buf::Held) {}
    }

    impl Layer for Poked {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            _: StreamEvent,
        ) -> Result<fictionet::stdlib::layer::Admit<StreamEvent>, Infallible> {
            Ok(fictionet::stdlib::layer::Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            command: Infallible,
        ) -> Result<fictionet::stdlib::layer::Admit<Infallible>, Infallible> {
            match command {}
        }

        fn advance(&mut self, env: &mut LayerEnv<'_, Infallible>) -> Result<bool, Infallible> {
            let mut poke = self.0.lock().unwrap();
            poke.waker.get_or_insert_with(|| env.waker());
            Ok(false)
        }

        fn take_command(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Option<StreamCommand> {
            let bytes = std::mem::take(&mut self.0.lock().unwrap().write);
            (!bytes.is_empty()).then(|| StreamCommand::Write(Chunk::unpaid(bytes)))
        }

        fn take_event(&mut self) -> Option<Infallible> {
            None
        }

        fn is_terminal(&self) -> bool {
            false
        }
    }

    /// A task outside a run's connection proc hands its stack bytes and
    /// wakes the waker the stack got. The wake alone steps the proc: the
    /// connection is idle, with no timer due for far longer than the bytes
    /// take to go out, be echoed and come back.
    #[test]
    fn a_layers_waker_steps_its_connection_proc_in_a_run() {
        fictionet::block_on(fictionet::lab(Seed::from_u64(4), |fcx| async move {
            let sequences = Sequences::new(&SeededEntropy::new(Seed::from_u64(8)));
            let client = SocketAddr::new(CLIENT, Pair::ECHO.client_port);
            let server = SocketAddr::new(SERVER, ECHO_PORT);
            let (c, s) = established::<Answered>(&sequences, client, server, fcx.now());
            let [client_machine, server_machine] = fcx.run(Machines).await;
            let (read, to_net) = fcx.run(Inbox).await;
            let poke = std::sync::Arc::new(std::sync::Mutex::new(Poke::default()));
            let stacks: [fictionet::RunBoxed; 2] = [
                fictionet::RunBoxed::new(Poked(poke.clone())),
                fictionet::RunBoxed::new(Peer::new(Role::Echo)),
            ];
            for ((side, ends, machine), stack) in [
                (c, (client, server), client_machine),
                (s, (server, client), server_machine),
            ]
            .into_iter()
            .zip(stacks)
            {
                let parts = parts(side, ends, machine, to_net, &sequences, stack);
                fcx.run(Start::<_, _, fictionet::RunWake>(
                    Some(parts),
                    std::marker::PhantomData,
                ))
                .await
                .expect("the flow is free");
            }
            fcx.sleep(Duration::from_millis(1)).await?;
            let waker = {
                let mut poke = poke.lock().unwrap();
                poke.write = b"poke".to_vec();
                poke.waker.clone().expect("the stack kept its waker")
            };
            waker.wake();
            let machines = [(CLIENT, client_machine), (SERVER, server_machine)];
            let from_echo = fcx
                .run(Carry {
                    read,
                    machines,
                    until: fcx.now() + Duration::from_millis(5),
                    from_echo: Vec::new(),
                })
                .await;
            assert_eq!(from_echo, b"poke");
            Ok(())
        }))
        .unwrap();
    }
}
