//! [`SocketProc`]: one bound UDP socket as a proc of its own.

use std::hash::{Hash, Hasher};
use std::net::{IpAddr, SocketAddr};
use std::task::Poll;

use fictionet::stdlib::layer::{
    Admit, Budget, Chunk, Datagram, DatagramCommand, DatagramEvent, Datagrams, Discard,
    Env as LayerEnv, Layer, LayerWork, Timetable, Top, Works,
};
use fictionet::stdlib::network::blocks::PacketBlocks;
use fictionet::stdlib::network::charges::Charges;
use fictionet::stdlib::network::ip::{self, Fields, Header, protocol};
use fictionet::stdlib::network::{ConnectionWake, InUse, Network, Port};
use fictionet::world::{Basis, BudgetId, Closed, Env, LinkEnd, ProcId, Rebase, Step};
use fictionet::{Packet, Stream};
use fictionet_buf::Fork;

use super::wire;

#[cfg(feature = "explore")]
pub mod exploration;

/// One bound UDP socket as a proc of its own: its port, and the stack `C`
/// above it, which reads and sends whole datagrams with the peer's
/// address, with its own budget node and timers. It is the socket arm of
/// the stdlib's [`Proc`](crate::stdlib::Proc).
///
/// The proc is made by [`open`], in the step of whoever binds the port:
/// the inbox the network sends the port's packets to is made in its node,
/// and the port is bound in the network's state to the inbox's post end,
/// before that step ends. Each step it reads the packets the network sent
/// it, hands each datagram whose checksum holds to the stack, and posts
/// each datagram the stack sends, in an IP packet of its own, to the
/// network's inbox. A datagram that does not fit one IP packet, or names
/// an address of the other IP version, is lost, as a UDP datagram is. It
/// ends, unbinding its port, once its stack ends the socket or is done.
///
/// # Memory
///
/// What it holds is charged to its own node: the datagrams waiting for its
/// stack and what its stack keeps, drawn on a budget of its own with no
/// limit that the node's charges stand for, and the packets it has not
/// posted, by their capacity. It writes its packets in blocks of the
/// network's, paid by the network, since once posted they are the
/// network's: a drop elsewhere never changes what it counts. A datagram the node has no room for is dropped, as a full
/// socket buffer drops one, and so is one the stack sends. What a step
/// comes to hold without asking first, such as what its stack makes, is
/// charged at its end; when the node has no room for it, the next step
/// takes no datagram and runs no stack until it does, so the proc holds
/// past its charges at most what one step made.
///
/// The work `C` hands out ([`Layer::Work`]) is a step of the proc's
/// world, kept in a [`Works`] table and stepped with the proc's own `Env`.
/// Work still running when the socket goes is cancelled.
pub struct SocketProc<C: Layer, W = ()>(Box<Socket<C, W>>);

/// What a socket proc holds.
struct Socket<C: Layer, W> {
    wake: W,
    parent: Option<ProcId>,
    /// Its port, on its machine, and the machine's address.
    port: Port,
    addr: IpAddr,
    /// The read end of its inbox, which the network sends its packets to.
    from_net: LinkEnd,
    /// The post end of its inbox, which its port is bound to.
    post: LinkEnd,
    /// The post end of the network's inbox, where its packets go.
    to_net: LinkEnd,
    /// The stack above, its timers, the event it refused, and the packets
    /// it sent that the network's inbox has not taken.
    stack: C,
    timers: Timetable<C::Timer>,
    up: Option<DatagramEvent<SocketAddr>>,
    /// The work the stack handed over that has not finished.
    works: Works<C::Work>,
    out: std::collections::VecDeque<Pending>,
    /// Sends the stack asked to hear of, done and not yet said.
    sent: u64,
    /// The IPv4 identification of its next packet, when its machine
    /// shares no counter.
    ip_id: u16,
    /// The stack ended the socket.
    ended: bool,
    /// The stack gave up on the socket.
    broken: bool,
    network_ended: bool,
    /// The stack's random stream, its own.
    entropy: Stream,
    /// The supplied budget for allocations retained by the stack and packets.
    budget: Budget,
    charges: Charges,
    /// The rule of the proc an exploration takes out, to show its check
    /// finds it.
    #[cfg(feature = "explore")]
    mutation: Option<SocketMutation>,
}

#[derive(Fork, PartialEq, Eq, Hash)]
struct Pending {
    packet: Option<Packet>,
    completion: bool,
}

/// What a socket proc is made of.
pub struct Parts<C, W = ()> {
    /// How layers wake this socket proc.
    pub wake: W,
    /// The budget shared by the application and its transport bridge.
    pub budget: Budget,
    /// Its port, on its machine, and the machine's address.
    pub port: Port,
    /// The local address used to encode outbound datagrams.
    pub addr: IpAddr,
    /// The machine's outbound packet queue.
    pub to_net: LinkEnd,
    /// The application above the datagram transport.
    pub stack: C,
    /// This socket's deterministic random stream.
    pub entropy: Stream,
    /// The first IPv4 identification it uses, when its machine shares no
    /// counter.
    pub ip_id: u16,
}

/// Opens the socket proc of `parts`, in the step of `env`'s proc: makes its
/// inbox in `node`, of at most `room` bytes, binds its port in the
/// network's state to the inbox's post end, and spawns the proc into
/// `node` with the inbox's read end. So a packet for the port that comes
/// after this step finds it, and what waits for it counts against its
/// node.
///
/// Refused, with nothing made, when the port is held.
pub fn open<S, P, C, W>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    parts: Parts<C, W>,
) -> Result<ProcId, InUse>
where
    S: Network,
    P: From<SocketProc<C, W>>,
    C: Layer,
{
    let port = parts.port;
    open_with(env, node, room, port, |from_net, post| {
        SocketProc::new(parts, from_net, post)
    })
}

/// Opens a socket proc on `port` as [`open`] does, made by `make` from the
/// read end of its inbox and the post end its port is bound to.
fn open_with<S, P, C, W>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    port: Port,
    make: impl FnOnce(LinkEnd, LinkEnd) -> SocketProc<C, W>,
) -> Result<ProcId, InUse>
where
    S: Network,
    P: From<SocketProc<C, W>>,
    C: Layer,
{
    let (read, post) = env.inbox_in(node, Some(room));
    if let Err(held) = env.state().network().bind(port, post) {
        env.close(read);
        return Err(held);
    }
    let mut socket = make(read, post);
    socket.0.parent = Some(env.id());
    let id = env.spawn_in(node, socket);
    env.state().network().own_socket(port, id);
    env.give(read, id);
    Ok(id)
}

impl<C: Layer, W> SocketProc<C, W> {
    /// The socket proc of `parts`, reading its inbox at `from_net`, whose
    /// post end `post` its port is bound to.
    fn new(parts: Parts<C, W>, from_net: LinkEnd, post: LinkEnd) -> SocketProc<C, W> {
        let Parts {
            wake,
            budget,
            port,
            addr,
            to_net,
            stack,
            entropy,
            ip_id,
        } = parts;
        SocketProc(Box::new(Socket {
            wake,
            parent: None,
            port,
            addr,
            from_net,
            post,
            to_net,
            stack,
            timers: Timetable::new(),
            up: None,
            works: Works::new(),
            out: std::collections::VecDeque::new(),
            sent: 0,
            ip_id,
            ended: false,
            broken: false,
            network_ended: false,
            entropy,
            budget,
            charges: Charges::default(),
            #[cfg(feature = "explore")]
            mutation: None,
        }))
    }

    /// The stack above the socket.
    pub fn stack(&self) -> &C {
        &self.0.stack
    }

    /// The socket's port.
    pub fn port(&self) -> Port {
        self.0.port
    }
}

impl<S, P, C, W> Step<S, P> for SocketProc<C, W>
where
    S: Network,
    W: ConnectionWake<S, P>,
    C: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    C::Work: LayerWork<S, P, Output = C::Done>,
{
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let s = &mut *self.0;
        s.wake.arm(env);
        // What the last step came to hold and could not charge for is
        // charged first. Until it is, the proc runs no stack and takes no
        // datagram, so it holds past its charges at most what one step made
        // without asking first.
        let covered = !s.charges_first() || s.charges.cover(env, s.holds());
        if covered && !s.broken && s.drive(env).is_err() {
            s.broken = true;
        }
        s.post(env);
        if (s.ended || s.broken || s.stack.is_terminal()) && s.out.is_empty() {
            s.call(env, |stack, env| stack.cancel(env));
            s.works.cancel(env);
            s.wake.forget(env);
            s.charges.release(env, 0);
            env.state().network().unbind(&s.port, s.post);
            if let Some(parent) = s.parent {
                env.ring(parent);
            }
            return Poll::Ready(());
        }
        let holds = s.holds();
        s.charges.release(env, holds);
        let covers = s.charges.cover(env, holds);
        #[cfg(feature = "explore")]
        if s.mutation == Some(SocketMutation::WakePast) {
            if let Some(at) = s.timers.next() {
                if let Err(error) = env.wake_at(at) {
                    std::panic::panic_any(error);
                }
            }
            return Poll::Pending;
        }
        #[cfg(feature = "explore")]
        if s.mutation == Some(SocketMutation::RetryBroken)
            && s.timers.next().is_some_and(|at| at <= env.now())
            && covers
        {
            env.again();
            return Poll::Pending;
        }
        match s.timers.next() {
            Some(at) if at > env.now() => {
                env.wake_at(at).expect("the timer is later than now");
            }
            // A timer that came due while the step ran no stack waits with
            // the stack. Covered now, by the charge just taken, the proc
            // goes again; if not, the room it waits for readies it.
            Some(_) if !covered && covers => env.again(),
            _ => {}
        }
        Poll::Pending
    }

    /// Unbinds the port and gives back what it holds. The packets it has
    /// not posted go nowhere.
    fn cancel(self, env: &mut Env<'_, S, P>) {
        let mut s = self.0;
        s.call(env, |stack, env| stack.cancel(env));
        s.wake.forget(env);
        s.works.cancel(env);
        s.charges.release(env, 0);
        env.state().network().unbind(&s.port, s.post);
        if let Some(parent) = s.parent {
            env.ring(parent);
        }
    }
}

/// A rule of the socket proc an exploration takes out, to show that its
/// check finds the proc without it.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum SocketMutation {
    /// Charges what it comes to hold after it holds it, not before: the
    /// datagrams it takes and the packets it writes, and
    /// it drives its stack whatever its charges cover.
    ChargesAfter,
    /// Arms an expired timer even while the stack waits for room.
    WakePast,
    /// Retries a covered broken stack just because its timer is due.
    RetryBroken,
}

impl<C: Layer, W> Socket<C, W> {
    /// The bytes it holds: what it draws on its own budget, the datagrams
    /// waiting for its stack and what its stack keeps, and the packets it
    /// has not posted, by their capacity.
    fn holds(&self) -> usize {
        self.budget.used()
            + self.out.capacity() * size_of::<Pending>()
            + self
                .out
                .iter()
                .filter_map(|p| p.packet.as_ref())
                .map(|p| p.chunk().capacity())
                .sum::<usize>()
    }

    fn reserve_output<S, P>(&mut self, env: &mut Env<'_, S, P>) -> bool {
        if self.out.len() < self.out.capacity() {
            return true;
        }
        let capacity = self.out.capacity().saturating_mul(2).max(4);
        let more = (capacity - self.out.capacity()) * size_of::<Pending>();
        if self.charges_first() && !self.charges.cover(env, self.holds() + more) {
            return false;
        }
        self.out.reserve_exact(capacity - self.out.len());
        true
    }

    /// Whether it charges for what it holds before it comes to hold it,
    /// as it always does outside an exploration.
    fn charges_first(&self) -> bool {
        #[cfg(feature = "explore")]
        {
            self.mutation != Some(SocketMutation::ChargesAfter)
        }
        #[cfg(not(feature = "explore"))]
        {
            true
        }
    }
}

/// The stack gave up on the socket.
struct Broken;

impl<C: Layer, W> Socket<C, W> {
    /// Calls the stack with an environment for the step of `world`, which
    /// reaches the proc's node.
    fn call<S, P, R>(
        &mut self,
        world: &mut Env<'_, S, P>,
        body: impl FnOnce(&mut C, &mut LayerEnv<'_, C::Report, C::Timer>) -> R,
    ) -> R
    where
        W: ConnectionWake<S, P>,
    {
        let mut discard = Discard;
        let now = world.now();
        let env = LayerEnv::new(
            now,
            &mut self.entropy,
            &self.budget,
            &mut discard,
            &mut self.timers,
            world.room(),
        );
        let mut env = match self.wake.stack() {
            Some(stack) => env.waking(stack),
            None => env,
        };
        body(&mut self.stack, &mut env)
    }

    /// Posts the packets it sent to the network's inbox, in order, while it
    /// has room. One it has no room for waits, with those after it, and
    /// the proc with them.
    fn post<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        while self.post_one(env) {}
    }

    /// Retires local drops in order and posts at most one wire packet.
    fn post_one<S, P>(&mut self, env: &mut Env<'_, S, P>) -> bool {
        while let Some(mut pending) = self.out.pop_front() {
            let on_wire = pending.packet.is_some();
            if let Some(packet) = pending.packet.take() {
                if let Err(packet) = env.send(self.to_net, packet) {
                    pending.packet = Some(packet);
                    self.out.push_front(pending);
                    return false;
                }
            }
            self.sent += u64::from(pending.completion);
            if pending.completion {
                env.again();
            }
            if on_wire {
                return true;
            }
        }
        false
    }
}

impl<C, W> Socket<C, W>
where
    C: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
{
    /// The next datagram the network sent this socket whose checksum
    /// holds, charged to its node: one the node has no room for is
    /// dropped. `None` when no packet waits.
    fn receive<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
    ) -> Option<DatagramEvent<SocketAddr>> {
        if self.network_ended {
            return None;
        }
        loop {
            let (packet, paid) = match env.recv_paid(self.from_net) {
                Ok(Some(received)) => received,
                Ok(None) if !env.state().network().socket_ingress_ended(&self.port) => return None,
                Ok(None) | Err(Closed) => {
                    // This inbox and its reader share a node, so a paid
                    // receive cannot refuse a queued packet for room.
                    env.close(self.from_net);
                    self.network_ended = true;
                    for pending in &mut self.out {
                        pending.packet = None;
                    }
                    return Some(DatagramEvent::Ended);
                }
            };
            let event = (|| {
                let ip = Header::parse_whole(&packet)?;
                if ip.protocol != protocol::UDP {
                    return None;
                }
                let udp = wire::Datagram::parse(&packet[ip.payload.clone()])?;
                if udp.destination_port() != self.port.number || !udp.checksum_ok(ip.src, ip.dst) {
                    return None;
                }
                let payload = udp.payload();
                let holds = self.holds() + payload.len();
                if self.charges_first() && !self.charges.cover(env, holds) {
                    return None;
                }
                let bytes = Chunk::copy_of(&self.budget, payload)?;
                let peer = SocketAddr::new(ip.src, udp.source_port());
                Some(DatagramEvent::Datagram(Datagram::new(bytes, peer)))
            })();
            drop(packet);
            env.release(paid);
            if event.is_some() {
                return event;
            }
        }
    }

    /// The next event for the stack: one it refused, the sends done, or the
    /// next datagram.
    fn next_event<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
    ) -> Option<DatagramEvent<SocketAddr>> {
        if let Some(event) = self.up.take() {
            return Some(event);
        }
        if self.sent > 0 {
            return Some(DatagramEvent::Sent(std::mem::take(&mut self.sent)));
        }
        self.receive(env)
    }

    /// Writes the IP packet of a datagram the stack sends, charged to its
    /// node first: one the node has no room for, or that cannot go in one
    /// IP packet to its address, is lost.
    fn send<S: Network, P>(&mut self, env: &mut Env<'_, S, P>, datagram: Datagram<SocketAddr>) {
        let completion = datagram.wants_completion();
        let (payload, to) = datagram.into_parts();
        let from = SocketAddr::new(self.addr, self.port.number);
        let mut packet = None;
        if let Ok(len) = wire::encoded_len(self.addr, to.ip(), payload.len())
            && !self.network_ended
            && (!self.charges_first()
                || (self.charges).cover(
                    env,
                    self.holds() + PacketBlocks::capacity(ip::header_len(self.addr) + len),
                ))
        {
            let id = match env.state().network().next_ipv4_id(self.port.machine) {
                Some(id) => id,
                None => {
                    self.ip_id = self.ip_id.wrapping_add(1);
                    self.ip_id
                }
            };
            let fields = Fields {
                id,
                ..Fields::default()
            };
            // Its bytes are the network's once it is posted, so it is
            // written in a block of the network's, not on the socket's own
            // budget: the socket counts it by its capacity until then.
            let header = ip::header_len(self.addr);
            let (src, dst) = (self.addr, to.ip());
            let network = env.state().network();
            let encoded = network.blocks().write(header + len, |bytes| {
                let (head, udp) = bytes.split_at_mut(header);
                ip::write_header(src, dst, protocol::UDP, fields, len, head);
                wire::encode(from, to, &payload, udp).expect("a checked UDP length fits");
            });
            packet = Some(Packet::from_chunk(encoded));
        }
        if packet.is_some() || completion {
            self.out.push_back(Pending { packet, completion });
        }
    }

    /// Moves datagrams between the network and the stack, and runs the
    /// stack, until nothing moves or its steps run out.
    fn drive<S: Network, P>(&mut self, env: &mut Env<'_, S, P>) -> Result<(), Broken>
    where
        C::Work: LayerWork<S, P, Output = C::Done>,
        W: ConnectionWake<S, P>,
    {
        let now = env.now();
        for _ in 0..fictionet::world::TURN {
            let mut moved = false;
            while let Some(event) = self.next_event(env) {
                match self.call(env, |stack, env| stack.on_event(env, event)) {
                    Ok(Admit::Taken | Admit::Closed(_)) => moved = true,
                    Ok(Admit::Partial(event) | Admit::Blocked(event)) => {
                        self.up = Some(event);
                        break;
                    }
                    Err(_) => return Err(Broken),
                }
            }
            let due = self.timers.take_due(now);
            match self.call(env, |stack, env| {
                if let Some(timer) = due {
                    stack.on_timer(env, timer)?;
                }
                stack.advance(env)
            }) {
                Ok(advanced) => moved |= advanced || due.is_some(),
                Err(_) => return Err(Broken),
            }
            if self.timers.take_refused().is_some() {
                return Err(Broken);
            }
            moved |= self.work(env)?;
            while self.reserve_output(env) {
                let Some(command) = self.call(env, |stack, env| stack.take_command(env)) else {
                    break;
                };
                moved = true;
                match command {
                    DatagramCommand::Send(datagram) => self.send(env, datagram),
                    DatagramCommand::End => self.ended = true,
                }
            }
            if !moved {
                break;
            }
        }
        if self.stack.is_terminal() {
            self.timers.clear();
        }
        Ok(())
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
        let took = works.take(env, |env| self.call(env, |stack, env| stack.take_work(env)));
        let stepped = works.step(env, |env, done| {
            self.call(env, |stack, env| stack.on_done(env, done))
        });
        self.works = works;
        match stepped {
            Ok(finished) => Ok(took || finished),
            Err(_) => Err(Broken),
        }
    }
}

/// An event for a fork of a socket: its bytes copied and charged to
/// `budget`, the fork's, sharing nothing with the original's.
fn fork_event(event: &DatagramEvent<SocketAddr>, budget: &Budget) -> DatagramEvent<SocketAddr> {
    match event {
        DatagramEvent::Datagram(datagram) => {
            let bytes = Chunk::copy_of(budget, datagram.payload())
                .expect("a fork's own budget has no limit");
            DatagramEvent::Datagram(Datagram::new(bytes, *datagram.meta()))
        }
        DatagramEvent::Sent(n) => DatagramEvent::Sent(*n),
        DatagramEvent::Ended => DatagramEvent::Ended,
    }
}

/// A fork of the socket goes its own way from here. It has a budget of its
/// own. Its stack and work are forked into that budget, so what they keep
/// is paid for there as the original's is. The datagrams and packets that
/// wait are copies, and its random stream draws what the original's would
/// next. Its charges are the forked world's.
impl<C, W: Fork> Fork for SocketProc<C, W>
where
    C: Layer + Fork,
    C::Timer: Fork,
    C::Work: Fork,
{
    fn fork(&self) -> SocketProc<C, W> {
        let s = &*self.0;
        let budget = Budget::unlimited();
        SocketProc(Box::new(Socket {
            wake: s.wake.fork(),
            parent: s.parent,
            port: s.port,
            addr: s.addr,
            from_net: s.from_net,
            post: s.post,
            to_net: s.to_net,
            stack: s.stack.fork_into(&budget),
            timers: s.timers.fork(),
            up: s.up.as_ref().map(|event| fork_event(event, &budget)),
            works: s.works.fork_into(&budget),
            out: {
                let mut out = std::collections::VecDeque::with_capacity(s.out.capacity());
                out.extend(s.out.iter().map(Fork::fork));
                out
            },
            sent: s.sent,
            ip_id: s.ip_id,
            ended: s.ended,
            broken: s.broken,
            network_ended: s.network_ended,
            entropy: s.entropy.fork(),
            budget,
            charges: s.charges.fork(),
            #[cfg(feature = "explore")]
            mutation: s.mutation,
        }))
    }
}

/// What decides how a held event goes on: its kind, and for a datagram its
/// bytes, its peer and whether its send is to be said.
type EventKey<'a> = Option<(u8, &'a [u8], Option<SocketAddr>, bool, u64)>;

/// The key of the event a socket proc holds for its stack.
fn event_key(event: &Option<DatagramEvent<SocketAddr>>) -> EventKey<'_> {
    event.as_ref().map(|event| match event {
        DatagramEvent::Datagram(datagram) => (
            0,
            datagram.payload(),
            Some(*datagram.meta()),
            datagram.wants_completion(),
            0,
        ),
        DatagramEvent::Sent(n) => (1, &[][..], None, false, *n),
        DatagramEvent::Ended => (2, &[][..], None, false, 0),
    })
}

/// Two socket procs are equal when they go on the same: the same port and
/// ends, the same stack, timers and work, the same datagram held and
/// packets unposted, the same counts and random stream, the same bytes
/// drawn on their own budget, and the same charges.
impl<C: Layer + PartialEq, W: PartialEq> PartialEq for SocketProc<C, W>
where
    C::Work: PartialEq,
{
    fn eq(&self, other: &SocketProc<C, W>) -> bool {
        let (a, b) = (&*self.0, &*other.0);
        a.wake == b.wake
            && a.parent == b.parent
            && a.port == b.port
            && a.addr == b.addr
            && a.from_net == b.from_net
            && a.post == b.post
            && a.to_net == b.to_net
            && a.stack == b.stack
            && a.timers == b.timers
            && a.works == b.works
            && event_key(&a.up) == event_key(&b.up)
            && a.out.capacity() == b.out.capacity()
            && a.out == b.out
            && a.sent == b.sent
            && a.ip_id == b.ip_id
            && a.ended == b.ended
            && a.broken == b.broken
            && a.network_ended == b.network_ended
            && a.entropy == b.entropy
            && a.budget.used() == b.budget.used()
            && a.charges == b.charges
            && a.charges_first() == b.charges_first()
    }
}

impl<C: Layer + Eq, W: Eq> Eq for SocketProc<C, W> where C::Work: Eq {}

impl<C: Layer + Hash, W: Hash> Hash for SocketProc<C, W>
where
    C::Timer: Hash,
    C::Work: Hash,
{
    fn hash<H: Hasher>(&self, state: &mut H) {
        let s = &*self.0;
        s.wake.hash(state);
        s.parent.hash(state);
        s.port.hash(state);
        s.addr.hash(state);
        s.from_net.hash(state);
        s.post.hash(state);
        s.to_net.hash(state);
        s.stack.hash(state);
        s.timers.hash(state);
        s.works.hash(state);
        event_key(&s.up).hash(state);
        s.out.capacity().hash(state);
        s.out.hash(state);
        s.sent.hash(state);
        s.ip_id.hash(state);
        s.ended.hash(state);
        s.broken.hash(state);
        s.network_ended.hash(state);
        s.entropy.hash(state);
        s.budget.used().hash(state);
        s.charges.hash(state);
        s.charges_first().hash(state);
    }
}

/// Its ends, its timers' times, its charges' node and its stack's and
/// work's own go to the basis.
impl<C: Layer + Rebase> Rebase for SocketProc<C>
where
    C::Work: Rebase,
{
    fn rebase(&mut self, basis: &mut Basis) {
        let s = &mut *self.0;
        s.parent.rebase(basis);
        s.from_net.rebase(basis);
        s.post.rebase(basis);
        s.to_net.rebase(basis);
        s.stack.rebase(basis);
        s.timers.rebase(basis);
        s.works.rebase(basis);
        s.charges.rebase(basis);
    }
}

#[cfg(test)]
mod tests {
    use crate::world::Turn;

    use std::convert::Infallible;
    use std::net::Ipv4Addr;

    use fictionet::Seed;
    use fictionet::stdlib::layer::{Audit, ByteStream};
    use fictionet::stdlib::network::tcp::NoSegments;
    use fictionet::stdlib::network::{MachineId, NetState, Protocol};
    use fictionet::stdlib::{NoStack, Proc, Procs};
    use fictionet::time::{Duration, Instant};
    use fictionet::world::World;

    use super::*;

    /// The client's address, and the server's.
    const CLIENT: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
    const SERVER: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2));
    const CLIENT_PORT: u16 = 40_000;
    const SERVER_PORT: u16 = 7;
    /// What the client says, one datagram after the echo of the last.
    const SAID: [&[u8]; 2] = [b"one", b"two"];
    /// Each inbox's room.
    const ROOM: usize = 64 * 1024;
    /// What a node with no limit to speak of holds.
    const UNLIMITED: usize = usize::MAX / 4;

    /// What one test socket does.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Audit, Fork)]
    enum Role {
        /// Sends each of [`SAID`] to the server once the echo of the one
        /// before is back, asking to hear each was sent, then ends.
        Talk,
        /// Sends back every datagram to where it came from.
        Echo,
        /// Sends this many datagrams of a kilobyte to the server, at once.
        Flood(usize),
        /// Keeps every datagram it gets.
        Keep,
        /// Makes [`HOARD`] bytes of its own once, and arms its timer
        /// [`HOARD_TIMER`] later, which does nothing when it fires.
        Hoard,
    }

    /// What a hoarder makes: more than its node holds.
    const HOARD: usize = 4096;
    /// How long after it hoards a hoarder's timer comes due.
    const HOARD_TIMER: Duration = Duration::from_millis(1);

    /// The stack above a test socket.
    #[derive(Audit, Fork)]
    struct Peer {
        role: Role,
        /// The payload of every datagram heard, in order.
        heard: Vec<Vec<u8>>,
        /// What a keeper kept, in the chunks it came in.
        kept: Vec<Chunk>,
        /// Datagrams to send.
        out: Vec<(Vec<u8>, SocketAddr, bool)>,
        /// A talker's next message, and whether it waits for an echo.
        next: usize,
        waiting: bool,
        /// Sends it heard were done.
        sent: u64,
        ended: bool,
    }

    impl Peer {
        fn new(role: Role) -> Peer {
            Peer {
                role,
                heard: Vec::new(),
                kept: Vec::new(),
                out: Vec::new(),
                next: 0,
                waiting: false,
                sent: 0,
                ended: false,
            }
        }
    }

    impl Layer for Peer {
        type Lower = Datagrams<SocketAddr>;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            event: DatagramEvent<SocketAddr>,
        ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
            match event {
                DatagramEvent::Datagram(datagram) => {
                    let from = *datagram.meta();
                    match self.role {
                        Role::Keep => self.kept.push(datagram.into_parts().0),
                        Role::Echo => {
                            self.heard.push(datagram.payload().to_vec());
                            self.out.push((datagram.payload().to_vec(), from, false));
                        }
                        _ => {
                            self.heard.push(datagram.payload().to_vec());
                            self.next += 1;
                            self.waiting = false;
                        }
                    }
                }
                DatagramEvent::Sent(n) => self.sent += n,
                DatagramEvent::Ended => self.ended = true,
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

        fn take_command(
            &mut self,
            env: &mut LayerEnv<'_, Infallible>,
        ) -> Option<DatagramCommand<SocketAddr>> {
            let server = SocketAddr::new(SERVER, SERVER_PORT);
            match self.role {
                Role::Hoard if !self.ended => {
                    self.ended = true;
                    let hoard = Chunk::copy_of(env.budget(), &[0; HOARD])
                        .expect("a socket's own budget has no limit");
                    self.kept.push(hoard);
                    let at = env.now() + HOARD_TIMER;
                    env.arm((), at).expect("a timer later than now");
                }
                Role::Talk if !self.waiting && self.next < SAID.len() => {
                    self.waiting = true;
                    self.out.push((SAID[self.next].to_vec(), server, true));
                }
                Role::Talk if self.next == SAID.len() && !self.ended => {
                    self.ended = true;
                    return Some(DatagramCommand::End);
                }
                Role::Flood(n) if !self.ended => {
                    self.ended = true;
                    self.out = (0..n).map(|_| (vec![0; 1024], server, false)).collect();
                }
                _ => {}
            }
            if self.out.is_empty() {
                return None;
            }
            let (bytes, to, completion) = self.out.remove(0);
            let datagram = Datagram::new(Chunk::unpaid(bytes), to);
            Some(DatagramCommand::Send(match completion {
                true => datagram.with_completion(),
                false => datagram,
            }))
        }

        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }

        fn is_terminal(&self) -> bool {
            self.role == Role::Talk && self.ended
        }
    }

    /// The port `number` on `machine`.
    fn port(machine: MachineId, number: u16) -> Port {
        Port {
            machine,
            protocol: Protocol::Udp,
            number,
        }
    }

    /// The parts of the proc of a socket on `number` at `addr` on
    /// `machine`, posting its packets to `to_net`.
    fn parts<C, W>(
        machine: MachineId,
        addr: IpAddr,
        number: u16,
        to_net: LinkEnd,
        stack: C,
        wake: W,
    ) -> Parts<C, W> {
        Parts {
            wake,
            budget: Budget::unlimited(),
            port: port(machine, number),
            addr,
            to_net,
            stack,
            entropy: Stream::new(Seed::from_u64(u64::from(number))),
            ip_id: number,
        }
    }

    /// The port a packet is for, on the machine with its destination
    /// address, and the source and payload of its datagram.
    fn route(packet: &Packet, machines: &[(IpAddr, MachineId)]) -> Option<(Port, u16, Vec<u8>)> {
        let ip = Header::parse_whole(packet)?;
        let (_, machine) = machines.iter().find(|(addr, _)| *addr == ip.dst)?;
        let udp = wire::Datagram::parse(&packet[ip.payload])?;
        let to = port(*machine, udp.destination_port());
        Some((to, udp.source_port(), udp.payload().to_vec()))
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
        /// The payload of every datagram the server sent, in order.
        from_server: Vec<Vec<u8>>,
        /// The sockets opened, each by its port number, and the opens
        /// refused.
        sockets: Vec<(u16, ProcId)>,
        refused: Vec<InUse>,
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
                from_server: Vec::new(),
                sockets: Vec::new(),
                refused: Vec::new(),
            }
        }

        /// The machine with `addr`.
        fn machine(&self, addr: IpAddr) -> MachineId {
            let (_, machine) = self.machines.iter().find(|(a, _)| *a == addr).unwrap();
            *machine
        }
    }

    impl Network for Lan {
        type Connection = ();
        fn network(&mut self) -> &mut NetState {
            &mut self.network
        }
    }

    /// One test socket: where it is, what it does, and how much its node
    /// holds.
    #[derive(Clone, Copy, Debug, Fork)]
    struct Opening {
        addr: IpAddr,
        number: u16,
        role: Role,
        limit: usize,
    }

    /// The test world's own procs.
    #[derive(Fork)]
    enum Host {
        /// The cable between the two machines: it hands each packet posted
        /// to its inbox to the socket bound to its port.
        Cable(Option<LinkEnd>),
        /// Opens each of its sockets, each in a node of its own, and opens
        /// each a second time on its port with `twice`.
        Open { sockets: Vec<Opening>, twice: bool },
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
                        let Some((to, from, payload)) = route(&packet, &lan.machines) else {
                            continue;
                        };
                        if from == SERVER_PORT {
                            lan.from_server.push(payload);
                        }
                        if let Some(post) = lan.network.receiver(&to) {
                            // A datagram the socket has no room for is lost.
                            let _ = env.send(post, packet);
                        }
                    }
                    Poll::Pending
                }
                Host::Open { sockets, twice } => {
                    let to_net = env.state().to_net.expect("the cable made its inbox");
                    for socket in std::mem::take(sockets) {
                        let machine = env.state().machine(socket.addr);
                        let make = || {
                            parts(
                                machine,
                                socket.addr,
                                socket.number,
                                to_net,
                                Peer::new(socket.role),
                                (),
                            )
                        };
                        let node = env.child_budget(socket.limit);
                        let id = open(env, node, ROOM, make()).expect("the port is free");
                        env.state().sockets.push((socket.number, id));
                        if *twice {
                            let node = env.child_budget(socket.limit);
                            let refused =
                                open(env, node, ROOM, make()).expect_err("the port is held");
                            env.state().refused.push(refused);
                        }
                    }
                    Poll::Pending
                }
            }
        }
    }

    /// The procs of a world of sockets on a cable.
    struct OnCable;

    impl Procs for OnCable {
        type Own = Host;
        type Stack = NoStack<ByteStream>;
        type Transport = fictionet::stdlib::network::tcp::TcpLayer<Self::Segments>;
        type Factory = fictionet::stdlib::network::tcp::Native;
        type Segments = NoSegments;
        type Wake = ();
        type Socket = Peer;
        type Element = fictionet::stdlib::network::net::Elem;
        type Machine = fictionet::stdlib::network::net::NoMachine;
    }

    /// A client that talks to an echo server.
    fn talk() -> Vec<Opening> {
        vec![
            Opening {
                addr: SERVER,
                number: SERVER_PORT,
                role: Role::Echo,
                limit: UNLIMITED,
            },
            Opening {
                addr: CLIENT,
                number: CLIENT_PORT,
                role: Role::Talk,
                limit: UNLIMITED,
            },
        ]
    }

    /// A world with its cable, then an opener of `sockets`.
    fn lan(sockets: Vec<Opening>, twice: bool) -> World<Lan, Proc<OnCable>> {
        let mut world: World<Lan, Proc<OnCable>> = World::new(Lan::new());
        world.spawn(None, Proc::Own(Host::Cable(None)));
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        world.spawn(None, Proc::Own(Host::Open { sockets, twice }));
        world
    }

    /// The proc of the socket on `number`, while it is live.
    fn socket(world: &World<Lan, Proc<OnCable>>, number: u16) -> Option<&SocketProc<Peer>> {
        let (_, id) = world.state().sockets.iter().find(|(n, _)| *n == number)?;
        match world.part(*id) {
            Some(Proc::Socket(socket)) => Some(socket),
            _ => None,
        }
    }

    /// The datagrams [`SAID`], as the server sent them back.
    fn echoed(count: usize) -> Vec<Vec<u8>> {
        SAID[..count].iter().map(|said| said.to_vec()).collect()
    }

    #[test]
    fn a_talk_ends_and_unbinds_its_port_and_a_fork_goes_its_own_way() {
        let mut world = lan(talk(), false);
        // The first datagram goes and comes back, one proc step at a time,
        // since a cable with no delay finishes the talk in one world step.
        world.advance(world.now()).unwrap();
        while world.state().from_server != echoed(1) {
            let stepped = world.step_one().expect("a proc moves the talk on");
            assert_eq!(stepped.misstep, None);
        }
        let mut fork = world.fork();

        // The fork's cable is cut: its second datagram never comes back.
        fork.state_mut().cut = true;
        while fork.step_one().is_some() {}
        assert_eq!(fork.state().from_server, echoed(1));
        let talker = socket(&fork, CLIENT_PORT).expect("the fork's talker waits");
        assert_eq!(talker.stack().heard, echoed(1));

        // The original's talker hears both, hears each send was done, ends,
        // and gives its port back.
        while world.step_one().is_some() {}
        assert_eq!(world.state().from_server, echoed(2));
        assert!(socket(&world, CLIENT_PORT).is_none());
        let client = port(world.state().machine(CLIENT), CLIENT_PORT);
        assert_eq!(world.state_mut().network.receiver(&client), None);
        let server = port(world.state().machine(SERVER), SERVER_PORT);
        assert!(world.state_mut().network.receiver(&server).is_some());
    }

    #[test]
    fn a_second_socket_on_a_held_port_is_refused_and_the_first_still_answers() {
        let mut world = lan(talk(), true);
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        assert_eq!(world.state().refused.len(), 2);
        assert_eq!(world.state().from_server, echoed(2));
    }

    #[test]
    fn a_socket_that_fills_its_node_drops_what_it_has_no_room_for() {
        const EACH: usize = 16 * 1024;
        let mut world = lan(
            vec![
                Opening {
                    addr: SERVER,
                    number: SERVER_PORT,
                    role: Role::Keep,
                    limit: EACH,
                },
                Opening {
                    addr: CLIENT,
                    number: CLIENT_PORT,
                    role: Role::Flood(64),
                    limit: UNLIMITED,
                },
            ],
            false,
        );
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        let keeper = socket(&world, SERVER_PORT).expect("the keeper lives");
        let kept = keeper.stack().kept.len();
        assert!(kept > 0 && kept < 64, "it kept {kept} of 64");
        assert!(keeper.0.holds() <= keeper.0.charges.bytes());
        assert!(keeper.0.charges.bytes() <= EACH);
    }

    /// A fork of a socket whose stack keeps what it got pays for what its
    /// stack keeps with its own budget, as the original does, so the fork
    /// holds what the original holds and its node stops it where the
    /// original's would.
    #[test]
    fn a_fork_pays_for_what_its_stack_keeps() {
        let mut world = lan(
            vec![
                Opening {
                    addr: SERVER,
                    number: SERVER_PORT,
                    role: Role::Keep,
                    limit: UNLIMITED,
                },
                Opening {
                    addr: CLIENT,
                    number: CLIENT_PORT,
                    role: Role::Flood(8),
                    limit: UNLIMITED,
                },
            ],
            false,
        );
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        let fork = world.fork();
        let keeper = socket(&world, SERVER_PORT).expect("the keeper lives");
        let forked = socket(&fork, SERVER_PORT).expect("the fork's keeper lives");
        assert!(!keeper.stack().kept.is_empty(), "the keeper kept datagrams");
        assert_eq!(forked.0.budget.used(), keeper.0.budget.used());
        assert_eq!(forked.0.holds(), keeper.0.holds());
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

    /// Opens a socket proc of its parts in a node of its own.
    struct Start<C, W>(Option<Parts<C, W>>);

    impl<S: Network, P, C: Layer, W> Step<S, P> for Start<C, W>
    where
        P: From<SocketProc<C, W>>,
    {
        type Output = Result<ProcId, InUse>;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<ProcId, InUse>> {
            let parts = self.0.take().expect("a start is stepped once");
            let node = env.child_budget(UNLIMITED);
            Poll::Ready(open(env, node, ROOM, parts))
        }
    }

    /// Hands each packet posted to the inbox it reads to the socket bound
    /// to its port, until `until`, and ends with what the server sent.
    struct Carry {
        read: LinkEnd,
        machines: [(IpAddr, MachineId); 2],
        until: Instant,
        from_server: Vec<Vec<u8>>,
    }

    impl<S: Network, P> Step<S, P> for Carry {
        type Output = Vec<Vec<u8>>;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Vec<Vec<u8>>> {
            if env.now() >= self.until {
                return Poll::Ready(std::mem::take(&mut self.from_server));
            }
            while let Ok(Some(packet)) = env.recv(self.read) {
                let Some((to, from, payload)) = route(&packet, &self.machines) else {
                    continue;
                };
                if from == SERVER_PORT {
                    self.from_server.push(payload);
                }
                if let Some(post) = env.state().network().receiver(&to) {
                    let _ = env.send(post, packet);
                }
            }
            env.wake_at(self.until).expect("the end is later than now");
            Poll::Pending
        }
    }

    /// Whether `port` is bound to a socket's proc.
    struct Bound(Port);

    impl<S: Network, P> Step<S, P> for Bound {
        type Output = bool;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<bool> {
            Poll::Ready(env.state().network().receiver(&self.0).is_some())
        }
    }

    /// A socket whose stack made more than its node holds runs no stack
    /// until the node has room, so a timer that comes due meanwhile waits
    /// with it: the socket waits for room, and its step neither asks for a
    /// time that has passed nor fires the timer.
    #[test]
    fn a_timer_that_comes_due_while_a_socket_waits_for_room_waits_with_it() {
        const PORT: u16 = 9;
        let mut world = lan(
            vec![Opening {
                addr: SERVER,
                number: PORT,
                role: Role::Hoard,
                limit: 1024,
            }],
            false,
        );
        let start = world.now();
        assert_eq!(world.step(start), Ok(Turn::Settled));
        let hoarder = socket(&world, PORT).expect("the hoarder is open");
        assert!(hoarder.0.holds() > hoarder.0.charges.bytes());
        // Past the timer, and long after.
        for later in [HOARD_TIMER * 2, Duration::from_secs(1)] {
            assert_eq!(world.step(start + later), Ok(Turn::Settled));
            let hoarder = socket(&world, PORT).expect("the hoarder waits for room");
            assert!(hoarder.0.timers.next().is_some(), "its timer has not fired");
        }
    }

    #[test]
    fn two_socket_procs_in_a_run_talk_and_the_talker_unbinds_its_port() {
        fictionet::block_on(fictionet::lab(Seed::from_u64(3), |fcx| async move {
            let [client_machine, server_machine] = fcx.run(Machines).await;
            let (read, to_net) = fcx.run(Inbox).await;
            let stack = |role| -> fictionet::RunBoxed<Datagrams<SocketAddr>> {
                fictionet::RunBoxed::new(Peer::new(role))
            };
            let sockets = [
                (server_machine, SERVER, SERVER_PORT, Role::Echo),
                (client_machine, CLIENT, CLIENT_PORT, Role::Talk),
            ];
            for (machine, addr, number, role) in sockets {
                let parts = parts(
                    machine,
                    addr,
                    number,
                    to_net,
                    stack(role),
                    fictionet::run::RunWake::default(),
                );
                fcx.run(Start(Some(parts))).await.expect("the port is free");
            }
            let machines = [(CLIENT, client_machine), (SERVER, server_machine)];
            let from_server = fcx
                .run(Carry {
                    read,
                    machines,
                    until: fcx.now() + Duration::from_secs(1),
                    from_server: Vec::new(),
                })
                .await;
            assert_eq!(from_server, echoed(2));
            assert!(!fcx.run(Bound(port(client_machine, CLIENT_PORT))).await);
            assert!(fcx.run(Bound(port(server_machine, SERVER_PORT))).await);
            Ok(())
        }))
        .unwrap();
    }

    #[test]
    fn a_full_network_keeps_the_next_packet_unchanged_and_completes_after_handoff() {
        let mut world: World<Lan, Proc<OnCable>> = World::new(Lan::new());
        let owner = world.spawn(None, Proc::<OnCable>::Own(Host::Cable(None)));
        let receiver = world.spawn(None, Proc::<OnCable>::Own(Host::Cable(None)));
        let room = fictionet::PACKET_COST + PacketBlocks::capacity(20 + 8 + 8);
        let (read, to_net) = world.enter(receiver, |env| env.inbox(Some(room))).unwrap();
        let (from_net, post) = world.enter(owner, |env| env.inbox(None)).unwrap();
        let machine = world.state_mut().machine(CLIENT);
        let mut peer = Peer::new(Role::Echo);
        let to = SocketAddr::new(SERVER, SERVER_PORT);
        peer.out = vec![
            (b"first".to_vec(), to, true),
            (b"second".to_vec(), to, true),
        ];
        let mut socket = SocketProc::new(
            parts(machine, CLIENT, CLIENT_PORT, to_net, peer, ()),
            from_net,
            post,
        );
        assert!(
            world
                .enter(owner, |env| socket.step(env))
                .unwrap()
                .is_pending()
        );
        assert_eq!(socket.0.sent, 1);
        assert_eq!(socket.0.out.len(), 1);
        let retained = socket
            .0
            .out
            .front()
            .unwrap()
            .packet
            .as_ref()
            .unwrap()
            .to_vec();
        let first = world
            .enter(receiver, |env| env.recv(read).unwrap().unwrap())
            .unwrap();
        let header = Header::parse_whole(&first).unwrap();
        assert_eq!(
            wire::Datagram::parse(&first[header.payload])
                .unwrap()
                .payload(),
            b"first"
        );
        assert!(
            world
                .enter(owner, |env| socket.step(env))
                .unwrap()
                .is_pending()
        );
        let second = world
            .enter(receiver, |env| env.recv(read).unwrap().unwrap())
            .unwrap();
        assert_eq!(&second[..], retained);
        assert!(socket.0.out.is_empty());
        assert_eq!(socket.0.sent, 1);
        assert!(world.next_misstep().is_none());
    }
}
