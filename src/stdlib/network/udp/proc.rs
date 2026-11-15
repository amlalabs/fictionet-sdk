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
use fictionet::stdlib::network::{InUse, Network, Port};
use fictionet::world::{Basis, BudgetId, Closed, Env, LinkEnd, ProcId, Rebase, Step};
use fictionet::{Packet, Stream};
use fictionet_buf::Fork;

use super::wire;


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

