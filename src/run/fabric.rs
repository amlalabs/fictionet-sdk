//! The run world's glue for the stdlib's network [`Fabric`]: a fabric
//! started and wired by the run's tasks, and the machines in it.
//!
//! A task's end reaches the fabric as a link end that belongs to no proc
//! ([`End::into_link`]), and the fabric learns of it as a [`Change`] rung
//! in ([`Ring`]). Each function here takes those steps in the step of the
//! task being polled, so a task wires an end and sends on its pair in one
//! go, and the fabric applies the change before it takes the packet.
//!
//! A machine of the run is an
//! [`EndHost`](crate::stdlib::network::net::EndHost): [`machine`] names one, and
//! [`attach`] puts it in a fabric. Its programs are the run's tasks, which
//! [`listen`] on its ports. The machine accepts each connection as a
//! connection proc of the world, whose stack the listener makes.

use std::sync::Arc;
use std::task::{Context, Poll};
use std::collections::{BTreeSet, VecDeque};
use std::net::{IpAddr, SocketAddr};

use super::task::RunWake;
use super::{AsyncProcs, AsyncState, Release, RunBoxed, RunProc, RunShared};
use crate::stdlib::network::net::{
    Change, Element, ElementId, Fabric, FabricId, Listener, Ring, Role, Start,
};
use crate::stdlib::network::tcp::{self, Answered, DynAnswer};
use crate::stdlib::network::{
    Accepted, ConnError, Flow, InUse, Listen, Listeners, MachineId, Network, Port, Protocol, TakeAccepted,
};
use crate::stdlib::proc::Procs;
use crate::stdlib::services::stack::Tunnel;
use crate::stdlib::world::net::WorldElem;
use crate::world::{BudgetId, Env, LinkEnd, ProcId, Step};
use crate::{BoxedConnection, Cx, End, Seed, Stream};

mod host;
pub use host::RunHost;

type MachineCommand = Box<dyn FnOnce(&mut Env<'_, AsyncState, RunProc>, MachineId, BudgetId, LinkEnd, &mut Stream) + Send>;

pub(super) struct MachineState {
    pub(super) seed: Seed,
    fabric: Option<FabricId>,
}

#[derive(Default)]
struct MachinePending {
    run: std::sync::Weak<RunShared>,
    ip: Option<host::Config>,
    observers: std::collections::BTreeMap<Protocol, Arc<dyn Fn(SocketAddr, SocketAddr) + Send + Sync>>,
    isolated: Option<Arc<dyn Fn(IpAddr) -> bool + Send + Sync>>,
    udp: crate::stdlib::network::udp::Settings,
    tcp: crate::stdlib::network::tcp::Settings,
    icmp: crate::stdlib::network::icmp::Options,
    groups: BTreeSet<IpAddr>,
    installed: Option<Installed>,
    commands: VecDeque<MachineCommand>,
    ports: std::collections::BTreeMap<(Protocol, u16), Reservation>,
    next_port: Option<u16>,
    closed: bool,
}

impl Drop for MachinePending {
    fn drop(&mut self) {
        if self.installed.is_some() {
            for reservation in self.ports.values_mut() {
                reservation.close.take();
            }
        }
        let Some(run) = self.run.upgrade() else { return; };
        match self.installed {
            Some(Installed::Proc(proc)) => run.release(Release::Proc(proc)),
            Some(Installed::Fabric(machine, fabric)) =>
                run.release(Release::Fabric(fabric, Change::Run { machine })),
            None => {}
        }
    }
}

#[derive(Clone, Copy)]
enum Installed {
    Fabric(MachineId, FabricId),
    Proc(ProcId),
}

#[derive(Default)]
struct Reservation {
    close: Option<Box<dyn FnOnce() + Send>>,
    #[cfg(feature = "explore")]
    ephemeral: bool,
}
impl Drop for Reservation {
    fn drop(&mut self) { if let Some(close) = self.close.take() { close(); } }
}

/// Staged declarations for a run's machine. Declaring services needs no
/// borrowed world environment; publication installs them in the fabric.
#[derive(Clone)]
pub struct MachineHandle {
    run: Arc<RunShared>,
    addr: IpAddr,
    seed: Seed,
    pending: Arc<crate::sync::Mutex<MachinePending>>,
}

/// A staged command can refer to its machine without keeping the queue
/// that owns that command alive.
#[derive(Clone)]
pub struct WeakMachine {
    run: std::sync::Weak<RunShared>,
    addr: IpAddr,
    seed: Seed,
    pending: std::sync::Weak<crate::sync::Mutex<MachinePending>>,
}

impl WeakMachine {
    /// Installs reset intent before releasing its stream, independently of frontend lifetime.
    pub(crate) fn reset_connection(&self, proc: ProcId, stream: Option<crate::stdlib::services::stack::TunnelConn>) {
        if let Some(run) = self.run.upgrade() {
            run.release(Release::ConnectionReset(proc, stream));
        }
    }
    /// The machine, while its declaration or installed state still lives.
    pub fn upgrade(&self) -> Option<MachineHandle> {
        Some(MachineHandle { run: self.run.upgrade()?, addr: self.addr, seed: self.seed, pending: self.pending.upgrade()? })
    }
}

impl MachineHandle {
    /// A reference suitable for a command kept in this machine's queue.
    pub fn downgrade(&self) -> WeakMachine {
        WeakMachine { run: Arc::downgrade(&self.run), addr: self.addr, seed: self.seed, pending: Arc::downgrade(&self.pending) }
    }
    /// Prepares a machine without publishing a route or starting a proc.
    pub fn new(fcx: &Cx, addr: IpAddr) -> Self {
        let mut seed = [0; 32];
        fcx.stream(crate::Label::Host(addr)).fill(&mut seed);
        let mut pending = MachinePending::default();
        pending.run = Arc::downgrade(&fcx.run);
        Self {
            run: fcx.run.clone(), addr, seed: Seed(seed),
            pending: Arc::new(crate::sync::Mutex::new(pending)),
        }
    }

    /// The machine's address.
    pub fn addr(&self) -> IpAddr {
        self.addr
    }

    pub(crate) fn on_refused(&self, protocol: Protocol, observer: Arc<dyn Fn(SocketAddr, SocketAddr) + Send + Sync>) {
        let previous = self.pending.lock().observers.insert(protocol, observer);
        drop(previous);
    }

    pub(crate) fn isolated_peers(&self, isolated: impl Fn(IpAddr) -> bool + Send + Sync + 'static) {
        let previous = self.pending.lock().isolated.replace(Arc::new(isolated));
        drop(previous);
    }

    pub(crate) fn peer_is_isolated(&self, peer: IpAddr) -> bool {
        let check = self.pending.lock().isolated.clone();
        check.is_some_and(|check| check(peer))
    }

    pub(crate) fn refused(&self, protocol: Protocol, peer: SocketAddr, local: SocketAddr) {
        let observer = self.pending.lock().observers.get(&protocol).cloned();
        if let Some(observer) = observer { observer(peer, local); }
    }

    pub(crate) fn tcp_settings(&self, settings: crate::stdlib::network::tcp::Settings) {
        self.pending.lock().tcp = settings;
    }

    pub(crate) fn transport_settings(&self) -> crate::stdlib::network::tcp::Settings {
        self.pending.lock().tcp
    }

    pub(crate) fn udp_settings(&self, settings: crate::stdlib::network::udp::Settings) {
        self.pending.lock().udp = settings;
    }

    pub(crate) fn udp_icmp_options(&self, options: crate::stdlib::network::icmp::Options) {
        self.pending.lock().icmp = options;
    }

    pub(crate) fn join(&self, group: IpAddr) -> crate::Result {
        if group.is_multicast() && group.is_ipv4() == self.addr.is_ipv4() {
            self.pending.lock().groups.insert(group);
            Ok(())
        } else {
            Err(crate::Error::msg(format!("{group} is not a multicast group {} can join", self.addr)))
        }
    }

    pub(crate) fn leave(&self, group: IpAddr) { self.pending.lock().groups.remove(&group); }

    pub(crate) fn is_reserved(&self, protocol: Protocol, port: u16) -> bool {
        self.pending.lock().ports.contains_key(&(protocol, port))
    }

    #[cfg(feature = "explore")]
    pub(crate) fn bindings(&self, protocol: Protocol) -> (Vec<u16>, Vec<(u16, usize)>, u16) {
        let pending = self.pending.lock();
        let listeners = pending.ports.iter().filter_map(|(&(kind, port), reservation)| (kind == protocol && !reservation.ephemeral).then_some(port)).collect();
        let reservations = pending.ports.keys().filter_map(|&(kind, port)| (kind == protocol).then_some((port, 1))).collect();
        (listeners, reservations, pending.next_port.unwrap_or(49152))
    }

    #[cfg(feature = "explore")]
    pub(crate) fn ephemeral_from(&self, port: u16) {
        assert!(port >= 49152, "an ephemeral cursor belongs to its range");
        self.pending.lock().next_port = Some(port);
    }

    /// Reserves a literal port, or an ephemeral port when none is given.
    pub fn reserve(&self, protocol: Protocol, port: Option<u16>) -> crate::Result<u16> {
        let mut pending = self.pending.lock();
        if let Some(port) = port {
            return if let std::collections::btree_map::Entry::Vacant(entry) = pending.ports.entry((protocol, port)) {
                entry.insert(Reservation::default());
                Ok(port)
            } else {
                Err(crate::Error::msg(format!("port {port} is already in use on {}", self.addr)))
            };
        }
        let mut port = pending.next_port.unwrap_or(49152);
        for _ in 49152..=u16::MAX {
            let candidate = port;
            port = port.checked_add(1).unwrap_or(49152);
            if let std::collections::btree_map::Entry::Vacant(entry) = pending.ports.entry((protocol, candidate)) {
                entry.insert(Reservation { #[cfg(feature = "explore")] ephemeral: true, close: None });
                pending.next_port = Some(port);
                return Ok(candidate);
            }
        }
        Err(crate::Error::msg("all ephemeral ports are in use"))
    }

    /// Gives back a synchronous port reservation.
    pub fn release(&self, protocol: Protocol, port: u16) {
        let reservation = self.pending.lock().ports.remove(&(protocol, port));
        drop(reservation);
    }

    pub(crate) fn close_lease(&self, end: LinkEnd) {
        self.run.release(Release::End(end));
    }

    pub(crate) fn on_release(&self, protocol: Protocol, port: u16, close: impl FnOnce() + Send + 'static) {
        let mut close = Some(Box::new(close) as Box<dyn FnOnce() + Send>);
        let (previous, retired) = {
            let mut pending = self.pending.lock();
            if pending.closed {
                (None, pending.ports.remove(&(protocol, port)))
            } else {
                (pending.ports.get_mut(&(protocol, port)).and_then(|reservation| std::mem::replace(&mut reservation.close, close.take())), None)
            }
        };
        drop(previous);
        drop(retired);
        if let Some(close) = close { close(); }
    }

    /// Queues a transport operation for the machine's own step.
    pub fn submit(&self, command: impl FnOnce(&mut Env<'_, AsyncState, RunProc>, MachineId, BudgetId, LinkEnd, &mut Stream) + Send + 'static) {
        let mut command: Option<MachineCommand> = Some(Box::new(command));
        let installed = {
            let mut pending = self.pending.lock();
            if !pending.closed { pending.commands.push_back(command.take().unwrap()); }
            pending.installed
        };
        if let Some(command) = command { drop(command); return; }
        match installed {
            Some(Installed::Fabric(machine, fabric)) => {
                if self.run.lend.borrow(|env| Ring::new(fabric, Change::Run { machine }).step(env)).is_none() {
                    self.run.release(Release::Fabric(fabric, Change::Run { machine }));
                }
            }
            Some(Installed::Proc(proc)) => {
                if self.run.lend.borrow(|env| env.ring(proc)).is_none() {
                    self.run.release(Release::Proc(proc));
                }
            }
            None => {}
        }
    }

    pub(crate) fn end_ingress(&self) {
        let commands = {
            let mut pending = self.pending.lock();
            pending.closed = true;
            std::mem::take(&mut pending.commands)
        };
        drop(commands);
    }

    pub(crate) fn discard_pending(&self) {
        let (ports, commands) = {
            let mut pending = self.pending.lock();
            if pending.installed.is_some() { return; }
            (std::mem::take(&mut pending.ports), std::mem::take(&mut pending.commands))
        };
        for (_, reservation) in ports { drop(reservation); }
        drop(commands);
    }

    /// Registers the staged machine before its attachment is published.
    pub fn install_in(&self, env: &mut Env<'_, AsyncState, RunProc>, fabric: FabricId) -> MachineId {
        let mut pending = self.pending.lock();
        if let Some(installed) = pending.installed {
            let Installed::Fabric(machine, owner) = installed else {
                panic!("a mounted machine cannot join a fabric");
            };
            assert_eq!(fabric, owner, "a machine belongs to one fabric");
            return machine;
        }
        let machine = env.state().network().add_machine();
        env.state().machines.insert(machine, MachineState { seed: self.seed, fabric: Some(fabric) });
        env.state().machine_commands.insert(machine, self.downgrade());
        pending.installed = Some(Installed::Fabric(machine, fabric));
        machine
    }

    /// Runs a standalone machine directly on its wire.
    pub(crate) fn mount_in(&self, env: &mut Env<'_, AsyncState, RunProc>, cx: &Cx, wire: End) -> MachineId {
        assert!(self.pending.lock().installed.is_none(), "a machine is mounted once");
        let Poll::Ready(wire) = wire.into_link(cx).step(env) else {
            unreachable!("a wire transfers immediately")
        };
        env.take(wire);
        let machine = env.state().network().add_machine();
        env.state().machines.insert(machine, MachineState { seed: self.seed, fabric: None });
        env.state().machine_commands.insert(machine, self.downgrade());
        let host = RunHost::on_wire(env, machine, wire).expect("the machine was registered");
        self.pending.lock().installed = Some(Installed::Proc(host));
        machine
    }

    pub(super) fn run(&self, env: &mut Env<'_, AsyncState, RunProc>, machine: MachineId, node: BudgetId, post: LinkEnd, entropy: &mut Stream) {
        let commands = std::mem::take(&mut self.pending.lock().commands);
        for command in commands {
            command(env, machine, node, post, entropy);
        }
    }
}

/// A runtime callback adapted to the generic filter element.
pub type RunFilter = crate::stdlib::network::Filter<
    Box<dyn FnMut(crate::stdlib::network::Direction, &crate::Packet) -> bool + Send>,
>;

/// The run's network fabric.
pub type RunFabric = Fabric<<AsyncProcs as Procs>::Element, <AsyncProcs as Procs>::Machine>;

/// Starts `fabric` in `fcx`'s run, as a step of the task being polled,
/// and returns its name, for [`wire`]. It is a proc under no task, so it
/// is no task the run waits for: it runs as long as the run. When the
/// tasks that hold the far ends of its wires end, as when their region is
/// cancelled, those ends close, the fabric forgets them, and it holds
/// nothing more.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn start(fcx: &Cx, fabric: RunFabric) -> FabricId {
    now(fcx, Start::new(fabric))
}

/// Wires `end`, a task's end in `fcx`'s run, to `element` of fabric
/// `fabric` in `role`, as a step of the task being polled: the fabric
/// applies it before it takes any packet sent after this call. The far end
/// of `end`'s pair stays with the task that holds it. An end the element
/// refuses is closed, as is one wired to a fabric that has ended.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run, and when another task waits to
/// receive at `end`.
pub fn wire(fcx: &Cx, fabric: FabricId, element: ElementId, end: End, role: Role) {
    let end = now(fcx, end.into_link(fcx));
    now(fcx, Ring::new(fabric, Change::Plug { element, end, role }));
}

/// Opens an element while the caller holds the world's environment.
pub(crate) fn open_in(
    env: &mut Env<'_, AsyncState, RunProc>,
    fcx: &Cx,
    fabric: FabricId,
    join: Option<(ElementId, Role)>,
    plugs: Vec<(End, Role)>,
    element: WorldElem,
) {
    let plugs = plugs.into_iter().map(|(end, role)| {
        let Poll::Ready(end) = end.into_link(fcx).step(env) else {
            unreachable!("an end is handed over in one step")
        };
        (end, role)
    }).collect();
    let _ = Opening { fabric, join, plugs, element: Some(element) }.step(env);
}

/// Names a new machine of `fcx`'s run, with a random stream of its own
/// drawn from the run's, for [`attach`] and [`listen`].
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn machine(fcx: &Cx) -> MachineId {
    let mut seed = [0; 32];
    fcx.fill_random(&mut seed);
    fcx.run.state(|state| {
        let machine = state.network().add_machine();
        state.machines.insert(machine, MachineState { seed: Seed(seed), fabric: None });
        machine
    })
}

/// Attaches `machine` to `element` of fabric `fabric` in `role`, as a
/// step of the task being polled: the fabric opens it as an
/// [`EndHost`](crate::stdlib::network::net::EndHost)
/// before it takes any packet sent after this call.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn attach(fcx: &Cx, fabric: FabricId, machine: MachineId, element: ElementId, role: Role) {
    fcx.run.state(|state| {
        if let Some(machine) = state.machines.get_mut(&machine) { machine.fabric = Some(fabric); }
    });
    now(
        fcx,
        Ring::new(
            fabric,
            Change::Attach {
                through: None,
                machine,
                element,
                role,
            },
        ),
    );
}

/// Attaches a staged machine, optionally through an element owned by it.
pub(crate) fn attach_in(
    env: &mut Env<'_, AsyncState, RunProc>,
    fabric: FabricId,
    machine: MachineId,
    element: ElementId,
    role: Role,
    through: Option<WorldElem>,
) {
    if !env.state().network().has_fabric(fabric) {
        if let Some(mut element) = through { element.retire(env.now(), &mut env.room()); }
        return;
    }
    let through = through.map(|element| {
        let key = env.state().network().add_element();
        env.state().opening.insert(key, element);
        key
    });
    let _ = Ring::new(fabric, Change::Attach { machine, element, role, through }).step(env);
}

/// Opens `element` as an element of fabric `fabric` ([`Change::Open`]),
/// joined to an element if `join` names one, and wires each end in
/// `plugs`, a task's end in `fcx`'s run, to it in its role, as a step of
/// the task being polled: the run's world keeps `element` under a new key
/// until the fabric takes it. When the far end of any of the ends closes,
/// the element goes, and the rest of its ends close. An element the fabric
/// refuses, or that is opened in a fabric that has ended, goes, and every
/// end closes.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run, and when another task waits to
/// receive at one of the ends.
pub fn open(
    fcx: &Cx,
    fabric: FabricId,
    join: Option<(ElementId, Role)>,
    plugs: Vec<(End, Role)>,
    element: WorldElem,
) {
    let plugs = plugs
        .into_iter()
        .map(|(end, role)| (now(fcx, end.into_link(fcx)), role))
        .collect();
    now(
        fcx,
        Opening {
            fabric,
            join,
            plugs,
            element: Some(element),
        },
    );
}

/// Puts `element` in the run's own fabric, joined to nothing, and wires
/// each end in `plugs`, a task's end in `fcx`'s run, to it in its role, as
/// [`open`] does. The run has one such fabric, started the first time an
/// element is put in it. What a task that holds the far end of one of the
/// ends sends goes through the element at once, in the same turn.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run, and when another task waits to
/// receive at one of the ends.
pub fn add(fcx: &Cx, element: impl Into<WorldElem>, plugs: Vec<(End, Role)>) {
    let fabric = now(fcx, FabricOfRun);
    open(fcx, fabric, None, plugs, element.into());
}

/// Starts the run's fabric once and returns it on every later call.
struct FabricOfRun;

impl Step<AsyncState, RunProc> for FabricOfRun {
    type Output = FabricId;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<FabricId> {
        if let Some(fabric) = env.state().fabric {
            return Poll::Ready(fabric);
        }
        let Poll::Ready(fabric) = Start::new(Fabric::new()).step(env) else {
            unreachable!("a fabric starts in one step")
        };
        env.state().fabric = Some(fabric);
        Poll::Ready(fabric)
    }
}

/// The step of [`open`]: keeps the element under a new key, and rings the
/// fabric with the change that opens it.
struct Opening {
    fabric: FabricId,
    join: Option<(ElementId, Role)>,
    plugs: Vec<(LinkEnd, Role)>,
    element: Option<WorldElem>,
}

impl Step<AsyncState, RunProc> for Opening {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<()> {
        let key = env.state().network().add_element();
        let mut element = self.element.take().expect("an opening is stepped once");
        if !env.state().network().has_fabric(self.fabric) {
            element.retire(env.now(), &mut env.room());
            for (end, _) in self.plugs.drain(..) { env.take(end); env.close(end); }
            return Poll::Ready(());
        }
        env.state().opening.insert(key, element);
        let change = Change::Open {
            key,
            join: self.join.take(),
            plugs: std::mem::take(&mut self.plugs),
        };
        Ring::new(self.fabric, change).step(env)
    }
}

/// Takes `step`, which is done in one step, as a step of the task being
/// polled in `fcx`'s run, and returns its output.
fn now<T: Step<AsyncState, RunProc>>(fcx: &Cx, mut step: T) -> T::Output {
    match fcx.run.lend.borrow(|env| step.step(env)) {
        Some(Poll::Ready(out)) => out,
        Some(Poll::Pending) => unreachable!("a start, a hand-over and a ring are done in one step"),
        None => panic!("a fabric in a run is started and wired from the run's tasks"),
    }
}

/// What makes the stack of each connection a run's listener accepts, from
/// its flow, with the task's end of a bridge to the stack if the task takes
/// the connection through one, or refuses it with `None`.
type MakeStack = dyn Fn(&Flow) -> Option<(RunBoxed, Option<AcceptedConnection>)> + Send + Sync;

/// The application value carried by one entry in the listener's accept queue.
pub struct AcceptedConnection(pub(crate) AcceptedKind);

pub(crate) enum AcceptedKind {
    Bridge(BoxedConnection),
    Tcp(tcp::TcpConnection),
    Application(tcp::ConnectionRecord),
}

impl AcceptedConnection {
    pub(crate) fn record(&self) -> Option<tcp::ConnectionRecord> {
        match &self.0 {
            AcceptedKind::Tcp(connection) => Some(connection.record.clone()),
            AcceptedKind::Application(record) => Some(record.clone()),
            AcceptedKind::Bridge(_) => None,
        }
    }

    fn into_boxed(self) -> Option<BoxedConnection> {
        match self.0 {
            AcceptedKind::Bridge(connection) => Some(connection),
            AcceptedKind::Tcp(connection) => Some(Box::new(connection.accepted())),
            AcceptedKind::Application(_) => None,
        }
    }
}

/// What a run's program listens with ([`listen`]): what makes each
/// connection's stack, the post end of the inbox the machine rings for
/// each connection it accepts, the connections handed over for the
/// task to take ([`Accepting`]), and its own answer, if it has one,
/// which the run's state hands out ([`tcp::Answers`]). A task has no node
/// in the network proc's
/// tree, so its connections count in the machine's node.
pub struct RunListener {
    pub(crate) make: Box<MakeStack>,
    pub(crate) factory: tcp::Factory,
    /// The most connections that wait for the task to take them.
    pub(crate) backlog: usize,
    pub(crate) syn_backlog: usize,
    pub(crate) settings: tcp::Settings,
    pub(crate) wire: tcp::Wire,
    pub(crate) room: usize,
    /// Its say in each handshake, its own, if it has one.
    pub(crate) answer: Option<Box<DynAnswer>>,
}

impl Listener for RunListener {
    type Factory = tcp::Factory;
    fn factory(&self) -> tcp::Factory { self.factory.clone() }
    type Connection = Option<AcceptedConnection>;
    type Stack = RunBoxed;
    type Transport = tcp::Stack;
    type Segments = Answered;
    type Wake = RunWake;

    fn stack(&self, flow: &Flow) -> Option<(RunBoxed, RunWake, Option<AcceptedConnection>)> {
        let (stack, connection) = (self.make)(flow)?;
        Some((stack, RunWake::default(), connection))
    }

    fn node(&self) -> Option<BudgetId> {
        None
    }

    fn settings(&self) -> tcp::Settings { self.settings }
    fn wire(&self) -> tcp::Wire { self.wire }
    fn room(&self) -> usize { self.room }

    fn backlog(&self) -> usize {
        self.backlog
    }

    fn syn_backlog(&self) -> usize { self.syn_backlog }
}

/// Each run listener's answer is its own, made at run time.
impl tcp::Answers for AsyncState {
    type Answer = Box<DynAnswer>;

    fn answer(&mut self, port: &Port) -> Option<&mut Box<DynAnswer>> {
        self.listening(port)?.answer.as_mut()
    }
}

/// Listens on `port`, a port of a machine of `fcx`'s run ([`machine`]), as
/// a step of the task being polled. Each connection the machine accepts
/// there runs the stack `make` makes for its flow, or is refused with a RST
/// when `make` gives `None`. The connections count in the machine's node.
/// At most `backlog` connections whose handshake is done wait to be taken
/// ([`Listener::backlog`]). Refused when the port is held.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn listen(
    fcx: &Cx,
    port: Port,
    backlog: usize,
    make: impl Fn(&Flow) -> Option<RunBoxed> + Send + Sync + 'static,
) -> Result<Listening, InUse> {
    listen_with(
        fcx,
        port,
        backlog,
        Box::new(move |flow| Some((make(flow)?, None))),
        None,
    )
}

/// Listens on `port` as [`listen`] does, for a task that takes each
/// connection as a [`BoxedConnection`] ([`Accepting::accept`]). Each
/// connection's stack is a bridge whose other end the connection hands the
/// listener at the end of its handshake. With an `answer`, the listener has
/// that say in each handshake ([`tcp::Answer`]); it is the listener's own,
/// as one port's [`AnswerFor`](crate::stdlib::world::net::AnswerFor) makes
/// one for each listener.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn accepting(
    fcx: &Cx,
    port: Port,
    backlog: usize,
    answer: Option<Box<DynAnswer>>,
) -> Result<Accepting, InUse> {
    let listening = listen_with(
        fcx,
        port,
        backlog,
        Box::new(|_| {
            let (tunnel, conn) = Tunnel::bridge();
            Some((RunBoxed::new(tunnel), Some(AcceptedConnection(AcceptedKind::Bridge(Box::new(conn))))))
        }),
        answer,
    )?;
    Ok(Accepting { listening })
}

/// Listens on `port` with `make`, as [`listen`] and [`accepting`] do.
fn listen_with(
    fcx: &Cx,
    port: Port,
    backlog: usize,
    make: Box<MakeStack>,
    answer: Option<Box<DynAnswer>>,
) -> Result<Listening, InUse> {
    let (lease, owner) = now(
        fcx,
        RunListen {
            port,
            backlog,
            make: Some(make),
            answer,
        },
    )?;
    Ok(Listening {
        run: fcx.run.clone(),
        port,
        lease,
        owner,
    })
}

/// The step of [`listen`]: makes the inbox, and listens.
struct RunListen {
    port: Port,
    backlog: usize,
    make: Option<Box<MakeStack>>,
    answer: Option<Box<DynAnswer>>,
}

impl Step<AsyncState, RunProc> for RunListen {
    type Output = Result<(LinkEnd, ProcId), InUse>;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
        if env.state().network().held(&self.port) {
            return Poll::Ready(Err(InUse::Port(self.port)));
        }
        let listener = RunListener {
            factory: tcp::Factory::default(),
            make: self.make.take().expect("a listen is stepped once"),
            backlog: self.backlog,
            syn_backlog: tcp::BACKLOG,
            settings: tcp::Settings::default(),
            wire: tcp::Wire::default(),
            room: tcp::ROOM,
            answer: self.answer.take(),
        };
        let caller = env.id();
        let fabric = env.state().machines.get(&self.port.machine).and_then(|machine| machine.fabric);
        let owner = fabric.and_then(|fabric| env.state().network().fabric_proc(fabric))
            .expect("a runtime listener belongs to an attached machine");
        let listened = env.enter(owner, |env| {
            let Poll::Ready(listened) = Listen::new(self.port, listener).step(env) else {
                unreachable!("a listen is done at once")
            };
            if let Ok(end) = listened { env.give(end, caller); }
            listened
        }).expect("an attached fabric is live");
        env.ring(owner);
        let lease = match listened {
            Ok(lease) => lease,
            Err(taken) => {
                return Poll::Ready(Err(taken));
            }
        };
        // Both ends go with the handle, from task to task, as an End's do.
        for end in [lease] {
            AsyncState::hold_to_use(env, end);
            AsyncState::let_go(env, end);
        }
        let owner = env.state().network().holder(&self.port).expect("listener owner");
        Poll::Ready(Ok((lease, owner)))
    }
}

/// A port a run's task listens on ([`listen`]). Dropping it gives the port
/// back, as the world steps the port's lease in that turn: the machine
/// refuses new connections there, and those accepted and not taken are
/// forgotten.
pub struct Listening {
    run: Arc<RunShared>,
    port: Port,
    /// The end that holds the port.
    lease: LinkEnd,
    owner: ProcId,
}

impl Listening {
    /// The port.
    pub fn port(&self) -> Port {
        self.port
    }

    /// The oldest connection the machine accepted here that is not taken,
    /// taken now, or a wait in the step of the task polled with `cx` for
    /// the machine's next ring. [`ConnError::Cancelled`] once `fcx`'s
    /// region is cancelled.
    ///
    /// # Panics
    ///
    /// Outside the tasks of the run it listens in.
    pub fn poll_accept(
        &mut self,
        fcx: &Cx,
        cx: &mut Context<'_>,
    ) -> Poll<Result<(Accepted, Option<AcceptedConnection>), ConnError>> {
        if fcx.is_cancelled() {
            return Poll::Ready(Err(ConnError::Cancelled));
        }
        let mut take = TakeAccepted::new(self.port);
        self.run.step_in(cx, |env| {
            take.step(env)
                .map(|accepted| accepted.ok_or(ConnError::Closed))
        })
    }

    /// The next connection accepted here, as [`poll_accept`](Self::poll_accept).
    pub async fn accept(&mut self, fcx: &Cx) -> Result<(Accepted, Option<AcceptedConnection>), ConnError> {
        std::future::poll_fn(|cx| self.poll_accept(fcx, cx)).await
    }
}

impl Drop for Listening {
    fn drop(&mut self) {
        let ends = [self.lease];
        let (port, owner) = (self.port, self.owner);
        let closed = self.run.lend.borrow(|env| {
            // The listener goes with the connections handed to it and not
            // taken, whose stacks then end them.
            let listeners = env.state().listeners();
            if listeners
                .get(&port)
                .is_some_and(|listened| listened.lease() == owner)
            {
                listeners.remove(&port);
            }
            for end in ends {
                AsyncState::hold(env, end);
                env.close(end);
                AsyncState::let_go(env, end);
            }
        });
        if closed.is_none() {
            for end in ends {
                self.run.release(Release::End(end));
            }
        }
    }
}

/// A port a run's task listens on and takes each connection from as a
/// [`BoxedConnection`] ([`accepting`]).
pub struct Accepting {
    listening: Listening,
}

impl Accepting {
    /// The next connection accepted, with its flow, which names its peer.
    /// [`ConnError::Cancelled`] once `fcx`'s region is cancelled. A
    /// connection that ended after its handshake and before it was taken,
    /// as by a reset, is given all the same: its reads say how it ended.
    ///
    /// # Panics
    ///
    /// Outside the tasks of the run it listens in.
    pub async fn accept(&mut self, fcx: &Cx) -> Result<(Flow, BoxedConnection), ConnError> {
        loop {
            let (accepted, connection) = self.listening.accept(fcx).await?;
            if let Some(connection) = connection.and_then(AcceptedConnection::into_boxed) {
                return Ok((accepted.flow, connection));
            }
        }
    }

    /// The port.
    pub fn port(&self) -> Port {
        self.listening.port()
    }
}

#[cfg(test)]
mod tests;
