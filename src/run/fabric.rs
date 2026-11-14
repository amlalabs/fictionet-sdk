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

use std::collections::BTreeMap;
use std::sync::Arc;
use std::task::{Context, Poll};

use super::task::RunWake;
use super::{AsyncProcs, AsyncState, Release, RunBoxed, RunProc, RunShared};
use crate::stdlib::network::net::{
    Change, ElementId, Fabric, FabricId, Listener, Ring, Role, Start,
};
use crate::stdlib::network::tcp::{self, Answered, DynAnswer};
use crate::stdlib::network::{
    Accepted, ConnError, Flow, InUse, Listen, Listeners, MachineId, Network, Port, TakeAccepted,
};
use crate::stdlib::proc::Procs;
use crate::stdlib::services::stack::Tunnel;
use crate::stdlib::world::net::WorldElem;
use crate::world::{BudgetId, Env, LinkEnd, ProcId, Step};
use crate::{BoxedConnection, Cx, End, Seed};

/// The fabric of a run: the world's elements, and the run's machines.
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
        state.machines.insert(machine, Seed(seed));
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
    now(
        fcx,
        Ring::new(
            fabric,
            Change::Attach {
                machine,
                element,
                role,
            },
        ),
    );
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
    let fabric = match now(fcx, FabricOfRun) {
        Some(fabric) => fabric,
        None => {
            let fabric = start(fcx, Fabric::new());
            now(fcx, KeepFabric(fabric));
            fabric
        }
    };
    open(fcx, fabric, None, plugs, element.into());
}

/// The step that gives the run's own fabric, once there is one.
struct FabricOfRun;

impl Step<AsyncState, RunProc> for FabricOfRun {
    type Output = Option<FabricId>;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Option<FabricId>> {
        Poll::Ready(env.state().fabric)
    }
}

/// The step that keeps `.0` as the run's own fabric.
struct KeepFabric(FabricId);

impl Step<AsyncState, RunProc> for KeepFabric {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<()> {
        env.state().fabric = Some(self.0);
        Poll::Ready(())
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
        let element = self.element.take().expect("an opening is stepped once");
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
type MakeStack = dyn Fn(&Flow) -> Option<(RunBoxed, Option<BoxedConnection>)> + Send + Sync;

/// What a run's program listens with ([`listen`]): what makes each
/// connection's stack, the post end of the inbox the machine rings for
/// each connection it accepts, the connections handed over for the
/// task to take ([`Accepting`]), and its own answer, if it has one,
/// which the run's state hands out ([`tcp::Answers`]). A task has no node
/// in the network proc's
/// tree, so its connections count in the machine's node.
pub struct RunListener {
    make: Box<MakeStack>,
    post: LinkEnd,
    /// The most connections that wait for the task to take them.
    backlog: usize,
    /// The task's end of each connection whose handshake is done, by its
    /// proc, until the task takes it with the [`Accepted`] the network's
    /// queue gives. A proc's id is never given again, so a flow reused
    /// before the accept names a connection of its own.
    handed: BTreeMap<ProcId, BoxedConnection>,
    /// Its say in each handshake, its own, if it has one.
    answer: Option<Box<DynAnswer>>,
}

impl Listener for RunListener {
    type Stack = RunBoxed;
    type Segments = Answered;
    type Wake = RunWake;

    /// The connection's stack, and a wake that holds the task's end of its
    /// bridge, if it has one, until the handshake is done: a connection
    /// that ends in its handshake drops it with its proc, and nothing waits
    /// for the task meanwhile.
    fn stack(&self, flow: &Flow) -> Option<(RunBoxed, RunWake)> {
        let (stack, conn) = (self.make)(flow)?;
        let wake = match conn {
            Some(conn) => RunWake::handing(Handover {
                conn,
                listener: self.post,
            }),
            None => RunWake::default(),
        };
        Some((stack, wake))
    }

    fn node(&self) -> Option<BudgetId> {
        None
    }

    fn post(&self) -> LinkEnd {
        self.post
    }

    fn backlog(&self) -> usize {
        self.backlog
    }
}

/// The task's end of a connection's bridge, which its wake hands to the
/// listener that accepted it once the handshake is done
/// ([`ConnectionWake::established`](crate::stdlib::network::ConnectionWake::established)).
pub(super) struct Handover {
    conn: BoxedConnection,
    /// The post end of the listener's inbox, which names the listener.
    listener: LinkEnd,
}

impl Handover {
    /// Keeps the connection the network queued as `accepted` for the task,
    /// with the listener that accepted it, if that listener still holds the
    /// port. Otherwise it is dropped, and the stack under it ends the
    /// connection.
    pub(super) fn hand(self, state: &mut AsyncState, accepted: &Accepted) {
        if let Some(listener) = state.listening(&accepted.flow.port)
            && listener.post == self.listener
        {
            listener.handed.insert(accepted.proc, self.conn);
        }
    }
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
            Some((RunBoxed::new(tunnel), Some(conn)))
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
    let (lease, inbox, post) = now(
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
        inbox,
        post,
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
    type Output = Result<(LinkEnd, LinkEnd, LinkEnd), InUse>;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
        if env.state().network().held(&self.port) {
            return Poll::Ready(Err(InUse::Port(self.port)));
        }
        let (inbox, post) = env.inbox(None);
        let listener = RunListener {
            make: self.make.take().expect("a listen is stepped once"),
            post,
            backlog: self.backlog,
            handed: BTreeMap::new(),
            answer: self.answer.take(),
        };
        let Poll::Ready(listened) = Listen::new(self.port, listener).step(env) else {
            unreachable!("a listen is done at once")
        };
        let lease = match listened {
            Ok(lease) => lease,
            Err(taken) => {
                env.close(inbox);
                return Poll::Ready(Err(taken));
            }
        };
        // Both ends go with the handle, from task to task, as an End's do.
        for end in [lease, inbox] {
            AsyncState::hold_to_use(env, end);
            AsyncState::let_go(env, end);
        }
        Poll::Ready(Ok((lease, inbox, post)))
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
    /// The read end of the inbox the machine rings.
    inbox: LinkEnd,
    /// Its post end, which names the listener.
    post: LinkEnd,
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
    ) -> Poll<Result<Accepted, ConnError>> {
        if fcx.is_cancelled() {
            return Poll::Ready(Err(ConnError::Cancelled));
        }
        let inbox = self.inbox;
        let mut take = TakeAccepted::new(self.port, inbox);
        self.run.step_in(cx, |env| {
            // The inbox is the task's while it waits there, as an End's is
            // while it receives.
            AsyncState::hold_to_use(env, inbox);
            take.step(env)
                .map(|accepted| accepted.ok_or(ConnError::Closed))
        })
    }

    /// The next connection accepted here, as [`poll_accept`](Self::poll_accept).
    pub async fn accept(&mut self, fcx: &Cx) -> Result<Accepted, ConnError> {
        std::future::poll_fn(|cx| self.poll_accept(fcx, cx)).await
    }
}

impl Drop for Listening {
    fn drop(&mut self) {
        let ends = [self.lease, self.inbox];
        let (port, post) = (self.port, self.post);
        let closed = self.run.lend.borrow(|env| {
            // The listener goes with the connections handed to it and not
            // taken, whose stacks then end them.
            let listeners = env.state().listeners();
            if listeners
                .get(&port)
                .is_some_and(|listened| listened.listener().post == post)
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
        let post = self.listening.post;
        loop {
            let accepted = self.listening.accept(fcx).await?;
            // The connection's end was handed over in the step that queued
            // it. An accepted connection with none here was handed to no
            // listener of this one's.
            let conn = fcx.run.state(|state| {
                let listener = state
                    .listening(&accepted.flow.port)
                    .filter(|listener| listener.post == post)?;
                listener.handed.remove(&accepted.proc)
            });
            if let Some(conn) = conn {
                return Ok((accepted.flow, conn));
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
