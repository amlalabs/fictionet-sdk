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
use crate::stdlib::network::tcp::NoSegments;
use crate::stdlib::network::{Accepted, ConnError, Flow, InUse, Listen, MachineId, Network, Port};
use crate::stdlib::proc::Procs;
use crate::stdlib::services::stack::Tunnel;
use crate::sync::Mutex;
use crate::world::{BudgetId, Env, LinkEnd, Step};
use crate::{BoxedConnection, Cx, End, Seed};

/// The fabric of a run: the stdlib's elements, and the run's machines.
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
/// its flow, or refuses it with `None`.
type MakeStack = dyn Fn(&Flow) -> Option<RunBoxed> + Send + Sync;

/// What a run's program listens with ([`listen`]): what makes each
/// connection's stack, and the post end of the inbox the machine rings for
/// each connection it accepts. A task has no node in the network proc's
/// tree, so its connections count in the machine's node.
pub struct RunListener {
    make: Arc<MakeStack>,
    post: LinkEnd,
}

impl Listener for RunListener {
    type Stack = RunBoxed;
    type Segments = NoSegments;
    type Wake = RunWake;

    fn stack(&self, flow: &Flow) -> Option<RunBoxed> {
        (self.make)(flow)
    }

    fn node(&self) -> Option<BudgetId> {
        None
    }

    fn post(&self) -> LinkEnd {
        self.post
    }
}

/// Listens on `port`, a port of a machine of `fcx`'s run ([`machine`]), as
/// a step of the task being polled. Each connection the machine accepts
/// there runs the stack `make` makes for its flow, or is refused with a RST
/// when `make` gives `None`. The connections count in the machine's node.
/// Refused when the port is held.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn listen(
    fcx: &Cx,
    port: Port,
    make: impl Fn(&Flow) -> Option<RunBoxed> + Send + Sync + 'static,
) -> Result<Listening, InUse> {
    let (lease, inbox) = now(
        fcx,
        RunListen {
            port,
            make: Some(Arc::new(make)),
        },
    )?;
    Ok(Listening {
        run: fcx.run.clone(),
        port,
        lease,
        inbox,
    })
}

/// Listens on `port` as [`listen`] does, for a task that takes each
/// connection as a [`BoxedConnection`] ([`Accepting::accept`]).
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn accepting(fcx: &Cx, port: Port) -> Result<Accepting, InUse> {
    let waiting: Arc<Mutex<BTreeMap<Flow, BoxedConnection>>> = Arc::default();
    let bridges = waiting.clone();
    let listening = listen(fcx, port, move |flow| {
        let (tunnel, conn) = Tunnel::bridge();
        bridges.lock().insert(*flow, conn);
        Some(RunBoxed::new(tunnel))
    })?;
    Ok(Accepting { listening, waiting })
}

/// The step of [`listen`]: makes the inbox, and listens.
struct RunListen {
    port: Port,
    make: Option<Arc<MakeStack>>,
}

impl Step<AsyncState, RunProc> for RunListen {
    type Output = Result<(LinkEnd, LinkEnd), InUse>;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
        if env.state().network().held(&self.port) {
            return Poll::Ready(Err(InUse::Port(self.port)));
        }
        let (inbox, post) = env.inbox(None);
        let listener = RunListener {
            make: self.make.take().expect("a listen is stepped once"),
            post,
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
        Poll::Ready(Ok((lease, inbox)))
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
        let (port, inbox) = (self.port, self.inbox);
        self.run.step_in(cx, |env| {
            loop {
                if let Some(accepted) = env.state().network().take_accepted(&port) {
                    return Poll::Ready(Ok(accepted));
                }
                // The inbox is the task's while it waits there, as an
                // End's is while it receives.
                AsyncState::hold_to_use(env, inbox);
                match env.recv(inbox) {
                    // A ring: a connection may be queued now.
                    Ok(Some(_)) => {}
                    Ok(None) => return Poll::Pending,
                    Err(_) => return Poll::Ready(Err(ConnError::Closed)),
                }
            }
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
        let closed = self.run.lend.borrow(|env| {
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
    /// The connection of each accepted flow, made with its stack, until a
    /// task takes it.
    waiting: Arc<Mutex<BTreeMap<Flow, BoxedConnection>>>,
}

impl Accepting {
    /// The next connection accepted, with its flow, which names its peer.
    /// [`ConnError::Cancelled`] once `fcx`'s region is cancelled.
    ///
    /// # Panics
    ///
    /// Outside the tasks of the run it listens in.
    pub async fn accept(&mut self, fcx: &Cx) -> Result<(Flow, BoxedConnection), ConnError> {
        loop {
            let accepted = self.listening.accept(fcx).await?;
            // A connection that ended before it was taken, as by a reset,
            // left the connection table: its stack and its connection go.
            let gone: Vec<Flow> = fcx.run.state(|state| {
                let network = state.network();
                self.waiting
                    .lock()
                    .keys()
                    .filter(|flow| network.connection(flow).is_none())
                    .copied()
                    .collect()
            });
            let mut waiting = self.waiting.lock();
            for flow in gone {
                waiting.remove(&flow);
            }
            if let Some(conn) = waiting.remove(&accepted.flow) {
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
