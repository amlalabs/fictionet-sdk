use std::convert::Infallible;
use std::net::{IpAddr, SocketAddr};
use std::sync::Arc;
use std::task::{Poll, Waker};

use fictionet::run::RunWake;
use fictionet::run::fabric::{MachineHandle, WeakMachine};
use fictionet::stdlib::layer::{
    self, Admit, Budget, DatagramCommand, DatagramEvent, Datagrams, Layer, Top,
};
use fictionet::stdlib::network::TaskWaker;
use fictionet::stdlib::network::{DatagramSocket, Port, Protocol, icmp};
use fictionet::sync::Mutex;
use fictionet::world::{Env, ProcId, Step};
use fictionet::{Cx, End, RecvError, RunBoxed};
use fictionet_buf::Audit;

pub use super::super::endpoint::Prepared;
use super::Settings;

use super::queue::{DATAGRAM_COST, QUEUE, Queue};
const SEND_WINDOW: usize = 64;

/// Starts a UDP machine on `inner`.
pub fn endpoint(fcx: &Cx, inner: impl Into<End>, addr: IpAddr) -> Endpoint {
    let (endpoint, prepared) = prepare_endpoint(fcx, inner, addr);
    prepared.start(fcx);
    endpoint
}

/// Stages a UDP machine and its wire until the returned preparation starts.
pub fn prepare_endpoint(fcx: &Cx, inner: impl Into<End>, addr: IpAddr) -> (Endpoint, Prepared) {
    let machine = MachineHandle::new(fcx, addr);
    let endpoint = Endpoint::staged(fcx, machine.clone());
    (
        endpoint,
        Prepared {
            machine,
            inner: Some(inner.into()),
        },
    )
}

/// One machine's UDP ports. Clones name the same machine.
#[derive(Clone)]
pub struct Endpoint {
    machine: MachineHandle,
}

impl Endpoint {
    pub(crate) fn staged(_: &Cx, machine: MachineHandle) -> Self {
        Self { machine }
    }
    pub(crate) fn on_refused(&self, observer: Arc<dyn Fn(SocketAddr, SocketAddr) + Send + Sync>) {
        self.machine.on_refused(Protocol::Udp, observer);
    }
    /// Chooses the headers of ICMP errors for closed UDP ports.
    pub fn icmp_options(&self, options: icmp::Options) {
        self.machine.udp_icmp_options(options);
    }
    /// Sets the machine's UDP admission and closed-port policies.
    pub fn settings(&self, settings: Settings) {
        self.machine.udp_settings(settings);
    }
    /// Joins a multicast group in this machine's address family.
    pub fn join(&self, group: IpAddr) -> fictionet::Result {
        self.machine.join(group)
    }
    /// Leaves a multicast group.
    pub fn leave(&self, group: IpAddr) {
        self.machine.leave(group);
    }
    /// Whether the port currently has a reservation.
    pub fn is_bound(&self, port: u16) -> bool {
        self.machine.is_reserved(Protocol::Udp, port)
    }

    /// Opens a socket. Port zero selects an ephemeral port.
    pub fn bind(&self, port: u16) -> Result<Socket, fictionet::Error> {
        let port = self
            .machine
            .reserve(Protocol::Udp, (port != 0).then_some(port))?;
        let budget = Budget::unlimited();
        let shared = Arc::new(Mutex::new(Shared {
            input: Queue::new(&budget, QUEUE, QUEUE / DATAGRAM_COST),
            output: Queue::new(&budget, usize::MAX, SEND_WINDOW),
            outstanding: 0,
            closed: false,
            released: false,
            reader: None,
            runner: None,
            budget,
            proc: None,
            replacing: false,
            failure: None,
        }));
        let attachment: Attachment = Arc::default();
        let attached = Arc::downgrade(&attachment);
        let closing = shared.clone();
        self.machine.on_release(Protocol::Udp, port, move || {
            let wake = {
                let mut shared = closing.lock();
                shared.released = true;
                shared.close()
            };
            let application = attached
                .upgrade()
                .and_then(|attached| attached.lock().take());
            drop(application);
            for waker in wake.into_iter().flatten() {
                waker.wake();
            }
        });
        install(&self.machine, port, shared.clone(), &attachment);
        Ok(Socket {
            machine: self.machine.clone(),
            port,
            shared,
            attachment,
            attached: false,
        })
    }
}

#[derive(Audit)]
struct Shared {
    input: Queue,
    output: Queue,
    outstanding: usize,
    closed: bool,
    released: bool,
    reader: Option<Waker>,
    runner: Option<Waker>,
    budget: Budget,
    #[audit(skip)]
    proc: Option<ProcId>,
    #[audit(skip)]
    replacing: bool,
    failure: Option<fictionet::Error>,
}

impl Shared {
    fn close(&mut self) -> [Option<Waker>; 2] {
        self.closed = true;
        self.input.clear();
        self.output.clear();
        [self.reader.take(), self.runner.take()]
    }
}

type Attachment = Arc<Mutex<Option<(RunBoxed<Datagrams<SocketAddr>>, Budget)>>>;

fn install(
    machine: &MachineHandle,
    number: u16,
    shared: Arc<Mutex<Shared>>,
    attachment: &Attachment,
) {
    let attachment = attachment.clone();
    let weak = machine.downgrade();
    let addr = machine.addr();
    let mut pending = Reservation {
        machine: weak,
        number,
        shared: shared.clone(),
        armed: true,
    };
    machine.submit(move |env, machine, node, post, entropy| {
        let (application, budget, old) = {
            let mut state = shared.lock();
            if state.released || state.closed {
                return;
            }
            let old = state.proc.take();
            let (application, budget) = match attachment.lock().take() {
                Some((application, budget)) => (application, budget),
                None if old.is_some() => {
                    state.proc = old;
                    pending.armed = false;
                    drop(pending);
                    return;
                }
                None => (
                    RunBoxed::new(Bridge {
                        shared: shared.clone(),
                    }),
                    state.budget.clone(),
                ),
            };
            (application, budget, old)
        };
        if let Some(old) = old {
            shared.lock().replacing = true;
            env.cancel(old);
            shared.lock().replacing = false;
        }
        let stack = RunBoxed::new(Bound {
            inner: application,
            reservation: pending,
        });
        let parts = super::Parts {
            port: Port {
                machine,
                protocol: Protocol::Udp,
                number,
            },
            addr,
            to_net: post,
            stack,
            budget,
            wake: RunWake::default(),
            entropy: entropy.child(fictionet::Label::Named("udp")),
            ip_id: 0,
        };
        match super::open(env, node, QUEUE, parts) {
            Ok(proc) => shared.lock().proc = Some(proc),
            Err(_) => {
                let wakers = shared.lock().close();
                for waker in wakers.into_iter().flatten() {
                    waker.wake();
                }
            }
        }
    });
}

/// One UDP port, with bounded, charged queues in both directions.
pub struct Socket {
    machine: MachineHandle,
    port: u16,
    shared: Arc<Mutex<Shared>>,
    attached: bool,
    attachment: Attachment,
}

impl Audit for Socket {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.shared.audit(held);
        self.attachment.audit(held);
        held.unseen::<MachineHandle>();
    }
}

impl Socket {
    /// The socket's local address and reserved port.
    pub fn local_addr(&self) -> SocketAddr {
        SocketAddr::new(self.machine.addr(), self.port)
    }

    /// Sends a datagram, dropping it if the socket's send window is full.
    pub fn send_to(&mut self, data: &[u8], to: SocketAddr) {
        if super::encoded_len(self.machine.addr(), to.ip(), data.len()).is_err() {
            return;
        }
        let wake = {
            let mut state = self.shared.lock();
            if state.closed || state.outstanding >= SEND_WINDOW {
                return;
            }
            let budget = state.budget.clone();
            if state.output.keep(&budget, data, to, true).is_err() {
                return;
            }
            state.outstanding += 1;
            state.runner.clone()
        };
        if let Some(waker) = wake {
            waker.wake();
        }
    }

    pub(crate) fn attach(
        mut self,
        application: RunBoxed<Datagrams<SocketAddr>>,
        budget: Budget,
    ) -> Attached {
        *self.attachment.lock() = Some((application, budget));
        self.attached = true;
        install(
            &self.machine,
            self.port,
            self.shared.clone(),
            &self.attachment,
        );
        Attached(self)
    }
}

#[derive(Audit)]
pub(crate) struct Attached(Socket);

impl<S: TaskWaker<P>, P> Step<S, P> for Attached {
    type Output = fictionet::Result;
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let mut state = self.0.shared.lock();
        if state.closed {
            return Poll::Ready(state.failure.take().map_or(Ok(()), Err));
        }
        state.reader = Some(env.state().task_waker());
        Poll::Pending
    }
}

impl Drop for Attached {
    fn drop(&mut self) {
        self.0.attached = false;
    }
}

impl<S: TaskWaker<P>, P> DatagramSocket<S, P> for Socket {
    fn poll_recv(
        &mut self,
        env: &mut Env<'_, S, P>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), RecvError>> {
        let mut state = self.shared.lock();
        if let Some((datagram, _header)) = state.input.pop_front() {
            let (bytes, peer) = datagram.into_parts();
            let wake = state.runner.clone();
            drop(state);
            if let Some(waker) = wake {
                waker.wake();
            }
            return Poll::Ready(Ok((bytes.to_vec(), peer)));
        }
        if state.closed {
            return Poll::Ready(Err(RecvError::Closed));
        }
        state.reader = Some(env.state().task_waker());
        Poll::Pending
    }
    fn send_to(&mut self, _: &mut Env<'_, S, P>, data: &[u8], to: SocketAddr) {
        Socket::send_to(self, data, to);
    }
}

impl Drop for Socket {
    fn drop(&mut self) {
        if self.attached {
            return;
        }
        let (proc, wake, release) = {
            let mut state = self.shared.lock();
            let release = !state.released;
            state.released = true;
            (state.proc.take(), state.close(), release)
        };
        if release {
            self.machine.release(Protocol::Udp, self.port);
        }
        for waker in wake.into_iter().flatten() {
            waker.wake();
        }
        if let Some(proc) = proc {
            self.machine.submit(move |env, _, _, _, _| env.cancel(proc));
        }
    }
}

#[derive(Audit)]
struct Bridge {
    shared: Arc<Mutex<Shared>>,
}

impl Layer for Bridge {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut layer::Env<'_, Infallible>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
        let wake = {
            let mut state = self.shared.lock();
            state.runner = Some(env.waker());
            match event {
                DatagramEvent::Datagram(datagram) => {
                    let budget = state.budget.clone();
                    if state.input.accept(&budget, datagram).is_err() {
                        return Ok(Admit::Taken);
                    }
                }
                DatagramEvent::Sent(count) => {
                    state.outstanding = state.outstanding.saturating_sub(count as usize)
                }
                DatagramEvent::Ended => state.closed = true,
            }
            state.reader.take()
        };
        if let Some(waker) = wake {
            waker.wake();
        }
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut layer::Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }
    fn advance(&mut self, env: &mut layer::Env<'_, Infallible>) -> Result<bool, Infallible> {
        self.shared.lock().runner = Some(env.waker());
        Ok(false)
    }
    fn take_command(
        &mut self,
        _: &mut layer::Env<'_, Infallible>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        self.shared
            .lock()
            .output
            .pop_front()
            .map(|(datagram, _header)| DatagramCommand::Send(datagram))
    }
    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Infallible> {
        None
    }
    fn is_terminal(&self) -> bool {
        let state = self.shared.lock();
        state.released || (state.closed && state.input.is_empty())
    }
}

type Report = <RunBoxed<Datagrams<SocketAddr>> as Layer>::Report;
type Error = <RunBoxed<Datagrams<SocketAddr>> as Layer>::Error;

#[derive(Audit)]
struct Reservation {
    armed: bool,
    #[audit(skip)]
    machine: WeakMachine,
    number: u16,
    shared: Arc<Mutex<Shared>>,
}

impl Drop for Reservation {
    fn drop(&mut self) {
        if !self.armed {
            return;
        }
        let (wake, release) = {
            let mut shared = self.shared.lock();
            if shared.replacing {
                return;
            }
            let release = !shared.released;
            shared.released = true;
            (shared.close(), release)
        };
        if release && let Some(machine) = self.machine.upgrade() {
            machine.release(Protocol::Udp, self.number);
        }
        for waker in wake.into_iter().flatten() {
            waker.wake();
        }
    }
}

#[derive(Audit)]
struct Bound {
    inner: RunBoxed<Datagrams<SocketAddr>>,
    reservation: Reservation,
}

impl Bound {
    fn outcome<T>(&self, result: Result<T, Error>) -> Result<T, Error> {
        result.map_err(|error| {
            let error = fictionet::Error::boxed(error);
            self.reservation.shared.lock().failure = Some(error.clone());
            error.into()
        })
    }
}

impl Layer for Bound {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = Report;
    type Timer = ();
    type Work = <RunBoxed<Datagrams<SocketAddr>> as Layer>::Work;
    type Done = ();
    type Error = Error;
    fn depth(&self) -> usize {
        self.inner.depth()
    }
    fn is_terminal(&self) -> bool {
        self.inner.is_terminal()
    }
    fn on_event(
        &mut self,
        env: &mut layer::Env<'_, Report>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Error> {
        let result = self.inner.on_event(env, event);
        self.outcome(result)
    }
    fn on_command(
        &mut self,
        env: &mut layer::Env<'_, Report>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Error> {
        let result = self.inner.on_command(env, command);
        self.outcome(result)
    }
    fn advance(&mut self, env: &mut layer::Env<'_, Report>) -> Result<bool, Error> {
        let result = self.inner.advance(env);
        self.outcome(result)
    }
    fn on_timer(&mut self, env: &mut layer::Env<'_, Report>, timer: ()) -> Result<(), Error> {
        let result = self.inner.on_timer(env, timer);
        self.outcome(result)
    }
    fn on_done(&mut self, env: &mut layer::Env<'_, Report>, done: ()) -> Result<(), Error> {
        let result = self.inner.on_done(env, done);
        self.outcome(result)
    }
    fn cancel(&mut self, env: &mut layer::Env<'_, Report>) {
        self.inner.cancel(env);
    }

    fn take_command(
        &mut self,
        env: &mut layer::Env<'_, Report>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        self.inner.take_command(env)
    }
    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Infallible> {
        None
    }
    fn take_work(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Self::Work> {
        self.inner.take_work(env)
    }
}

#[cfg(test)]
#[path = "facade_tests.rs"]
mod tests;
