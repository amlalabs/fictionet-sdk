use std::any::Any;
use std::net::SocketAddr;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use fictionet::run::fabric::WeakMachine;
use fictionet::stdlib::layer::{Audit, Chunk, Held};
use fictionet::stdlib::network::TaskWaker;
use fictionet::stdlib::network::{ConnError, Connection, MachineId, Network, Protocol, Read};
use fictionet::stdlib::services::stack::TunnelConn;
use fictionet::sync::Mutex;
use fictionet::time::Duration;
use fictionet::world::{Env, ProcId};

use super::{ConnectionChange, Handshake};

/// The run keeps this record until the transport retires. Application
/// handles share its observations without owning core resources.
#[derive(Clone)]
pub(crate) struct ConnectionRecord(Arc<Mutex<Life>>);

#[derive(Clone)]
pub(super) struct WeakRecord(std::sync::Weak<Mutex<Life>>);
impl WeakRecord {
    pub(super) fn upgrade(&self) -> Option<ConnectionRecord> {
        self.0.upgrade().map(ConnectionRecord)
    }
}

pub(crate) type Ready = Arc<Mutex<Option<Waker>>>;

struct Life {
    machine: WeakMachine,
    proc: Option<ProcId>,
    machine_id: Option<MachineId>,
    opening: Option<Result<(), ConnError>>,
    failure: Option<ConnError>,
    handshake: Option<Handshake>,
    gone: bool,
    waiters: Vec<Waker>,
    held: Vec<Box<dyn Any + Send>>,
    ready: Option<Ready>,
    remote: SocketAddr,
    reserved: Option<u16>,
}

impl Audit for ConnectionRecord {
    fn audit(&self, held: &mut Held) {
        if !held.first(Arc::as_ptr(&self.0)) {
            return;
        }
        let life = self.0.lock();
        if !life.held.is_empty() {
            held.unseen::<dyn Any + Send>();
        }
        if !life.waiters.is_empty()
            || life
                .ready
                .as_ref()
                .is_some_and(|ready| ready.lock().is_some())
        {
            held.unseen::<Waker>();
        }
        // The handshake contains wire values and shared option arrays.
        // It retains no paid buffers; the machine reference is weak.
    }
}

impl ConnectionRecord {
    pub(super) fn downgrade(&self) -> WeakRecord {
        WeakRecord(Arc::downgrade(&self.0))
    }
    pub(crate) fn new(
        machine: WeakMachine,
        ready: Option<Ready>,
        remote: SocketAddr,
        reserved: Option<u16>,
    ) -> Self {
        Self(Arc::new(Mutex::new(Life {
            machine,
            proc: None,
            machine_id: None,
            opening: None,
            failure: None,
            handshake: None,
            gone: false,
            waiters: Vec::new(),
            held: Vec::new(),
            ready,
            remote,
            reserved,
        })))
    }

    pub(crate) fn registered(&self, proc: ProcId, machine: MachineId) {
        let mut life = self.0.lock();
        life.proc = Some(proc);
        life.machine_id = Some(machine);
    }

    pub(crate) fn changed(&self, change: ConnectionChange, handshake: Option<&Handshake>) {
        let (wakers, held, ready, release) = {
            let mut life = self.0.lock();
            match change {
                ConnectionChange::Connected => {
                    if life.gone {
                        return;
                    }
                    life.opening = Some(Ok(()));
                    life.handshake = handshake.cloned();
                }
                ConnectionChange::Failed(error) => {
                    life.opening.get_or_insert(Err(error));
                    life.failure.get_or_insert(error);
                    life.gone = true;
                }
                ConnectionChange::Gone | ConnectionChange::Retired => {
                    life.opening.get_or_insert(Err(ConnError::Closed));
                    life.gone = true;
                }
            }
            let held = if life.gone {
                std::mem::take(&mut life.held)
            } else {
                Vec::new()
            };
            let release = if matches!(change, ConnectionChange::Retired)
                || (life.gone && life.proc.is_none())
            {
                life.reserved
                    .take()
                    .map(|port| (life.machine.clone(), port))
            } else {
                None
            };
            (
                std::mem::take(&mut life.waiters),
                held,
                life.ready.as_ref().and_then(|ready| ready.lock().take()),
                release,
            )
        };
        if let Some((machine, port)) = release
            && let Some(machine) = machine.upgrade()
        {
            machine.release(Protocol::Tcp, port);
        }
        drop(held);
        for waker in wakers {
            waker.wake();
        }
        if let Some(ready) = ready {
            ready.wake();
        }
    }

    fn wait(life: &mut Life, waker: &Waker) {
        if !life.waiters.iter().any(|old| old.will_wake(waker)) {
            life.waiters.push(waker.clone());
        }
    }

    pub(crate) fn opened(&self, waker: &Waker) -> Poll<Result<(), ConnError>> {
        let mut life = self.0.lock();
        if let Some(result) = life.opening {
            return Poll::Ready(result);
        }
        Self::wait(&mut life, waker);
        Poll::Pending
    }

    pub(crate) fn handshake(&self) -> Option<Handshake> {
        self.0.lock().handshake.clone()
    }
    #[cfg(feature = "explore")]
    pub(super) fn client(&self) -> Option<(SocketAddr, SocketAddr)> {
        let life = self.0.lock();
        Some((
            SocketAddr::new(life.machine.upgrade()?.addr(), life.reserved?),
            life.remote,
        ))
    }
    pub(crate) fn remote(&self) -> SocketAddr {
        self.0.lock().remote
    }
    pub(crate) fn machine(&self) -> Option<MachineId> {
        self.0.lock().machine_id
    }
    pub(crate) fn gone(&self) -> bool {
        self.0.lock().gone
    }
}

/// One connection's application stream. Its transport is a machine-owned proc.
pub struct TcpConnection {
    pub(crate) _machine: fictionet::run::fabric::MachineHandle,
    pub(crate) stream: TunnelConn,
    pub(crate) record: ConnectionRecord,
    pub(crate) local: SocketAddr,
    pub(crate) remote: SocketAddr,
    pub(crate) handshake: Option<Handshake>,
}

impl Audit for TcpConnection {
    fn audit(&self, held: &mut Held) {
        self.stream.audit(held);
        self.record.audit(held);
        held.unseen::<fictionet::run::fabric::MachineHandle>();
    }
}

impl TcpConnection {
    /// The remote address and port.
    pub fn peer_addr(&self) -> SocketAddr {
        self.remote
    }
    /// The local address and port.
    pub fn local_addr(&self) -> SocketAddr {
        self.local
    }
    /// The completed handshake of an accepted connection.
    pub fn handshake(&self) -> Option<&Handshake> {
        self.handshake.as_ref()
    }
    /// Resets the connection and releases this stream handle.
    pub fn reset(self) {
        self.gone_watch().reset_when(Some(self.stream));
    }
    /// Watches transport retirement independently of the stream handle.
    pub fn gone_watch(&self) -> GoneWatch {
        GoneWatch {
            record: self.record.clone(),
        }
    }
    /// Keeps `item` until reset, timeout, closure, or entry into TIME-WAIT.
    pub fn hold_until_gone(&self, item: Box<dyn Any + Send>) {
        self.gone_watch().hold_until_gone(item);
    }
    pub(crate) fn accepted(mut self) -> Self {
        self.handshake = self.record.0.lock().handshake.clone();
        self
    }
}

/// A transport retirement watch that survives handing the stream to another layer.
#[derive(Clone)]
pub struct GoneWatch {
    pub(crate) record: ConnectionRecord,
}

impl Audit for GoneWatch {
    fn audit(&self, held: &mut Held) {
        self.record.audit(held);
    }
}

impl GoneWatch {
    /// Waits until the transport no longer counts as an active connection.
    pub fn poll_gone(&self, cx: &mut Context<'_>) -> Poll<()> {
        let mut life = self.record.0.lock();
        if life.gone {
            return Poll::Ready(());
        }
        ConnectionRecord::wait(&mut life, cx.waker());
        Poll::Pending
    }
    /// Resets a live connection; a connection already gone is unchanged.
    pub fn reset(&self) {
        self.reset_when(None);
    }
    fn reset_when(&self, stream: Option<TunnelConn>) {
        let target = {
            let life = self.record.0.lock();
            if life.gone {
                return;
            }
            life.proc.map(|proc| (life.machine.clone(), proc))
        };
        self.record
            .changed(ConnectionChange::Failed(ConnError::Reset), None);
        if let Some((machine, proc)) = target {
            machine.reset_connection(proc, stream);
        }
    }
    /// Sets the interval between idle probes, or disables them with `None`.
    pub fn set_keep_alive(&self, interval: Option<Duration>) {
        let target = {
            let life = self.record.0.lock();
            if life.gone {
                return;
            }
            life.machine.upgrade().zip(life.proc)
        };
        if let Some((machine, proc)) = target {
            machine.submit(move |env, _, _, _, _| {
                env.state().network().keep_alive(proc, interval);
                env.ring(proc);
            });
        }
    }
    /// Keeps `item` until reset, timeout, closure, or entry into TIME-WAIT.
    pub fn hold_until_gone(&self, item: Box<dyn Any + Send>) {
        let mut life = self.record.0.lock();
        if !life.gone {
            life.held.push(item);
        }
    }
}

impl super::super::transport::Retirement for GoneWatch {
    fn poll_gone(&self, cx: &mut Context<'_>) -> Poll<()> {
        self.poll_gone(cx)
    }
    fn reset(&self) {
        self.reset();
    }
    fn set_keep_alive(&self, interval: Option<Duration>) {
        self.set_keep_alive(interval);
    }
    fn hold_until_gone(&self, item: Box<dyn Any + Send>) {
        self.hold_until_gone(item);
    }
}

impl<S: TaskWaker<P>, P> Connection<S, P> for TcpConnection {
    fn poll_read(
        &mut self,
        env: &mut Env<'_, S, P>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        if let Some(error) = self.record.0.lock().failure {
            return Poll::Ready(Err(error));
        }
        self.stream.poll_read(env, buf)
    }
    fn poll_read_owned(
        &mut self,
        env: &mut Env<'_, S, P>,
        buf: &mut [u8],
    ) -> Poll<Result<Read, ConnError>> {
        if let Some(error) = self.record.0.lock().failure {
            return Poll::Ready(Err(error));
        }
        self.stream.poll_read_owned(env, buf)
    }
    fn poll_write(
        &mut self,
        env: &mut Env<'_, S, P>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        if let Some(error) = self.record.0.lock().failure {
            return Poll::Ready(Err(error));
        }
        self.stream.poll_write(env, data)
    }
    fn poll_write_chunk(
        &mut self,
        env: &mut Env<'_, S, P>,
        data: &Chunk,
    ) -> Poll<Result<usize, ConnError>> {
        if let Some(error) = self.record.0.lock().failure {
            return Poll::Ready(Err(error));
        }
        self.stream.poll_write_chunk(env, data)
    }
    fn poll_flush(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        match self.stream.poll_flush(env) {
            Poll::Ready(Ok(())) => Poll::Ready(Ok(())),
            pending => match self.record.0.lock().failure {
                Some(error) => Poll::Ready(Err(error)),
                None => pending,
            },
        }
    }
    fn poll_shutdown(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        if let Some(error) = self.record.0.lock().failure {
            return Poll::Ready(Err(error));
        }
        self.stream.poll_shutdown(env)
    }
    fn poll_gone(&self, env: &mut Env<'_, S, P>) -> Poll<()> {
        self.gone_watch()
            .poll_gone(&mut Context::from_waker(&env.state().task_waker()))
    }
}
