//! What the runtime and its handles both reach: the clock, new tasks, and
//! each socket's bytes. Tasks change it while they run; the runtime carries
//! the changes to the engines between polls.

use fictionet_engines::tcp::Conn;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    future::Future,
    net::{IpAddr, SocketAddr},
    pin::Pin,
    sync::{Arc, Mutex, MutexGuard, PoisonError},
    task::Waker,
};

pub(crate) type Task = Pin<Box<dyn Future<Output = ()> + Send>>;

pub(crate) struct Shared {
    pub now: u64,
    pub address: IpAddr,
    /// Names for sleeps and streams, never used twice.
    pub names: u64,
    pub sleepers: BTreeMap<(u64, u64), Waker>,
    pub spawned: Vec<Task>,
    pub listeners: BTreeMap<u16, Listener>,
    pub streams: BTreeMap<u64, Stream>,
    /// Streams waiting for the runtime to open their connection, in order.
    pub connects: VecDeque<u64>,
    /// Streams a task changed since the runtime last looked.
    pub touched: BTreeSet<u64>,
    pub datagrams: BTreeMap<u16, Datagrams>,
    /// Whether a task has given the runtime work since its last round.
    pub stirred: bool,
    /// Whoever waits to step the host when it is stirred.
    pub driver: Option<Waker>,
}

#[derive(Default)]
pub(crate) struct Listener {
    pub ready: VecDeque<u64>,
    pub waker: Option<Waker>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Phase {
    Opening,
    Open,
    Over,
}

pub(crate) struct Stream {
    pub conn: Option<Conn>,
    pub inbound: bool,
    pub local: SocketAddr,
    pub remote: SocketAddr,
    pub phase: Phase,
    /// Received bytes no task has read. TCP's read credit bounds it.
    pub inbox: VecDeque<u8>,
    /// Bytes read by a task since the runtime last returned credit to TCP.
    pub taken: usize,
    pub ended: bool,
    pub reset: bool,
    /// Written bytes not yet given to TCP, never more than `credit`.
    pub outbox: Vec<u8>,
    pub credit: usize,
    pub shutdown: bool,
    pub close_sent: bool,
    pub dropped: bool,
    pub reader: Option<Waker>,
    pub writer: Option<Waker>,
}

impl Stream {
    pub fn new(inbound: bool, local: SocketAddr, remote: SocketAddr) -> Self {
        Self {
            conn: None,
            inbound,
            local,
            remote,
            phase: Phase::Opening,
            inbox: VecDeque::new(),
            taken: 0,
            ended: false,
            reset: false,
            outbox: Vec::new(),
            credit: 0,
            shutdown: false,
            close_sent: false,
            dropped: false,
            reader: None,
            writer: None,
        }
    }

    pub fn wake(&mut self) {
        if let Some(waker) = self.reader.take() {
            waker.wake();
        }
        if let Some(waker) = self.writer.take() {
            waker.wake();
        }
    }
}

/// One bound UDP port. Like the engine below it, it holds one datagram each
/// way; one that arrives while the place is full is dropped.
#[derive(Default)]
pub(crate) struct Datagrams {
    pub inbox: Option<(SocketAddr, Vec<u8>)>,
    pub outbox: Option<(SocketAddr, Vec<u8>)>,
    pub receiver: Option<Waker>,
    pub sender: Option<Waker>,
}

impl Shared {
    pub fn name(&mut self) -> u64 {
        let name = self.names;
        self.names = self.names.saturating_add(1);
        name
    }

    /// Notes that a task left work for the runtime.
    pub fn stir(&mut self) {
        self.stirred = true;
        if let Some(waker) = self.driver.take() {
            waker.wake();
        }
    }

    /// Notes that a task changed a stream.
    pub fn touch(&mut self, name: u64) {
        self.touched.insert(name);
        self.stir();
    }
}

pub(crate) fn lock(shared: &Arc<Mutex<Shared>>) -> MutexGuard<'_, Shared> {
    shared.lock().unwrap_or_else(PoisonError::into_inner)
}
