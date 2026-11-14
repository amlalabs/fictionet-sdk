//! An HMI: a client that polls devices through their Modbus/TCP views and
//! writes an operator's setpoints.
//!
//! The HMI's configuration is a list of [`Tag`]s, each bound to one point
//! of one device: a coil, a discrete input, or a register value in its
//! [`Encoding`]. [`Hmi::tag`] returns a [`TagId`] for each. Run the HMI as a
//! program on a host ([`Host::program`](crate::stdlib::world::net::Host::program)
//! with [`program`]): every poll period it keeps one Modbus/TCP session
//! per device, sends the operator's queued writes, then reads every tag.
//! A device that does not answer within the response timeout loses its
//! session, which the next poll opens again; its tags keep their last
//! value, marked stale.
//!
//! The operator, or the world playing one, reads [`Hmi::reading`] and
//! queues writes with [`Hmi::write`]. Each write's outcome comes back
//! from [`Hmi::take_results`].
//!
//! The HMI talks only through the network, so what it shows is what the
//! devices' views answer, and what it writes reaches a device the way any
//! client's write does.

use std::collections::{BTreeMap, VecDeque};
use std::future::Future;
use std::net::SocketAddr;
use std::pin::Pin;
use std::task::Poll;
use std::time::Duration;

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::network::tcp::TcpConnection;
use fictionet::stdlib::network::{ConnError, Connection};
use fictionet::stdlib::protocols::modbus::{Exception, Frame, Request, Response};
use fictionet::stdlib::world::net::{Endpoints, Program};
use fictionet::time::Instant;
use fictionet::world::{Env, Step};
use fictionet::{Cx, Spawn, Spawned};

use super::modbus::{Client, ClientError, Encoding};
use super::process::Shared;

/// The point a tag reads.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Point {
    /// A coil, read and written as on or off.
    Coil(u16),
    /// A discrete input, read as on or off.
    DiscreteInput(u16),
    /// An input register value, read as a number.
    InputRegister {
        /// The first register.
        address: u16,
        /// How the value is held.
        encoding: Encoding,
    },
    /// A holding register value, read and written as a number.
    HoldingRegister {
        /// The first register.
        address: u16,
        /// How the value is held.
        encoding: Encoding,
    },
}

/// One tag: a point of a device, with the name the operator sees.
#[derive(Clone, Debug, PartialEq)]
pub struct Tag {
    /// The name on the operator's screen.
    pub label: String,
    /// The device's Modbus/TCP address.
    pub device: SocketAddr,
    /// The unit identifier, for a device behind a gateway.
    pub unit: u8,
    /// The point.
    pub point: Point,
}

/// A tag's handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TagId(usize);

/// A tag's value.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value {
    /// A coil or discrete input.
    Bool(bool),
    /// A register value.
    Number(f64),
}

/// What the HMI last read of a tag.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Reading {
    /// The value.
    pub value: Value,
    /// When it was read.
    pub at: Instant,
    /// Whether the last poll failed to read it, so the value is older.
    pub stale: bool,
}

/// Why an exchange with a device failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The connection failed, or the device did not answer in time.
    Connection(ConnError),
    /// The device answered with an exception.
    Exception(Exception),
    /// The reply did not answer the request.
    Reply(ClientError),
}

/// Why the HMI refused to queue a write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// No such tag.
    NoTag,
    /// The tag's point cannot be written: an input.
    ReadOnly,
    /// The value is the wrong kind for the point.
    WrongKind,
}

/// An HMI's tags, readings and queued writes, shared between its program
/// and the operator.
pub struct Hmi {
    poll: Duration,
    timeout: Duration,
    tags: Vec<Tag>,
    readings: Vec<Option<Reading>>,
    writes: VecDeque<(TagId, Request)>,
    results: Vec<(TagId, Result<(), Failure>)>,
}

impl Hmi {
    /// An HMI with no tags that polls every `poll` and waits `timeout` for
    /// each reply.
    pub fn new(poll: Duration, timeout: Duration) -> Hmi {
        Hmi {
            poll,
            timeout,
            tags: Vec::new(),
            readings: Vec::new(),
            writes: VecDeque::new(),
            results: Vec::new(),
        }
    }

    /// Binds a tag and returns its handle.
    pub fn tag(&mut self, tag: Tag) -> TagId {
        self.tags.push(tag);
        self.readings.push(None);
        TagId(self.tags.len() - 1)
    }

    /// The tag `id`.
    pub fn get(&self, id: TagId) -> Option<&Tag> {
        self.tags.get(id.0)
    }

    /// What the HMI last read of tag `id`, if it has read it.
    pub fn reading(&self, id: TagId) -> Option<Reading> {
        self.readings.get(id.0).copied().flatten()
    }

    /// Queues a write of `value` to tag `id`, sent at the next poll.
    pub fn write(&mut self, id: TagId, value: Value) -> Result<(), Refused> {
        let tag = self.tags.get(id.0).ok_or(Refused::NoTag)?;
        let request = match (tag.point, value) {
            (Point::Coil(address), Value::Bool(value)) => {
                Request::WriteSingleCoil { address, value }
            }
            (Point::HoldingRegister { address, encoding }, Value::Number(n)) => {
                let values = encoding.encode(n);
                match values[..] {
                    [value] => Request::WriteSingleRegister { address, value },
                    _ => Request::WriteMultipleRegisters { address, values },
                }
            }
            (Point::DiscreteInput(_) | Point::InputRegister { .. }, _) => {
                return Err(Refused::ReadOnly);
            }
            _ => return Err(Refused::WrongKind),
        };
        self.writes.push_back((id, request));
        Ok(())
    }

    /// Takes the outcomes of the writes sent since the last call.
    pub fn take_results(&mut self) -> Vec<(TagId, Result<(), Failure>)> {
        std::mem::take(&mut self.results)
    }

    /// The read request for `tag`.
    fn read_request(tag: &Tag) -> Request {
        match tag.point {
            Point::Coil(address) => Request::ReadCoils {
                address,
                quantity: 1,
            },
            Point::DiscreteInput(address) => Request::ReadDiscreteInputs {
                address,
                quantity: 1,
            },
            Point::InputRegister { address, encoding } => Request::ReadInputRegisters {
                address,
                quantity: encoding.registers() as u16,
            },
            Point::HoldingRegister { address, encoding } => Request::ReadHoldingRegisters {
                address,
                quantity: encoding.registers() as u16,
            },
        }
    }

    /// The value `response` carries for `tag`.
    fn value(tag: &Tag, response: Response) -> Result<Value, Failure> {
        let encoding = match tag.point {
            Point::InputRegister { encoding, .. } | Point::HoldingRegister { encoding, .. } => {
                Some(encoding)
            }
            Point::Coil(_) | Point::DiscreteInput(_) => None,
        };
        match (response, encoding) {
            (Response::Exception(e), _) => Err(Failure::Exception(e)),
            (Response::Bits(bits), None) if !bits.is_empty() => Ok(Value::Bool(bits[0])),
            (Response::Registers(registers), Some(encoding)) => encoding
                .decode(&registers)
                .map(Value::Number)
                .ok_or(Failure::Reply(ClientError::Mismatch)),
            _ => Err(Failure::Reply(ClientError::Mismatch)),
        }
    }

    fn record(&mut self, id: TagId, result: Result<Value, Failure>, at: Instant) {
        let slot = &mut self.readings[id.0];
        match result {
            Ok(value) => {
                *slot = Some(Reading {
                    value,
                    at,
                    stale: false,
                })
            }
            Err(_) => {
                if let Some(reading) = slot {
                    reading.stale = true;
                }
            }
        }
    }
}

/// One Modbus/TCP session to one device.
struct Session {
    conn: TcpConnection,
    clients: BTreeMap<u8, Client>,
    received: Vec<u8>,
}

/// The HMI's program, for [`Host::program`](crate::stdlib::world::net::Host::program).
pub fn program(hmi: Shared<Hmi>) -> impl Program {
    HmiProgram { hmi }
}

struct HmiProgram {
    hmi: Shared<Hmi>,
}

impl Program for HmiProgram {
    fn run(
        &self,
        fcx: Cx,
        machine: Endpoints,
    ) -> Pin<Box<dyn Future<Output = fictionet::Result> + Send>> {
        let poller = Poller::new(self.hmi.clone(), machine);
        Box::pin(async move {
            // The poller never finishes, and a cancel does not end a step
            // run in a task, so the task races it with the cancel of its
            // region.
            let _ = fcx.race(None, fcx.run(poller)).await;
            Ok(())
        })
    }
}

/// What one poll does at one device: the writes to send, then the tags to
/// read.
#[derive(Default)]
struct Due {
    writes: Vec<(TagId, Request)>,
    reads: Vec<TagId>,
}

/// One thing a poll does at a device.
enum Item {
    /// Sends an operator's write to the tag.
    Write(TagId, Request),
    /// Reads the tag.
    Read(TagId),
}

/// The HMI's program as a step: one poll after another, each a pass over
/// the devices in address order, then a wait of the poll period. It keeps
/// one session per device. It never finishes, and runs until it is
/// cancelled.
///
/// Opening a session is still async code, run as a job the step holds:
/// it waits on the old TCP engine's connect, and becomes the connect step
/// once the world's hosts are on EndHost (M5.N).
struct Poller {
    hmi: Shared<Hmi>,
    machine: Endpoints,
    sessions: BTreeMap<SocketAddr, Session>,
    /// The poll under way, or `None` between polls.
    round: Option<Round>,
    /// When the next poll starts, once one has run.
    next: Option<Instant>,
}

/// One poll: the tags and timers as it started, the devices still to
/// visit, and the device it is at.
struct Round {
    tags: Vec<Tag>,
    poll: Duration,
    timeout: Duration,
    devices: VecDeque<(SocketAddr, Due)>,
    at: Option<AtDevice>,
}

/// What a poll does at one device: what is left to send and read, whether
/// its session still works, and what it does now.
struct AtDevice {
    device: SocketAddr,
    items: VecDeque<Item>,
    usable: bool,
    doing: Doing,
}

/// What a poll does now at a device.
enum Doing {
    /// Opens the device's session, until `until`.
    Opening {
        job: Spawned<Result<TcpConnection, ConnError>>,
        until: Instant,
    },
    /// Moves on to its next item.
    Next,
    /// Sends `item`'s request, framed in `bytes`, of which `written` are
    /// taken, and waits for its reply, until `until`.
    Calling {
        item: Item,
        unit: u8,
        bytes: Vec<u8>,
        written: usize,
        until: Instant,
    },
}

impl Poller {
    fn new(hmi: Shared<Hmi>, machine: Endpoints) -> Poller {
        Poller {
            hmi,
            machine,
            sessions: BTreeMap::new(),
            round: None,
            next: None,
        }
    }

    /// A new poll: the operator's queued writes and every tag's read,
    /// grouped by device.
    fn round(&self) -> Round {
        let mut hmi = self.hmi.lock();
        let writes: Vec<_> = hmi.writes.drain(..).collect();
        let tags = hmi.tags.clone();
        let mut devices: BTreeMap<SocketAddr, Due> = BTreeMap::new();
        for (id, request) in writes {
            let due = devices.entry(tags[id.0].device).or_default();
            due.writes.push((id, request));
        }
        for (i, tag) in tags.iter().enumerate() {
            devices.entry(tag.device).or_default().reads.push(TagId(i));
        }
        Round {
            tags,
            poll: hmi.poll,
            timeout: hmi.timeout,
            devices: devices.into_iter().collect(),
            at: None,
        }
    }
}

/// Records in `hmi` the outcome of `item`: a write's result, or a read's
/// value at `at`.
fn record(
    hmi: &Shared<Hmi>,
    tags: &[Tag],
    item: Item,
    result: Result<Response, Failure>,
    at: Instant,
) {
    let mut hmi = hmi.lock();
    match item {
        Item::Write(id, _) => {
            let outcome = match result {
                Ok(Response::Exception(e)) => Err(Failure::Exception(e)),
                Ok(_) => Ok(()),
                Err(failure) => Err(failure),
            };
            hmi.results.push((id, outcome));
        }
        Item::Read(id) => {
            let value = result.and_then(|response| Hmi::value(&tags[id.0], response));
            hmi.record(id, value, at);
        }
    }
}

/// Whether `result` ends the session it came over: a connection failure
/// or an unreadable reply does, and the items after it are not sent.
fn breaks(result: &Result<Response, Failure>) -> bool {
    matches!(result, Err(Failure::Connection(_) | Failure::Reply(_)))
}

/// A connect to `device` from `machine`, as a job.
fn opening(machine: &Endpoints, device: SocketAddr) -> Spawned<Result<TcpConnection, ConnError>> {
    let machine = machine.clone();
    Spawned::new(move |fcx| async move { machine.tcp.connect(&fcx, device).await })
}

impl<S, P> Step<S, P> for Poller
where
    S: Spawn,
    TcpConnection: Connection<S, P>,
{
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        loop {
            let now = env.now();
            let Some(round) = &mut self.round else {
                if let Some(next) = self.next
                    && now < next
                {
                    env.wake_at(next).expect("the next poll is later than now");
                    return Poll::Pending;
                }
                self.round = Some(self.round());
                continue;
            };
            let Some(at) = &mut round.at else {
                let Some((device, due)) = round.devices.pop_front() else {
                    self.next = Some(now + round.poll);
                    self.round = None;
                    continue;
                };
                let items = due
                    .writes
                    .into_iter()
                    .map(|(id, request)| Item::Write(id, request))
                    .chain(due.reads.into_iter().map(Item::Read))
                    .collect();
                let doing = if self.sessions.contains_key(&device) {
                    Doing::Next
                } else {
                    Doing::Opening {
                        job: opening(&self.machine, device),
                        until: now + round.timeout,
                    }
                };
                round.at = Some(AtDevice {
                    device,
                    items,
                    usable: true,
                    doing,
                });
                continue;
            };
            match &mut at.doing {
                Doing::Opening { job, until } => {
                    let opened = match job.step(env) {
                        Poll::Ready(Ok(opened)) => opened,
                        Poll::Ready(Err(_)) => Err(ConnError::Cancelled),
                        Poll::Pending if now < *until => {
                            env.wake_at(*until)
                                .expect("the connect's deadline is later than now");
                            return Poll::Pending;
                        }
                        Poll::Pending => {
                            let Doing::Opening { job, .. } =
                                std::mem::replace(&mut at.doing, Doing::Next)
                            else {
                                unreachable!("the poll is opening a session");
                            };
                            job.cancel(env);
                            Err(ConnError::TimedOut)
                        }
                    };
                    match opened {
                        Ok(conn) => {
                            self.sessions.insert(
                                at.device,
                                Session {
                                    conn,
                                    clients: BTreeMap::new(),
                                    received: Vec::new(),
                                },
                            );
                            at.doing = Doing::Next;
                        }
                        Err(error) => {
                            // The device's items all fail as the session
                            // did, and the poll moves on.
                            let failure = Failure::Connection(error);
                            let at = round.at.take().expect("the poll is at a device");
                            for item in at.items {
                                record(&self.hmi, &round.tags, item, Err(failure), now);
                            }
                        }
                    }
                }
                Doing::Next => {
                    let Some(item) = at.items.pop_front() else {
                        let at = round.at.take().expect("the poll is at a device");
                        if !at.usable {
                            self.sessions.remove(&at.device);
                        }
                        continue;
                    };
                    if !at.usable {
                        let broken = Err(Failure::Connection(ConnError::Broken));
                        record(&self.hmi, &round.tags, item, broken, now);
                        continue;
                    }
                    let read;
                    let (unit, request) = match &item {
                        Item::Write(id, request) => (round.tags[id.0].unit, request),
                        Item::Read(id) => {
                            let tag = &round.tags[id.0];
                            read = Hmi::read_request(tag);
                            (tag.unit, &read)
                        }
                    };
                    let session = self
                        .sessions
                        .get_mut(&at.device)
                        .expect("a device's session is open while the poll is at it");
                    let client = session
                        .clients
                        .entry(unit)
                        .or_insert_with(|| Client::new(unit));
                    let framed = client
                        .send(request)
                        .map_err(Failure::Reply)
                        .and_then(|frame| {
                            frame
                                .to_bytes()
                                .map_err(|e| Failure::Reply(ClientError::Request(e)))
                        });
                    match framed {
                        Ok(bytes) => {
                            at.doing = Doing::Calling {
                                item,
                                unit,
                                bytes,
                                written: 0,
                                until: now + round.timeout,
                            };
                        }
                        Err(failure) => {
                            at.usable = false;
                            record(&self.hmi, &round.tags, item, Err(failure), now);
                        }
                    }
                }
                Doing::Calling {
                    unit,
                    bytes,
                    written,
                    until,
                    ..
                } => {
                    let session = self
                        .sessions
                        .get_mut(&at.device)
                        .expect("a device's session is open while the poll is at it");
                    let result = match call(env, session, *unit, bytes, written) {
                        Poll::Ready(result) => result,
                        Poll::Pending if now < *until => {
                            env.wake_at(*until)
                                .expect("the call's deadline is later than now");
                            return Poll::Pending;
                        }
                        Poll::Pending => Err(Failure::Connection(ConnError::TimedOut)),
                    };
                    let Doing::Calling { item, .. } = std::mem::replace(&mut at.doing, Doing::Next)
                    else {
                        unreachable!("the poll is calling a device");
                    };
                    at.usable &= !breaks(&result);
                    record(&self.hmi, &round.tags, item, result, now);
                }
            }
        }
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some(Round {
            at:
                Some(AtDevice {
                    doing: Doing::Opening { job, .. },
                    ..
                }),
            ..
        }) = self.round
        {
            job.cancel(env);
        }
    }
}

/// Sends the rest of `bytes` over `session`, then reads until a whole
/// frame has come, and gives the reply it carries for `unit`.
fn call<S, P>(
    env: &mut Env<'_, S, P>,
    session: &mut Session,
    unit: u8,
    bytes: &[u8],
    written: &mut usize,
) -> Poll<Result<Response, Failure>>
where
    TcpConnection: Connection<S, P>,
{
    while *written < bytes.len() {
        match session.conn.poll_write(env, &bytes[*written..]) {
            Poll::Ready(Ok(n)) => *written += n,
            Poll::Ready(Err(e)) => return Poll::Ready(Err(Failure::Connection(e))),
            Poll::Pending => return Poll::Pending,
        }
    }
    match session.conn.poll_flush(env) {
        Poll::Ready(Ok(())) => {}
        Poll::Ready(Err(e)) => return Poll::Ready(Err(Failure::Connection(e))),
        Poll::Pending => return Poll::Pending,
    }
    loop {
        match Frame::parse_prefix(&session.received) {
            Ok(Some((frame, used))) => {
                session.received.drain(..used);
                let client = session
                    .clients
                    .get_mut(&unit)
                    .expect("a unit has its client once a request was sent to it");
                return Poll::Ready(client.receive(&frame).map_err(Failure::Reply));
            }
            Ok(None) => {}
            Err(e) => return Poll::Ready(Err(Failure::Reply(ClientError::Reply(e)))),
        }
        let mut buf = [0u8; 512];
        match session.conn.poll_read(env, &mut buf) {
            Poll::Ready(Ok(0)) => return Poll::Ready(Err(Failure::Connection(ConnError::Broken))),
            Poll::Ready(Ok(n)) => session.received.extend_from_slice(&buf[..n]),
            Poll::Ready(Err(e)) => return Poll::Ready(Err(Failure::Connection(e))),
            Poll::Pending => return Poll::Pending,
        }
    }
}
