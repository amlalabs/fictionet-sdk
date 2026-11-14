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

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, VecDeque};
use std::future::Future;
use std::net::SocketAddr;
use std::pin::Pin;
use std::time::Duration;

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::network::tcp::TcpConnection;
use fictionet::stdlib::network::{ConnError, ConnectionExt};
use fictionet::stdlib::protocols::modbus::{Exception, Frame, Request, Response};
use fictionet::stdlib::world::net::{Endpoints, Program};
use fictionet::time::Instant;
use fictionet::{Cx, RaceError};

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

impl Session {
    async fn open(
        fcx: &Cx,
        machine: &Endpoints,
        to: SocketAddr,
        timeout: Duration,
    ) -> Result<Session, Failure> {
        let conn = fcx
            .race(Some(fcx.now() + timeout), machine.tcp.connect(fcx, to))
            .await
            .map_err(deadline)?
            .map_err(Failure::Connection)?;
        Ok(Session {
            conn,
            clients: BTreeMap::new(),
            received: Vec::new(),
        })
    }

    /// Sends `request` to `unit` and waits up to `timeout` for its reply.
    async fn call(
        &mut self,
        fcx: &Cx,
        unit: u8,
        request: &Request,
        timeout: Duration,
    ) -> Result<Response, Failure> {
        fcx.race(Some(fcx.now() + timeout), self.exchange(fcx, unit, request))
            .await
            .map_err(deadline)?
    }

    async fn exchange(
        &mut self,
        fcx: &Cx,
        unit: u8,
        request: &Request,
    ) -> Result<Response, Failure> {
        let client = self
            .clients
            .entry(unit)
            .or_insert_with(|| Client::new(unit));
        let frame = client.send(request).map_err(Failure::Reply)?;
        let bytes = frame
            .to_bytes()
            .map_err(|e| Failure::Reply(ClientError::Request(e)))?;
        fcx.until_cancelled(self.conn.write_all(&bytes))
            .await
            .map_err(Failure::Connection)?;
        loop {
            match Frame::parse_prefix(&self.received) {
                Ok(Some((frame, used))) => {
                    self.received.drain(..used);
                    return client.receive(&frame).map_err(Failure::Reply);
                }
                Ok(None) => {}
                Err(e) => return Err(Failure::Reply(ClientError::Reply(e))),
            }
            let mut buf = [0u8; 512];
            let n = fcx
                .until_cancelled(self.conn.read(&mut buf))
                .await
                .map_err(Failure::Connection)?;
            if n == 0 {
                return Err(Failure::Connection(ConnError::Broken));
            }
            self.received.extend_from_slice(&buf[..n]);
        }
    }
}

fn deadline(error: RaceError) -> Failure {
    Failure::Connection(match error {
        RaceError::Deadline => ConnError::TimedOut,
        RaceError::Cancelled => ConnError::Cancelled,
    })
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
        Box::pin(poll(fcx, machine, self.hmi.clone()))
    }
}

/// What one poll does at one device: the writes to send, then the tags to
/// read.
#[derive(Default)]
struct Due {
    writes: Vec<(TagId, Request)>,
    reads: Vec<TagId>,
}

/// One poll after another until the region is cancelled.
async fn poll(fcx: Cx, machine: Endpoints, hmi: Shared<Hmi>) -> fictionet::Result {
    let mut sessions: BTreeMap<SocketAddr, Session> = BTreeMap::new();
    while !fcx.is_cancelled() {
        let (poll, timeout, tags, writes) = {
            let mut hmi = hmi.lock();
            let writes: Vec<_> = hmi.writes.drain(..).collect();
            (hmi.poll, hmi.timeout, hmi.tags.clone(), writes)
        };
        let mut devices: BTreeMap<SocketAddr, Due> = BTreeMap::new();
        for (id, request) in writes {
            let due = devices.entry(tags[id.0].device).or_default();
            due.writes.push((id, request));
        }
        for (i, tag) in tags.iter().enumerate() {
            devices.entry(tag.device).or_default().reads.push(TagId(i));
        }
        for (device, due) in devices {
            let session = match sessions.entry(device) {
                Entry::Occupied(session) => session.into_mut(),
                Entry::Vacant(slot) => match Session::open(&fcx, &machine, device, timeout).await {
                    Ok(session) => slot.insert(session),
                    Err(failure) => {
                        let mut hmi = hmi.lock();
                        for (id, _) in due.writes {
                            hmi.results.push((id, Err(failure)));
                        }
                        for id in due.reads {
                            hmi.record(id, Err(failure), fcx.now());
                        }
                        continue;
                    }
                },
            };
            if !exchange(&fcx, session, &tags, due, timeout, &hmi).await {
                sessions.remove(&device);
            }
        }
        if fcx.sleep(poll).await.is_err() {
            break;
        }
    }
    Ok(())
}

/// Sends `due`'s writes and reads its tags over `session`, recording each
/// outcome in `hmi`. Returns whether the session is still usable: a
/// connection failure or an unreadable reply ends it, and the tags not yet
/// read are marked stale.
async fn exchange(
    fcx: &Cx,
    session: &mut Session,
    tags: &[Tag],
    due: Due,
    timeout: Duration,
    hmi: &Shared<Hmi>,
) -> bool {
    let broken = |result: &Result<Response, Failure>| {
        matches!(result, Err(Failure::Connection(_) | Failure::Reply(_)))
    };
    let mut usable = true;
    for (id, request) in due.writes {
        let result = if usable {
            session.call(fcx, tags[id.0].unit, &request, timeout).await
        } else {
            Err(Failure::Connection(ConnError::Broken))
        };
        usable &= !broken(&result);
        let outcome = match result {
            Ok(Response::Exception(e)) => Err(Failure::Exception(e)),
            Ok(_) => Ok(()),
            Err(failure) => Err(failure),
        };
        hmi.lock().results.push((id, outcome));
    }
    for id in due.reads {
        let tag = &tags[id.0];
        let result = if usable {
            session
                .call(fcx, tag.unit, &Hmi::read_request(tag), timeout)
                .await
        } else {
            Err(Failure::Connection(ConnError::Broken))
        };
        usable &= !broken(&result);
        let value = result.and_then(|response| Hmi::value(tag, response));
        hmi.lock().record(id, value, fcx.now());
    }
    usable
}
