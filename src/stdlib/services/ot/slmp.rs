//! A MELSEC MC protocol (SLMP 3E binary) server for a station the world
//! defines.
//!
//! [`stack`] puts a [`Server`] on [`Framed`]: each 3E request goes to the
//! [`Station`], and its answer, or the end code it gives, goes back in a
//! 3E response with the request's route. A failed command's response
//! carries where it failed, as the protocol says. A request whose command
//! or subcommand the station lacks gets [`EndCode::COMMAND`]. A response
//! sent to the server, or a frame it cannot read, ends the connection.
//!
//! Before each answer the [`Responder`] charges [`MOST_HELD`], which
//! covers the request's values, the station's scratch and the reply.

use fictionet::stdlib::codec::Frames;
use fictionet::stdlib::layer::{Chain, Framed};
use fictionet::stdlib::protocols::slmp::{
    self, Clear, Command, CpuModel, Device, EndCode, Frame, MAX_LENGTH, Request, Response, Unit,
    Values,
};

use super::{Answer, Outcome, Responder};
use fictionet_buf::Audit;

/// What a MELSEC station holds, as the server asks for it. Each method
/// gets a command the codec has checked: a device in the table, a number
/// of points within the protocol's limits, and bit access only to a bit
/// device. Whether the addresses exist, and whether the station's state
/// allows it, is the station's call, answered with the end code it gives.
pub trait Station: Send + 'static {
    /// Fills `out` with the words of `device` from `head`. For a bit
    /// device each word is sixteen bits, the lowest bit the first.
    fn read_words(&mut self, device: Device, head: u32, out: &mut [u16]) -> Result<(), EndCode>;

    /// Fills `out` with the bits of the bit device `device` from `head`.
    fn read_bits(&mut self, device: Device, head: u32, out: &mut [bool]) -> Result<(), EndCode>;

    /// Writes words to `device` from `head`, laid out as for reads, all
    /// or nothing.
    fn write_words(&mut self, device: Device, head: u32, values: &[u16]) -> Result<(), EndCode>;

    /// Writes bits to the bit device `device` from `head`, all or nothing.
    fn write_bits(&mut self, device: Device, head: u32, values: &[bool]) -> Result<(), EndCode>;

    /// The CPU's model name and code.
    fn cpu_model(&self) -> CpuModel;

    /// Starts the CPU (remote RUN), clearing per `clear`; `force` runs it
    /// even when another client has stopped it.
    fn run(&mut self, force: bool, clear: Clear) -> Result<(), EndCode>;

    /// Stops the CPU (remote STOP).
    fn stop(&mut self) -> Result<(), EndCode>;
}

/// The most one answer holds at once: a write's values or a read's
/// scratch (at most 7168 bits, a byte each), and the reply's data, which
/// a frame's length bounds.
pub const MOST_HELD: usize = slmp::MAX_BIT_POINTS as usize + MAX_LENGTH;

/// The connection's stack: 3E frames over the byte stream, and the server
/// on top.
pub type Stack<S> = Chain<Framed<Frames<Frame>, Frame>, Responder<Server<S>>>;

/// The stack for one connection to `station`.
pub fn stack<S: Station>(station: S) -> Stack<S> {
    Chain::new(
        Framed::new(Frames::new()),
        Responder::new(Server::new(station)),
    )
}

/// The MELSEC half of a [`Responder`].
#[derive(Audit)]
pub struct Server<S> {
    #[audit(skip)]
    station: S,
}

impl<S: Station> Server<S> {
    /// A server for `station`.
    pub fn new(station: S) -> Server<S> {
        Server { station }
    }

    /// The station.
    pub fn station(&self) -> &S {
        &self.station
    }

    /// The response to one request.
    pub fn respond(&mut self, request: &Request) -> Response {
        let answered = Command::parse(request).and_then(|command| self.execute(command));
        let (end, data) = match answered {
            Ok(data) => (EndCode::NORMAL, data),
            Err(end) => (end, slmp::error_data(request)),
        };
        Response {
            route: request.route,
            end,
            data,
        }
    }

    fn execute(&mut self, command: Command) -> Result<Vec<u8>, EndCode> {
        let s = &mut self.station;
        Ok(match command {
            Command::BatchRead {
                unit: Unit::Word,
                device,
                head,
                points,
            } => {
                let mut words = vec![0; usize::from(points)];
                s.read_words(device, head, &mut words)?;
                slmp::read_data(&Values::Words(words))
            }
            Command::BatchRead {
                unit: Unit::Bit,
                device,
                head,
                points,
            } => {
                let mut bits = vec![false; usize::from(points)];
                s.read_bits(device, head, &mut bits)?;
                slmp::read_data(&Values::Bits(bits))
            }
            Command::BatchWrite {
                device,
                head,
                values,
                ..
            } => {
                match &values {
                    Values::Words(words) => s.write_words(device, head, words)?,
                    Values::Bits(bits) => s.write_bits(device, head, bits)?,
                }
                Vec::new()
            }
            Command::ReadCpuModel => s.cpu_model().to_data(),
            Command::RemoteRun { force, clear } => {
                s.run(force, clear)?;
                Vec::new()
            }
            Command::RemoteStop => {
                s.stop()?;
                Vec::new()
            }
            Command::Other { .. } => return Err(EndCode::COMMAND),
        })
    }
}

impl<S: Station> Answer for Server<S> {
    type Decoder = Frames<Frame>;
    type Reply = Frame;

    fn most_held(&self) -> usize {
        MOST_HELD
    }

    fn held(reply: &Frame) -> usize {
        match reply {
            Frame::Response(r) => r.data.capacity(),
            Frame::Request(r) => r.data.capacity(),
        }
    }

    fn answer(&mut self, frame: Frame) -> Outcome<Frame> {
        match frame {
            Frame::Request(request) => Outcome::Reply(Frame::Response(self.respond(&request))),
            Frame::Response(_) => Outcome::End,
        }
    }
}


