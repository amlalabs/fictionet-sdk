//! An Omron FINS server, over UDP and TCP, for a controller the world
//! defines.
//!
//! [`Server`] answers one FINS frame from a [`Controller`]: memory reads
//! and writes, RUN and STOP, the controller's data and status, and its
//! clock. A command the codec refuses gets the end code
//! [`Command::parse`] names; a command the controller does not implement
//! gets [`EndCode::UNDEFINED_COMMAND`]. A frame that is not a command, or
//! asks for no response, gets none.
//!
//! [`udp`] serves FINS/UDP: each datagram is one frame, answered to its
//! sender. [`tcp_stack`] serves FINS/TCP: a connection opens with the
//! node address exchange, after which each message carries one frame. A
//! client that sends a frame before the exchange, or a command the server
//! does not take, gets an error notification and the connection closes.
//!
//! Before each answer the [`Responder`] charges [`MOST_HELD`], which
//! covers the command's data, the controller's scratch and the reply.

use core::convert::Infallible;
use std::net::SocketAddr;

use fictionet::stdlib::codec::{Fail, Frames, Wire};
use fictionet::stdlib::layer::{
    Admit, Chain, ChargedBytes, Datagram, DatagramCommand, DatagramEvent, Datagrams, Env, Framed,
    Layer, Top,
};
use fictionet::stdlib::protocols::fins::tcp::{Body, ErrorCode, MAX_MESSAGE, Message};
use fictionet::stdlib::protocols::fins::{
    Area, Clock, Command, ControllerConfiguration, ControllerData, ControllerIdentity,
    ControllerStatus, DataPart, EndCode, Frame, MAX_FRAME, MAX_RESPONSE_TEXT, MemoryAddress,
    Response, RunMode,
};

use super::{Answer, Outcome, Responder};
use fictionet_buf::Audit;

/// What an Omron controller holds, as the FINS server asks for it. Each
/// method gets a command the codec has checked; whether the addresses
/// exist, and whether the controller's mode allows it, is the
/// controller's call, answered with the end code a CS/CJ unit gives.
pub trait Controller: Send + 'static {
    /// Fills `out`, `out.len() / area.element_size()` elements of `area`
    /// from `address`, laid out as the manual's element data (MEMORY AREA
    /// READ).
    fn read(&mut self, area: Area, address: MemoryAddress, out: &mut [u8]) -> Result<(), EndCode>;

    /// Writes `data`, laid out the same way (MEMORY AREA WRITE), all or
    /// nothing.
    fn write(&mut self, area: Area, address: MemoryAddress, data: &[u8]) -> Result<(), EndCode>;

    /// Starts the program in `mode` (RUN).
    fn run(&mut self, mode: RunMode) -> Result<(), EndCode>;

    /// Stops it, into PROGRAM mode (STOP).
    fn stop(&mut self) -> Result<(), EndCode>;

    /// The model, version and area data (CPU UNIT DATA READ, data 00).
    fn identity(&self) -> &ControllerIdentity;

    /// The units and racks (CPU UNIT DATA READ, data 01).
    fn configuration(&self) -> &ControllerConfiguration;

    /// The operating status (CPU UNIT STATUS READ).
    fn status(&self) -> ControllerStatus;

    /// The clock (CLOCK READ); by default there is none.
    fn clock(&self) -> Result<Clock, EndCode> {
        Err(EndCode::CLOCK_MISSING)
    }

    /// The controller's own FINS node address, given to FINS/TCP clients.
    fn node(&self) -> u8;

    /// The node address a FINS/TCP client gets when it asks for
    /// `requested` (0 to let the server pick), or why it gets none. By
    /// default a client may have any node from 1 to 254 but the server's,
    /// and one that asks for 0 gets 239 past the server's, the way Omron
    /// units hand out automatic addresses.
    fn client_node(&mut self, requested: u32) -> Result<u32, ErrorCode> {
        let server = u32::from(self.node());
        match requested {
            0 => Ok(if server == 239 { 240 } else { 239 }),
            n if n == server => Err(ErrorCode::SAME_NODE),
            1..=254 => Ok(requested),
            _ => Err(ErrorCode::CLIENT_NODE_RANGE),
        }
    }
}

/// The most one answer holds at once: a write's data or a read's scratch,
/// the reply's text, and the reply's frame and message.
pub const MOST_HELD: usize = MAX_FRAME + MAX_RESPONSE_TEXT + 2 + MAX_MESSAGE;

/// The FINS half of a server: answers frames from a [`Controller`].
#[derive(Audit)]
pub struct Server<C> {
    #[audit(skip)]
    controller: C,
}

impl<C: Controller> Server<C> {
    /// A server for `controller`.
    pub fn new(controller: C) -> Server<C> {
        Server { controller }
    }

    /// The controller.
    pub fn controller(&self) -> &C {
        &self.controller
    }

    /// The controller, to change.
    pub fn controller_mut(&mut self) -> &mut C {
        &mut self.controller
    }

    /// The reply to one frame's bytes, or `None` for bytes that are not a
    /// command wanting one.
    pub fn respond(&mut self, bytes: &[u8]) -> Option<Frame> {
        let frame = Frame::parse(bytes).ok()?;
        if frame.header.response || frame.header.no_reply {
            return None;
        }
        // The response with no text past its end code, as a failed command
        // answers.
        let bare = if frame.code.is_typed() {
            Response::Done
        } else {
            Response::Other(Vec::new())
        };
        let (end, response) = match Command::parse(frame.code, &frame.text) {
            Ok(command) => self.execute(command),
            Err(end) => (end, bare.clone()),
        };
        let text = response
            .to_text(frame.code, end)
            .or_else(|_| bare.to_text(frame.code, end))
            .ok()?;
        Some(frame.reply(text))
    }

    fn execute(&mut self, command: Command) -> (EndCode, Response) {
        let c = &mut self.controller;
        let done = |r: Result<(), EndCode>| (r.err().unwrap_or(EndCode::NORMAL), Response::Done);
        match command {
            Command::MemoryAreaRead {
                area,
                address,
                count,
            } => {
                if count == 0 {
                    return (EndCode::NORMAL, Response::Done);
                }
                // The codec kept the reply within a response.
                let mut data = vec![0; usize::from(count) * area.element_size()];
                match c.read(area, address, &mut data) {
                    Ok(()) => (EndCode::NORMAL, Response::Memory(data)),
                    Err(end) => (end, Response::Done),
                }
            }
            Command::MemoryAreaWrite {
                area,
                address,
                count,
                data,
            } => {
                if count == 0 {
                    return (EndCode::NORMAL, Response::Done);
                }
                done(c.write(area, address, &data))
            }
            Command::Run { mode } => done(c.run(mode.unwrap_or(RunMode::Monitor))),
            Command::Stop => done(c.stop()),
            Command::ControllerDataRead { part } => {
                let data = match part {
                    Some(DataPart::Identity) => ControllerData::Identity(*c.identity()),
                    Some(DataPart::Configuration) => {
                        ControllerData::Configuration(*c.configuration())
                    }
                    None => ControllerData::Both(*c.identity(), *c.configuration()),
                };
                (EndCode::NORMAL, Response::ControllerData(data))
            }
            Command::ControllerStatusRead => {
                (EndCode::NORMAL, Response::ControllerStatus(c.status()))
            }
            Command::ClockRead => match c.clock() {
                Ok(clock) => (EndCode::NORMAL, Response::Clock(clock)),
                Err(end) => (end, Response::Done),
            },
            Command::Other { .. } => (EndCode::UNDEFINED_COMMAND, Response::Done),
        }
    }
}

// ---------------------------------------------------------------------
// TCP

/// Where a FINS/TCP connection stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opening {
    /// Waiting for the client's node address request.
    Waiting,
    /// The client has its node address; frames flow.
    Open {
        /// The client's node address.
        client: u32,
    },
}

/// A FINS/TCP connection's server: the node address exchange, then
/// frames.
#[derive(Audit)]
pub struct TcpServer<C> {
    server: Server<C>,
    #[audit(skip)]
    opening: Opening,
}

impl<C: Controller> TcpServer<C> {
    /// A connection's server for `controller`.
    pub fn new(controller: C) -> TcpServer<C> {
        TcpServer {
            server: Server::new(controller),
            opening: Opening::Waiting,
        }
    }

    /// Where the connection stands.
    pub fn opening(&self) -> Opening {
        self.opening
    }

    /// The FINS half.
    pub fn server(&self) -> &Server<C> {
        &self.server
    }

    fn refuse(error: ErrorCode) -> Outcome<Message> {
        Outcome::Last(Message {
            error,
            body: Body::ErrorNotification,
        })
    }
}

/// The connection's stack: FINS/TCP messages over the byte stream, and
/// the server on top.
pub type TcpStack<C> = Chain<Framed<Frames<Message>, Message>, Responder<TcpServer<C>>>;

/// The stack for one FINS/TCP connection to `controller`.
pub fn tcp_stack<C: Controller>(controller: C) -> TcpStack<C> {
    Chain::new(
        Framed::new(Frames::new()),
        Responder::new(TcpServer::new(controller)),
    )
}

impl<C: Controller> Answer for TcpServer<C> {
    type Decoder = Frames<Message>;
    type Reply = Message;

    fn most_held(&self) -> usize {
        MOST_HELD
    }

    fn held(reply: &Message) -> usize {
        match &reply.body {
            Body::Frame(bytes) => bytes.capacity(),
            _ => 0,
        }
    }

    fn answer(&mut self, message: Message) -> Outcome<Message> {
        match (self.opening, message.body) {
            (Opening::Waiting, Body::NodeRequest { client }) => {
                let controller = self.server.controller_mut();
                match controller.client_node(client) {
                    Ok(client) => {
                        self.opening = Opening::Open { client };
                        Outcome::Reply(Message {
                            error: ErrorCode::NORMAL,
                            body: Body::NodeResponse {
                                client,
                                server: u32::from(controller.node()),
                            },
                        })
                    }
                    Err(error) => Self::refuse(error),
                }
            }
            (Opening::Open { .. }, Body::Frame(bytes)) => match self.server.respond(&bytes) {
                Some(reply) => {
                    let mut out = Vec::with_capacity(reply.len());
                    match reply.write(&mut out) {
                        Ok(()) => Outcome::Reply(Message {
                            error: ErrorCode::NORMAL,
                            body: Body::Frame(out),
                        }),
                        Err(_) => Outcome::Silent,
                    }
                }
                None => Outcome::Silent,
            },
            _ => Self::refuse(ErrorCode::UNSUPPORTED),
        }
    }

    fn failed(
        &mut self,
        failure: &Fail<<Frames<Message> as fictionet::stdlib::codec::Decode>::Error>,
    ) -> Outcome<Message> {
        use fictionet::stdlib::protocols::fins::tcp::Error;
        match failure {
            Fail::Protocol(Error::Magic) => Self::refuse(ErrorCode::NOT_FINS),
            Fail::Protocol(Error::Length(_)) => Self::refuse(ErrorCode::TOO_LONG),
            Fail::Protocol(_) => Self::refuse(ErrorCode::UNSUPPORTED),
            _ => Outcome::End,
        }
    }
}

// ---------------------------------------------------------------------
// UDP

/// A FINS/UDP server on a UDP socket: each datagram one frame, each reply
/// to its sender. A datagram waits while the reply before it is unsent,
/// or while the budget has no room for [`MOST_HELD`].
#[derive(Audit)]
pub struct Udp<C> {
    server: Server<C>,
    reply: Option<Datagram<SocketAddr>>,
}

/// A FINS/UDP server for `controller`, for
/// [`Host::udp_stack`](fictionet::stdlib::world::net::Host::udp_stack).
pub fn udp<C: Controller>(controller: C) -> Udp<C> {
    Udp {
        server: Server::new(controller),
        reply: None,
    }
}

impl<C: Controller> Udp<C> {
    /// The FINS half.
    pub fn server(&self) -> &Server<C> {
        &self.server
    }
}

impl<C: Controller> Layer for Udp<C> {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
        let datagram = match event {
            DatagramEvent::Datagram(d) => d,
            DatagramEvent::Sent(_) | DatagramEvent::Ended => return Ok(Admit::Taken),
        };
        if self.reply.is_some() {
            return Ok(Admit::Blocked(DatagramEvent::Datagram(datagram)));
        }
        let Some(charge) = env.budget().charge(MOST_HELD) else {
            return Ok(Admit::Blocked(DatagramEvent::Datagram(datagram)));
        };
        let from = *datagram.meta();
        let reply = self.server.respond(datagram.payload());
        drop(datagram);
        if let Some(reply) = reply {
            // The reply's bytes, paid for on their own before they are
            // copied, while the answer's charge still covers the frame.
            let Some(mut bytes) = ChargedBytes::with_capacity(env.budget(), reply.len()) else {
                return Ok(Admit::Taken);
            };
            if bytes.fill(|out| reply.write(out)).is_ok() {
                self.reply = Some(Datagram::new(bytes.into_chunk(), from));
            }
        }
        drop(charge);
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        self.reply.take().map(DatagramCommand::Send)
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}


