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

#[cfg(kani)]
#[path = "../../../../verification/ot/kani/fins_opening.rs"]
mod opening;
#[cfg(kani)]
#[path = "../../../../verification/ot/kani/fins_resources.rs"]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::Seed;
    use fictionet::stdlib::layer::{Budget, Harness};
    use fictionet::stdlib::protocols::fins::{Address, AreaData, CommandCode, Header, Mode};

    /// A CJ2M with a DM area of 1,024 words, and its mode.
    pub(super) struct Cj2m {
        pub dm: Vec<u16>,
        pub mode: Mode,
        identity: ControllerIdentity,
        configuration: ControllerConfiguration,
    }

    impl Cj2m {
        pub fn new() -> Cj2m {
            Cj2m {
                dm: vec![0; 1024],
                mode: Mode::Run,
                identity: ControllerIdentity::new(
                    b"CJ2M-CPU32",
                    b"02.01",
                    AreaData {
                        program_area: 20,
                        iom: 23,
                        dm_words: 32768,
                        timer_counter: 8,
                        em_banks: 1,
                        unused: 0,
                        memory_card: 0,
                        memory_card_size: 0,
                    },
                )
                .unwrap(),
                configuration: ControllerConfiguration {
                    bus_units: [0; 16],
                    reserved: [0; 32],
                    bus_masters: 0,
                    racks: 1,
                },
            }
        }

        fn words(
            &mut self,
            area: Area,
            address: MemoryAddress,
            n: usize,
        ) -> Result<&mut [u16], EndCode> {
            if area != Area::DmWord {
                return Err(EndCode::AREA_MISSING);
            }
            let start = usize::from(address.word);
            if start >= self.dm.len() {
                return Err(EndCode::ADDRESS_RANGE);
            }
            self.dm
                .get_mut(start..start + n)
                .ok_or(EndCode::ADDRESS_RANGE_EXCEEDED)
        }
    }

    impl Controller for Cj2m {
        fn read(
            &mut self,
            area: Area,
            address: MemoryAddress,
            out: &mut [u8],
        ) -> Result<(), EndCode> {
            let words = self.words(area, address, out.len() / 2)?;
            for (chunk, word) in out.as_chunks_mut::<2>().0.iter_mut().zip(words.iter()) {
                chunk.copy_from_slice(&word.to_be_bytes());
            }
            Ok(())
        }
        fn write(
            &mut self,
            area: Area,
            address: MemoryAddress,
            data: &[u8],
        ) -> Result<(), EndCode> {
            if self.mode == Mode::Run {
                return Err(EndCode::WRONG_MODE_RUNNING);
            }
            let words = self.words(area, address, data.len() / 2)?;
            for (word, chunk) in words.iter_mut().zip(data.as_chunks::<2>().0) {
                *word = u16::from_be_bytes(*chunk);
            }
            Ok(())
        }
        fn run(&mut self, mode: RunMode) -> Result<(), EndCode> {
            self.mode = match mode {
                RunMode::Monitor => Mode::Monitor,
                RunMode::Run => Mode::Run,
            };
            Ok(())
        }
        fn stop(&mut self) -> Result<(), EndCode> {
            self.mode = Mode::Program;
            Ok(())
        }
        fn identity(&self) -> &ControllerIdentity {
            &self.identity
        }
        fn configuration(&self) -> &ControllerConfiguration {
            &self.configuration
        }
        fn status(&self) -> ControllerStatus {
            ControllerStatus::new(self.mode)
        }
        fn node(&self) -> u8 {
            1
        }
    }

    fn command(command: &Command, service: u8) -> Vec<u8> {
        Frame {
            header: Header::command(
                Address {
                    network: 0,
                    node: 1,
                    unit: 0,
                },
                Address {
                    network: 0,
                    node: 2,
                    unit: 0,
                },
                service,
            ),
            code: command.code(),
            text: command.to_text().unwrap(),
        }
        .to_bytes()
        .unwrap()
    }

    fn ask(server: &mut Server<Cj2m>, c: &Command) -> (EndCode, Response) {
        let reply = server.respond(&command(c, 7)).unwrap();
        assert!(reply.header.response);
        assert_eq!(reply.header.service, 7);
        assert_eq!(reply.header.destination.node, 2);
        assert_eq!(reply.code, c.code());
        Response::parse(reply.code, &reply.text).unwrap()
    }

    #[test]
    fn memory_follows_the_controllers_mode() {
        let mut server = Server::new(Cj2m::new());
        let write = Command::MemoryAreaWrite {
            area: Area::DmWord,
            address: MemoryAddress { word: 100, bit: 0 },
            count: 2,
            data: vec![0x12, 0x34, 0xab, 0xcd],
        };
        assert_eq!(
            ask(&mut server, &write),
            (EndCode::WRONG_MODE_RUNNING, Response::Done)
        );
        assert_eq!(
            ask(&mut server, &Command::Stop),
            (EndCode::NORMAL, Response::Done)
        );
        let Response::ControllerStatus(status) = ask(&mut server, &Command::ControllerStatusRead).1
        else {
            panic!("a status")
        };
        assert_eq!((status.mode, status.running), (Mode::Program, false));
        assert_eq!(ask(&mut server, &write), (EndCode::NORMAL, Response::Done));
        let read = Command::MemoryAreaRead {
            area: Area::DmWord,
            address: MemoryAddress { word: 99, bit: 0 },
            count: 4,
        };
        assert_eq!(
            ask(&mut server, &read),
            (
                EndCode::NORMAL,
                Response::Memory(vec![0, 0, 0x12, 0x34, 0xab, 0xcd, 0, 0])
            )
        );
        assert_eq!(
            ask(
                &mut server,
                &Command::Run {
                    mode: Some(RunMode::Monitor)
                }
            ),
            (EndCode::NORMAL, Response::Done)
        );
        assert_eq!(server.controller().mode, Mode::Monitor);
    }

    #[test]
    fn what_the_controller_lacks_gets_its_end_code() {
        let mut server = Server::new(Cj2m::new());
        let cases = [
            (
                Command::MemoryAreaRead {
                    area: Area::CioWord,
                    address: MemoryAddress::default(),
                    count: 1,
                },
                EndCode::AREA_MISSING,
            ),
            (
                Command::MemoryAreaRead {
                    area: Area::DmWord,
                    address: MemoryAddress { word: 1020, bit: 0 },
                    count: 10,
                },
                EndCode::ADDRESS_RANGE_EXCEEDED,
            ),
            (Command::ClockRead, EndCode::CLOCK_MISSING),
            (
                Command::Other {
                    code: CommandCode(0x21, 0x02),
                    text: vec![0, 0, 1],
                },
                EndCode::UNDEFINED_COMMAND,
            ),
        ];
        for (c, end) in cases {
            let reply = server.respond(&command(&c, 1)).unwrap();
            assert_eq!(&reply.text[..2], &end.0.to_be_bytes(), "{c:?}");
        }
        // A command the codec refuses gets the end code it names.
        let mut bytes = command(&Command::ClockRead, 1);
        bytes.push(0);
        let reply = server.respond(&bytes).unwrap();
        assert_eq!(
            Response::parse(reply.code, &reply.text),
            Ok((EndCode::COMMAND_TOO_LONG, Response::Done))
        );
        // A response, or a command wanting none, gets nothing.
        let mut response = bytes.clone();
        response[0] = 0xc0;
        assert!(server.respond(&response).is_none());
        response[0] = 0x81;
        assert!(server.respond(&response).is_none());
    }

    fn tcp_exchange(harness: &mut Harness<TcpStack<Cj2m>>, message: Message) -> Vec<Message> {
        harness.push(&message.to_bytes().unwrap()).unwrap();
        let mut out = harness.take_output();
        let mut messages = Vec::new();
        while !out.is_empty() {
            let (m, used) = Message::parse_prefix(&out).unwrap().unwrap();
            messages.push(m);
            out.drain(..used);
        }
        messages
    }

    #[test]
    fn tcp_opens_with_a_node_address_then_carries_frames() {
        let mut harness = Harness::new(Seed::from_u64(1), tcp_stack(Cj2m::new()));
        let replies = tcp_exchange(
            &mut harness,
            Message {
                error: ErrorCode::NORMAL,
                body: Body::NodeRequest { client: 0 },
            },
        );
        assert_eq!(
            replies,
            [Message {
                error: ErrorCode::NORMAL,
                body: Body::NodeResponse {
                    client: 239,
                    server: 1
                }
            }]
        );
        let frame = command(
            &Command::ControllerDataRead {
                part: Some(DataPart::Identity),
            },
            3,
        );
        let replies = tcp_exchange(
            &mut harness,
            Message {
                error: ErrorCode::NORMAL,
                body: Body::Frame(frame),
            },
        );
        let [
            Message {
                body: Body::Frame(bytes),
                ..
            },
        ] = &replies[..]
        else {
            panic!("one frame back: {replies:?}")
        };
        let reply = Frame::parse(bytes).unwrap();
        let (end, Response::ControllerData(ControllerData::Identity(identity))) =
            Response::parse(reply.code, &reply.text).unwrap()
        else {
            panic!("controller data")
        };
        assert_eq!(end, EndCode::NORMAL);
        assert_eq!(identity, *Cj2m::new().identity());
        assert!(!harness.ended());
    }

    #[test]
    fn tcp_refusals_notify_and_close() {
        let frame = command(&Command::ClockRead, 3);
        for (first, error) in [
            (Body::Frame(frame), ErrorCode::UNSUPPORTED),
            (Body::NodeRequest { client: 1 }, ErrorCode::SAME_NODE),
            (
                Body::NodeRequest { client: 300 },
                ErrorCode::CLIENT_NODE_RANGE,
            ),
        ] {
            let mut harness = Harness::new(Seed::from_u64(2), tcp_stack(Cj2m::new()));
            let replies = tcp_exchange(
                &mut harness,
                Message {
                    error: ErrorCode::NORMAL,
                    body: first,
                },
            );
            assert_eq!(
                replies,
                [Message {
                    error,
                    body: Body::ErrorNotification
                }]
            );
            assert!(harness.ended());
        }
        let mut harness = Harness::new(Seed::from_u64(3), tcp_stack(Cj2m::new()));
        harness.push(b"FINT\0\0\0\x0c").unwrap();
        let out = harness.take_output();
        assert_eq!(
            Message::parse(&out),
            Ok(Message {
                error: ErrorCode::NOT_FINS,
                body: Body::ErrorNotification
            })
        );
        assert!(harness.ended());
    }

    #[test]
    fn a_tcp_frame_waits_until_its_answer_is_paid_for() {
        let open = Message {
            error: ErrorCode::NORMAL,
            body: Body::NodeRequest { client: 0 },
        }
        .to_bytes()
        .unwrap();
        let budget = Budget::new(MOST_HELD - 1);
        let mut harness =
            Harness::with_budget(Seed::from_u64(4), tcp_stack(Cj2m::new()), budget.clone());
        harness.push(&open).unwrap();
        assert!(harness.output().is_empty());
        assert!(budget.used() < MOST_HELD);
    }

    /// Each answer of a long session of frames, of every command and size
    /// and some of any bytes, holds at most the responder's charge and asks
    /// for at most that much (per input byte 0, fixed [`MOST_HELD`], as in
    /// the counted proofs).
    #[test]
    fn costed_fins_answers_stay_within_the_charge() {
        use crate::cost::{Charged, Costs, Linear};
        use fictionet::Entropy;
        let entropy = fictionet::SeededEntropy::new(Seed::from_u64(9));
        let linear = Linear {
            num: 0,
            den: 1,
            fixed: MOST_HELD,
        };
        let mut controller = Cj2m::new();
        controller.mode = Mode::Program;
        let mut server = TcpServer::new(controller);
        server.opening = Opening::Open { client: 2 };
        let mut costs = Costs::new("FINS/TCP answers");
        let mut last = None;
        for _ in 0..fictionet::stdlib::test_support::rounds(20_000) {
            let below = |n: u64| entropy.random_below(n);
            let count = [1, 999, below(1000) as u16][below(3) as usize];
            let c = match below(7) {
                0 => Command::MemoryAreaRead {
                    area: Area::DmWord,
                    address: MemoryAddress {
                        word: below(1024) as u16,
                        bit: 0,
                    },
                    count,
                },
                1 => Command::MemoryAreaWrite {
                    area: Area::DmWord,
                    address: MemoryAddress {
                        word: below(1024) as u16,
                        bit: 0,
                    },
                    count: count.min(997),
                    data: vec![0x5a; 2 * usize::from(count.min(997))],
                },
                2 => Command::ControllerDataRead {
                    part: [
                        None,
                        Some(DataPart::Identity),
                        Some(DataPart::Configuration),
                    ][below(3) as usize],
                },
                3 => Command::ControllerStatusRead,
                4 => Command::ClockRead,
                5 => Command::Run {
                    mode: Some(RunMode::Monitor),
                },
                // Main code 0x21 has no command this module types.
                _ => Command::Other {
                    code: CommandCode(0x21, below(256) as u8),
                    text: vec![1; below(64) as usize],
                },
            };
            let bytes = if below(8) == 0 {
                let mut junk = vec![0; below(40) as usize];
                entropy.fill_random(&mut junk);
                junk
            } else {
                command(&c, 1)
            };
            let message = Message {
                error: ErrorCode::NORMAL,
                body: Body::Frame(bytes.clone()),
            };
            let reply = costs.step(bytes.len(), MOST_HELD, linear, || {
                drop(last.take());
                Charged::new(server.answer(message), 0)
            });
            last = Some(reply);
        }
        costs.print();
    }

    /// The first way the opening's rules break over every sequence of up
    /// to three messages a client may send: a node request the server
    /// takes or refuses, a frame, or another command. The rules: a frame
    /// is answered only after a node response, a node is given at most
    /// once, and a refusal is the last thing the connection sends.
    fn opening_broken<A>(make: impl Fn() -> A) -> Option<String>
    where
        A: Answer<Decoder = Frames<Message>, Reply = Message>,
    {
        let frame = command(&Command::ClockRead, 1);
        let inputs = [
            Body::NodeRequest { client: 0 },
            Body::NodeRequest { client: 1 },
            Body::Frame(frame),
            Body::Confirmation(Vec::new()),
        ];
        for length in 1..=3u32 {
            for choice in 0..inputs.len().pow(length) {
                let mut server = make();
                let (mut given, mut over) = (false, false);
                let mut rest = choice;
                for _ in 0..length {
                    let body = inputs[rest % inputs.len()].clone();
                    rest /= inputs.len();
                    if over {
                        break;
                    }
                    let outcome = server.answer(Message {
                        error: ErrorCode::NORMAL,
                        body,
                    });
                    let (reply, last) = match outcome {
                        Outcome::Reply(m) => (Some(m), false),
                        Outcome::Last(m) => (Some(m), true),
                        Outcome::Silent => (None, false),
                        Outcome::End => (None, true),
                    };
                    match reply.map(|m| m.body) {
                        Some(Body::Frame(_)) if !given => {
                            return Some(format!("sequence {choice}: a frame before the opening"));
                        }
                        Some(Body::NodeResponse { .. }) if given => {
                            return Some(format!("sequence {choice}: a second node"));
                        }
                        Some(Body::NodeResponse { .. }) => given = true,
                        Some(Body::ErrorNotification) if !last => {
                            return Some(format!("sequence {choice}: a refusal that is not last"));
                        }
                        _ => {}
                    }
                    over = last;
                }
            }
        }
        None
    }

    /// A server that answers frames whether or not the opening is done:
    /// the opening's rules must catch it.
    struct Ungated(TcpServer<Cj2m>);

    impl Answer for Ungated {
        type Decoder = Frames<Message>;
        type Reply = Message;

        fn most_held(&self) -> usize {
            MOST_HELD
        }

        fn held(reply: &Message) -> usize {
            TcpServer::<Cj2m>::held(reply)
        }

        fn answer(&mut self, message: Message) -> Outcome<Message> {
            if let Body::Frame(bytes) = &message.body
                && let Some(reply) = self.0.server.respond(bytes)
            {
                return Outcome::Reply(Message {
                    error: ErrorCode::NORMAL,
                    body: Body::Frame(reply.to_bytes().unwrap()),
                });
            }
            self.0.answer(message)
        }
    }

    #[test]
    fn the_opening_keeps_its_rules_and_the_check_catches_a_server_that_does_not() {
        assert_eq!(opening_broken(|| TcpServer::new(Cj2m::new())), None);
        assert!(opening_broken(|| Ungated(TcpServer::new(Cj2m::new()))).is_some());
    }
}
