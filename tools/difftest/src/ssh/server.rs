//! Fictionet's engine as a whole server over a stream of octets, with no I/O:
//! the packets below it, and the programs above it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use fictionet_core::Time;
use fictionet_engine_ssh::{
    Below, Bytes, ChanReq, ChanType, ChannelState, Command, GlobalReq, Notice, Strict, TakeError,
    TransportOutput,
};
use fictionet_proto_ssh::ident::{IdentError, IdentMode, MAX_LINE, ident_line, recv_client_ident};
use fictionet_proto_ssh::ssh::MAX_PACKET;
use num_bigint::BigUint;

use super::buf::Buf;
use super::cipher::{Broken, Protection, TO_CLIENT, TO_SERVER};
use super::program::{Exit, Program};
use super::world::{Material, Services, User};
use super::{decode, encode};

/// RFC 4253 section 11.1.
const PROTOCOL_ERROR: u32 = 2;
const KEY_EXCHANGE_FAILED: u32 = 3;
const MAC_ERROR: u32 = 5;

/// How the server behaves where the RFCs leave it open.
#[derive(Clone)]
pub struct Config {
    pub services: Services,
    /// The logins that may fail.
    pub failed_logins: u32,
    /// The channels at once. A connection to a forwarded port takes two.
    pub channels: usize,
    /// Sends its KEXINIT at once, not only after the client's.
    pub begins: bool,
    /// Starts a key exchange after so many octets sent under the same keys.
    pub rekeys_after: Option<u64>,
    /// Asks the client whether it is still there, once it has logged in.
    pub asks: bool,
}

/// What took place, for a test to look at.
#[derive(Clone, Copy, Debug, Default)]
pub struct Tally {
    pub strict: bool,
    /// How often a direction got new keys.
    pub exchanges: u64,
    /// Whether the client answered when it was asked.
    pub answered: bool,
}

type Engine = fictionet_engine_ssh::Server<Buf, Services, User>;

pub struct Server {
    ssh: Engine,
    now: Time,
    rekeys_after: Option<u64>,
    asks: bool,
    tally: Tally,
    input: Vec<u8>,
    output: Vec<u8>,
    receiving: Protection,
    sending: Protection,
    /// The epochs of the two.
    epochs: (u64, u64),
    /// Commands the engine had no room for yet, oldest first.
    commands: VecDeque<Command<Buf, BigUint>>,
    /// The channels that are open or being opened.
    open: BTreeSet<u32>,
    /// Those of them whose own data ended.
    ended: BTreeSet<u32>,
    /// The program of each channel that asked for one.
    programs: BTreeMap<u32, Program>,
    /// The channels of connections to a forwarded port, each with the one at
    /// its other end while that is there. The program of such a channel is a
    /// `cat` whose input comes in at the other end.
    ends: BTreeMap<u32, Option<u32>>,
    /// The channels of connections that have no other end yet, oldest first.
    dialing: VecDeque<u32>,
    /// The ports picked so far.
    picked: u32,
    /// The engine has taken the client's identification.
    identified: bool,
    closed: bool,
}

/// The protection that `material` gives one direction.
fn protection(material: Option<&Arc<Material>>, letters: [u8; 3]) -> Protection {
    let Some(material) = material else {
        return Protection::none();
    };
    let Material { agreed, negotiated } = &**material;
    let (cipher, mac) = if letters == TO_SERVER {
        (&negotiated.enc_c2s, &negotiated.mac_c2s)
    } else {
        (&negotiated.enc_s2c, &negotiated.mac_s2c)
    };
    Protection::new(cipher.as_ref(), mac.as_ref(), agreed, letters)
}

impl Server {
    pub fn new(config: Config, now: Time) -> Self {
        let user = config.services.user.clone();
        let ssh = Engine::builder(config.services, user)
            .failed_logins(config.failed_logins)
            .channels(config.channels)
            .build(now);
        let mut commands = VecDeque::from([Command::Identify]);
        if config.begins {
            commands.push_back(Command::Rekey);
        }
        let mut server = Self {
            ssh: ssh.expect("the settings are valid"),
            now,
            rekeys_after: config.rekeys_after,
            asks: config.asks,
            tally: Tally::default(),
            input: Vec::new(),
            output: Vec::new(),
            receiving: Protection::none(),
            sending: Protection::none(),
            epochs: (0, 0),
            commands,
            open: BTreeSet::new(),
            ended: BTreeSet::new(),
            programs: BTreeMap::new(),
            ends: BTreeMap::new(),
            dialing: VecDeque::new(),
            picked: 0,
            identified: false,
            closed: false,
        };
        server.run(now);
        server
    }

    /// Takes octets from the client.
    pub fn receive(&mut self, octets: &[u8], now: Time) {
        self.input.extend_from_slice(octets);
        self.run(now);
    }

    /// The octets for the client since the last call.
    pub fn output(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.output)
    }

    /// Whether the server has closed the stream.
    pub const fn closed(&self) -> bool {
        self.closed
    }

    pub const fn tally(&self) -> Tally {
        Tally {
            strict: matches!(self.ssh.strict(), Strict::On),
            exchanges: self.ssh.receive_epoch() + self.ssh.send_epoch(),
            ..self.tally
        }
    }

    /// When to call [`Self::run`] without new octets.
    pub fn wake(&self) -> Option<Time> {
        self.ssh.wake()
    }

    /// Works until nothing moves any more.
    pub fn run(&mut self, now: Time) {
        self.now = now;
        while self.command() | self.read() | self.ssh.step(now) | self.write() | self.programs() {}
    }

    /// Takes the engine's next notice, or gives it the oldest command: what a
    /// command tells the server is seen before the next one.
    fn command(&mut self) -> bool {
        if let Some(notice) = self.ssh.give_above() {
            self.notice(notice);
            return true;
        }
        let Some(command) = self.commands.pop_front() else {
            return false;
        };
        if let Err(TakeError::Busy(command)) = self.ssh.take_above(self.now, command) {
            self.commands.push_front(command);
            return false;
        }
        true
    }

    fn notice(&mut self, notice: Notice<Buf>) {
        let accepted = true;
        match notice {
            Notice::OpenRequested {
                id,
                kind: ChanType::DirectTcpip { host, port, .. },
            } => self.connect(id, host, port),
            // The client's own channels are there since it asked for them.
            Notice::Opened { id } if self.open.insert(id) => self.connected(id),
            Notice::OpenRequested { id, .. } => {
                self.open.insert(id);
                self.commands.push_back(Command::AnswerOpen {
                    id,
                    accepted,
                    reason: 1,
                });
            }
            Notice::Authenticated { .. } if self.asks => {
                self.commands.push_back(Command::GlobalRequest {
                    want_reply: true,
                    request: GlobalReq::Other {
                        label: Buf::new(b"keepalive@openssh.com"),
                        data: Buf::empty(),
                    },
                });
            }
            Notice::Global(request) => {
                self.picked += 1;
                self.commands.push_back(Command::AnswerGlobal {
                    accepted: !matches!(request, GlobalReq::Other { .. }),
                    allocated: 40_000 + self.picked,
                });
            }
            Notice::GlobalResult { .. } => self.tally.answered = true,
            Notice::Request { id, request } => self.request(id, &request),
            Notice::Closed { id } => {
                self.open.remove(&id);
                self.ended.remove(&id);
                self.programs.remove(&id);
                if let Some(Some(far)) = self.ends.remove(&id) {
                    self.ends.insert(far, None);
                }
            }
            _ => {}
        }
    }

    /// Does what the client asks for in the channel `id`.
    fn request(&mut self, id: u32, request: &ChanReq<Buf>) {
        let accepted = true;
        let program = match request {
            ChanReq::Shell => Program::shell(),
            ChanReq::Exec { command } => {
                Program::command(&String::from_utf8_lossy(command.as_ref()))
            }
            ChanReq::Subsystem { .. } => Program::command("cat"),
            ChanReq::Signal { label } => {
                let program = self.programs.get_mut(&id);
                if let Some(program) = program.filter(|_| label.as_ref() == b"TERM") {
                    program.kill();
                }
                return;
            }
            ChanReq::PtyReq { .. }
            | ChanReq::Env { .. }
            | ChanReq::X11Req { .. }
            | ChanReq::Other { .. } => {
                let answer = Command::AnswerRequest { id, accepted };
                return self.commands.push_back(answer);
            }
            _ => return,
        };
        // The engine refuses a program in the channel of a connection.
        let connection = self.ends.contains_key(&id);
        if !connection && !self.ssh.channel(id).is_some_and(|channel| channel.started) {
            self.programs.insert(id, program);
        }
        self.commands
            .push_back(Command::AnswerRequest { id, accepted });
    }

    /// Connects the channel `id` to `port`, where only the client's own
    /// forwards listen.
    fn connect(&mut self, id: u32, host: Buf, port: u32) {
        let forwards = self.ssh.local_forwards();
        let mut granted = (0..forwards.len()).filter_map(|at| forwards.get(at));
        let accepted = granted.any(|forward| forward.port == port);
        self.commands.push_back(Command::AnswerOpen {
            id,
            accepted,
            reason: 2,
        });
        if accepted {
            self.open.insert(id);
            self.dialing.push_back(id);
            self.commands
                .push_back(Command::OpenLocal(ChanType::ForwardedTcpip {
                    orig_addr: host.clone(),
                    conn_addr: host,
                    conn_port: port,
                    orig_port: 40_000,
                }));
        }
    }

    /// The channel `id`, the far end of a connection, is open: both ends are
    /// there now.
    fn connected(&mut self, id: u32) {
        let Some(near) = self.dialing.pop_front() else {
            return;
        };
        for (one, other) in [(id, near), (near, id)] {
            self.ends.insert(one, Some(other));
            self.programs.insert(one, Program::command("cat"));
        }
    }

    fn report(&mut self, report: Below<Buf, BigUint>) {
        // What comes after the end is refused, as it should be.
        let _ = self.ssh.take_below(self.now, report);
    }

    /// Gives the engine the client's identification or its next packet.
    fn read(&mut self) -> bool {
        if self.ssh.is_closed() {
            return false;
        }
        if !self.identified {
            return self.read_line();
        }
        if !self.ssh.room_below() {
            return false;
        }
        if self.epochs.0 != self.ssh.receive_epoch() {
            self.epochs.0 = self.ssh.receive_epoch();
            self.receiving = protection(self.ssh.receive_material(), TO_SERVER);
        }
        let sequence = self.ssh.receive_sequence();
        let report = match self.receiving.open(sequence, MAX_PACKET, &mut self.input) {
            Ok(None) => return false,
            Ok(Some(payload)) => self.decoded(&Buf::new(&payload)),
            Err(Broken::Size) => Below::TransportError {
                reason: PROTOCOL_ERROR,
            },
            Err(Broken::Mac) => Below::TransportError { reason: MAC_ERROR },
        };
        self.report(report);
        true
    }

    fn read_line(&mut self) -> bool {
        let line = Buf::new(&self.input);
        let report = match recv_client_ident(IdentMode::Lenient, &self.input, 0) {
            Ok((found, end)) => {
                self.input.drain(..end);
                Below::PeerIdentification(fictionet_engine_ssh::Ident {
                    proto: line.at(found.proto),
                    software: line.at(found.software),
                    comments: found.comments.map(|span| line.at(span)),
                })
            }
            Err(IdentError::Incomplete) => return false,
            Err(_) => Below::InvalidIdentification,
        };
        self.identified = self.ssh.take_below(self.now, report).is_ok();
        true
    }

    /// The packet with `payload`. A wrong guess is of a method that was not
    /// agreed on, so nothing can read it.
    fn decoded(&self, payload: &Buf) -> Below<Buf, BigUint> {
        if self.ssh.skips_packet() && !payload.as_ref().is_empty() {
            return Below::Packet(decode::unrecognized(payload), payload.clone());
        }
        match decode::message(payload) {
            Ok(message) => Below::Packet(message, payload.clone()),
            Err(_) => Below::TransportError {
                reason: match payload.as_ref().first() {
                    Some(30..=49) => KEY_EXCHANGE_FAILED,
                    _ => PROTOCOL_ERROR,
                },
            },
        }
    }

    /// Writes what the engine gives for the client.
    fn write(&mut self) -> bool {
        let Some(out) = self.ssh.give_below() else {
            return false;
        };
        match out {
            TransportOutput::Identification(line) => {
                let mut octets = [0; MAX_LINE];
                let len = ident_line(
                    line.proto.as_ref(),
                    line.software.as_ref(),
                    None,
                    &mut octets,
                );
                let len = len.expect("the harness's own line is right");
                self.output.extend_from_slice(&octets[..len]);
            }
            TransportOutput::Preamble(_) => {}
            TransportOutput::Packet(packet) => {
                if self.epochs.1 != packet.epoch {
                    self.epochs.1 = packet.epoch;
                    self.sending = protection(packet.material.as_ref(), TO_CLIENT);
                }
                let payload = encode::message(&packet.message);
                let octets = self.sending.seal(packet.sequence, &payload);
                self.report(Below::Transmitted {
                    epoch: packet.epoch,
                    bytes: octets.len() as u64,
                });
                self.output.extend(octets);
            }
            TransportOutput::Close => self.closed = true,
        }
        true
    }

    /// Lets every program go on, and starts a key exchange when it is time.
    fn programs(&mut self) -> bool {
        if self.ssh.is_closed() || !self.commands.is_empty() {
            return false;
        }
        let mut moved = false;
        for id in self.open.clone() {
            moved |= self.next(id);
        }
        let due = |after| self.ssh.transmitted_bytes() >= after && !self.ssh.is_exchanging();
        if self.ssh.send_epoch() > 0 && self.rekeys_after.is_some_and(due) {
            self.commands.push_back(Command::Rekey);
            moved = true;
        }
        moved
    }

    /// Does what the channel `id` and its program need next; false when that is
    /// nothing.
    fn next(&mut self, id: u32) -> bool {
        let Some(channel) = self.ssh.channel(id) else {
            return false;
        };
        let far = self.ends.get(&id).copied();
        let started = channel.started || far.is_some();
        let reads = far.is_some()
            || self
                .programs
                .get(&id)
                .is_some_and(|program| started && program.reads());
        if channel.unread > 0 && (channel.client_closed || reads) {
            let mut octets = vec![0; channel.unread];
            let read = self.ssh.recv(id, &mut octets);
            assert_eq!(read, Ok(channel.unread), "all of it fits");
            let to = far.unwrap_or(Some(id));
            if let Some(program) = to.and_then(|to| self.programs.get_mut(&to)) {
                program.input(&octets);
            }
            return true;
        }
        if channel.client_closed {
            if channel.closed {
                self.commands.push_back(Command::Retire { id });
            }
            return channel.closed;
        }
        let finished = |channel: ChannelState| channel.client_ended && channel.unread == 0;
        if self.ended.contains(&id) {
            // A connection ends when both its directions have.
            let closes = far.is_some() && finished(channel);
            if closes && self.programs.remove(&id).is_some() {
                self.commands.push_back(Command::CloseChannel { id });
                return true;
            }
            return false;
        }
        let Some(program) = self.programs.get_mut(&id).filter(|_| started) else {
            return false;
        };
        let input = far.unwrap_or(Some(id));
        let input = input.and_then(|input| self.ssh.channel(input));
        program.run(input.is_none_or(finished));
        if let Some((code, text)) = program.output.front_mut() {
            let now = text.len().min(channel.send_room);
            if now == 0 {
                return false;
            }
            let bytes = Buf::new(&text[..now]);
            let code = *code;
            text.drain(..now);
            if text.is_empty() {
                program.output.pop_front();
            }
            self.commands
                .push_back(Command::SendData { id, code, bytes });
            return true;
        }
        let Some(exit) = program.exit else {
            return false;
        };
        self.ended.insert(id);
        self.commands.push_back(Command::EndOutput { id });
        if far.is_none() {
            self.exited(id, exit);
        }
        true
    }

    /// The program of the session `id` has ended.
    fn exited(&mut self, id: u32, exit: Exit) {
        let exit = match exit {
            Exit::Status(status) => ChanReq::ExitStatus { status },
            Exit::Signal(name) => ChanReq::ExitSignal {
                label: Buf::new(name.as_bytes()),
                core: false,
                message: Buf::empty(),
                lang: Buf::empty(),
            },
        };
        self.commands.push_back(Command::ProgramExit { id, exit });
        self.commands.push_back(Command::CloseAfterExit { id });
    }

    /// The client closed the stream.
    pub fn lost(&mut self, now: Time) {
        self.now = now;
        self.report(Below::TransportLost);
        self.run(now);
    }
}
