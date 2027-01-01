//! The single join between an HTTP connection and its TCP socket.
use crate::head::{Head, reserved};
use crate::{Error, Field, Limits, MAX_HEADER, MAX_LINE, MAX_METHOD, MAX_TARGET, PIECE, Shared};
use alloc::{boxed::Box, string::String, vec, vec::Vec};
use fictionet_core::Time;
use fictionet_engine_http1::{
    Clock, Command, CommandRefused, Config, Event, Http1, Refusal, http_date,
};
use fictionet_interface_byte_stream::{
    Segment,
    socket::{MakeBuffer, SocketStream},
};
use fictionet_net::{OwnedNet, TcpStream};
use fictionet_proto_http1::http1 as proto;

const BACKING: usize = 16384;
type Http = Http1<Shared, Head, 12544, 4096, 1, 12, 12, proto::Known, Calendar>;

#[derive(Clone, Copy)]
pub struct Calendar(pub Option<i64>);
impl Clock for Calendar {
    fn date(&self, now: Time) -> Option<[u8; 29]> {
        http_date(self.0?.checked_add((now.0 / 1_000_000) as i64)?)
    }
}

/// With zero credit, `SocketStream` may transmit, but cannot pull data out of TCP.
struct Credit(bool);
impl MakeBuffer<Shared> for Credit {
    fn alloc(&mut self, len: usize) -> Option<Shared> {
        if !self.0 {
            return None;
        }
        self.0 = false;
        Some(vec![0; len].into())
    }
}

#[derive(Clone)]
pub struct Connection {
    pub engine: Box<Http>,
    pub stream: TcpStream,
    socket: SocketStream<Shared, 4>,
    first: Option<Event<Shared>>,
    retired: bool,
    pub limits: Limits,
}

impl Connection {
    pub fn new(now: Time, stream: TcpStream, limits: Limits, server: bool) -> Option<Self> {
        let decoder = proto::Config {
            limits: proto::Limits {
                max_target: MAX_TARGET,
                max_method: MAX_METHOD,
                max_header: MAX_HEADER,
                max_trailer: MAX_LINE,
                max_field_line: MAX_LINE,
                max_status_line: 1024,
            },
            max_content: limits.max_body,
        };
        let config = Config {
            decoder,
            idle_timeout: limits.idle_timeout,
            continue_wait: limits.continue_wait,
            peer_known_11: true,
            user_octets: PIECE,
            transport_octets: PIECE * 2,
            piece: PIECE,
            stream_segment: PIECE,
            stream_backing: BACKING,
            failed_pipeline: false,
        };
        let socket = SocketStream::builder(Segment {
            bytes: PIECE,
            backing_bytes: BACKING,
        })
        .queue_bytes(PIECE * 2)
        .build()
        .ok()?;
        let engine = Box::new(Http::new(
            now,
            config,
            server,
            proto::Known,
            Calendar(limits.unix_epoch),
        )?);
        Some(Self {
            engine,
            stream,
            socket,
            first: None,
            retired: false,
            limits,
        })
    }

    pub const fn closed(&self) -> bool {
        self.retired
    }
    pub fn abort(&mut self, net: &mut OwnedNet) {
        if !self.retired {
            let _ = net.abort(self.stream.clone());
            self.retired = true;
        }
    }

    pub fn event(&mut self) -> Option<Event<Shared>> {
        self.first.take().or_else(|| self.engine.give_above())
    }

    pub fn fields(&self) -> Vec<Field> {
        let bytes = self.engine.octets();
        let all: Vec<_> = (0..self.engine.fields())
            .filter_map(|i| {
                let f = self.engine.field(i)?;
                let key = core::str::from_utf8(f.name.of(bytes)?).ok()?;
                Some((key, f.value.of(bytes)?))
            })
            .collect();
        let mut hop = Vec::new();
        for (name, value) in &all {
            if name.eq_ignore_ascii_case("Connection") {
                hop.extend(value.split(|b| *b == b',').map(<[u8]>::trim_ascii));
            }
        }
        all.into_iter()
            .filter(|(key, _)| {
                !reserved(key) && !hop.iter().any(|h| h.eq_ignore_ascii_case(key.as_bytes()))
            })
            .map(|(name, value)| (String::from(name), value.to_vec()))
            .collect()
    }

    pub fn send(&mut self, now: Time, cmd: Command<Shared, Head>) -> Result<(), Error> {
        let clean = !self.engine.holds_up() && self.first.is_none();
        match self.engine.take_above(now, cmd) {
            Ok(()) => {}
            Err(CommandRefused::Busy(_)) => return Err(Error::Busy),
            Err(CommandRefused::Room {
                mut command,
                needed,
            }) => {
                if needed > BACKING {
                    return Err(Error::Limit);
                }
                match &mut command {
                    Command::Request { room, .. } | Command::Response { room, .. } => {
                        *room = vec![0; needed].into();
                    }
                    _ => return Err(Error::Invalid),
                }
                self.engine
                    .take_above(now, command)
                    .map_err(|_| Error::Invalid)?;
            }
        }
        if clean {
            match self.engine.give_above() {
                Some(Event::Refused {
                    reason: Refusal::Invalid,
                }) => return Err(Error::Invalid),
                Some(Event::Refused {
                    reason: Refusal::Closed,
                }) => return Err(Error::Closed),
                event => self.first = event,
            }
        }
        Ok(())
    }

    pub fn drive(&mut self, now: Time, net: &mut OwnedNet) -> bool {
        self.pump(now, net, true)
    }

    pub fn pump(&mut self, now: Time, net: &mut OwnedNet, read: bool) -> bool {
        if self.retired {
            return false;
        }
        let mut changed = if self.socket.command_room()
            && let Some(command) = self.engine.give_below()
        {
            if self.socket.take(command).is_err() {
                self.abort(net);
                return true;
            }
            true
        } else {
            false
        };
        let credit =
            read && self.engine.room_below() && !self.engine.holds_up() && self.first.is_none();
        changed |= self
            .socket
            .drive(&mut net.tcp_mut(&self.stream), &mut Credit(credit));
        if credit && let Some(event) = self.socket.give() {
            if self.engine.take_below(now, event).is_err() {
                self.abort(net);
                return true;
            }
            changed = true;
        }
        // A single TCP read can queue several chunk events. Their owner may
        // withhold credit for all of them. The engine reserves room for the
        // deadline even then, and protects its parked head and trailer spans.
        if self.first.is_none()
            && ((read && !self.engine.holds_up())
                || self.engine.wake().is_some_and(|due| due.0 <= now.0))
        {
            changed |= self.engine.step(now);
        }
        if !self.engine.live() && !self.engine.holds_down() && self.socket.charged_send() == 0 {
            let _ = net.close(self.stream.clone());
            self.retired = true;
            changed = true;
        }
        changed
    }
}
