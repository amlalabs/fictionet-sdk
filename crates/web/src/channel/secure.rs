use super::{Channel, Connection, OwnedNet, Scheme, Time};
use crate::{PIECE, Shared, connection::BACKING};
use alloc::{boxed::Box, vec};
use fictionet_interface_byte_stream::{Command, socket::MakeBuffer};
use fictionet_tls_rustls::{TlsServer, rustls::ServerConfig};

struct Buffers;
impl MakeBuffer<Shared> for Buffers {
    fn alloc(&mut self, size: usize) -> Option<Shared> {
        Some(vec![0; size].into())
    }
}

/// One TLS connection of a [`Server`](crate::Server). A live rustls handshake cannot be cloned.
pub struct Https(Box<TlsServer<Shared, Buffers>>);

impl Channel for Https {
    type Config = ServerConfig;
    const SCHEME: Scheme = Scheme::Https;

    fn new(config: &ServerConfig) -> Option<Self> {
        let tls = TlsServer::builder(config, Buffers)
            .segment_bytes(PIECE)
            .backing_bytes(BACKING)
            .build()
            .ok()?;
        Some(Self(Box::new(tls)))
    }

    fn serves(&self, host: &str) -> bool {
        self.0.session().is_some_and(|session| {
            session
                .server_name()
                .is_some_and(|name| host.eq_ignore_ascii_case(name))
                && session.alpn_protocol().is_none_or(|p| p == b"http/1.1")
        })
    }

    fn transfer(
        &mut self,
        wire: &mut Connection,
        net: &mut OwnedNet,
        now: Time,
        credit: bool,
    ) -> Option<bool> {
        let tls = &mut self.0;
        let mut moved = if tls.command_room()
            && let Some(command) = wire.engine.give_below()
        {
            // A silent handshake cannot send close_notify. End it when
            // HTTP closes its write side on the first idle deadline.
            if matches!(command, Command::FinishWrite) {
                tls.session()?;
            }
            tls.take_command(command).ok()?;
            true
        } else {
            false
        };
        moved |= if wire.socket.command_room()
            && let Some(command) = tls.give_command()
        {
            wire.socket.take(command).ok()?;
            true
        } else {
            false
        };
        let read = credit && tls.event_room() && !tls.holds_event();
        moved |= wire.move_tcp(net, read);
        if read && let Some(event) = wire.socket.give() {
            tls.take_event(event).ok()?;
            moved = true;
        }
        if credit && let Some(event) = tls.give_event() {
            wire.engine.take_below(now, event).ok()?;
            moved = true;
        }
        Some(moved)
    }

    fn flushed(&self) -> bool {
        !self.0.holds_command() && !self.0.has_work()
    }
}
