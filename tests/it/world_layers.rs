//! What a world host guarantees to TCP layers installed through the public
//! factory: admission, reset and retirement reach the transport even when
//! it refuses a command for now.

use crate::common::echo_stack::Echo;
use fictionet::stdlib::layer::{
    Admit, ByteStream, CommandOf, Env, EventOf, Layer, Packets, StreamCommand,
};
use fictionet::stdlib::network::packet::CheckedIpPacket;
use fictionet::stdlib::network::tcp::{self, TcpLayer};
use fictionet::stdlib::network::{ConnError, ConnectionExt};
use fictionet::stdlib::world::net::{Limits, Net};
use fictionet_test_support::world::world;
use std::convert::Infallible;
use std::net::{Ipv4Addr, SocketAddr};
use std::time::Duration;

/// TCP that refuses each reset once before taking it. Retirement holds
/// belong to the connection owner and cannot be blocked by its transport.
#[derive(fictionet_buf::Audit)]
struct Hesitant {
    inner: TcpLayer,
    refused: bool,
}

impl Layer for Hesitant {
    type Lower = Packets<CheckedIpPacket, fictionet::Packet>;
    type Upper = ByteStream;
    type Report = ();
    type Timer = ();
    type Work = <TcpLayer as Layer>::Work;
    type Done = <TcpLayer as Layer>::Done;
    type Error = Infallible;
    fn report_bytes(report: &()) -> Option<usize> {
        <TcpLayer as Layer>::report_bytes(report)
    }
    fn is_terminal(&self) -> bool {
        self.inner.is_terminal()
    }
    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: EventOf<Self::Lower>,
    ) -> Result<Admit<EventOf<Self::Lower>>, Infallible> {
        self.inner.on_event(env, event)
    }
    fn on_command(
        &mut self,
        env: &mut Env<'_, ()>,
        command: CommandOf<Self::Upper>,
    ) -> Result<Admit<CommandOf<Self::Upper>>, Infallible> {
        if matches!(command, StreamCommand::Reset) {
            if !self.refused {
                self.refused = true;
                return Ok(Admit::Blocked(command));
            }
            self.refused = false;
        }
        self.inner.on_command(env, command)
    }
    fn on_timer(&mut self, env: &mut Env<'_, ()>, timer: ()) -> Result<(), Infallible> {
        self.inner.on_timer(env, timer)
    }
    fn on_done(&mut self, env: &mut Env<'_, ()>, done: Self::Done) -> Result<(), Infallible> {
        self.inner.on_done(env, done)
    }
    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
        self.inner.advance(env)
    }
    fn take_command(&mut self, env: &mut Env<'_, Self::Report>) -> Option<CommandOf<Self::Lower>> {
        self.inner.take_command(env)
    }
    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<Self::Upper>> {
        self.inner.take_event(_env)
    }
    fn take_urgent(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<Self::Upper>> {
        self.inner.take_urgent(_env)
    }
    fn take_work(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Self::Work> {
        self.inner.take_work(_env)
    }
}

impl tcp::Transport for Hesitant {
    fn keep_alive(&mut self, interval: Option<Duration>) { self.inner.keep_alive(interval); }
    fn state(&self) -> smoltcp::socket::tcp::State { self.inner.state() }
    fn handshake(&self) -> Option<&tcp::Handshake> { self.inner.handshake() }
    fn failure(&self) -> Option<ConnError> { tcp::Transport::failure(&self.inner) }
}

async fn greeting(fcx: &fictionet::Cx, conn: &mut tcp::TcpConnection) -> fictionet::Result {
    let mut hello = [0; 6];
    let mut used = 0;
    while used < hello.len() {
        let n = fcx.until_cancelled(conn.read(&mut hello[used..])).await?;
        assert!(n > 0, "the echo ended before its greeting");
        used += n;
    }
    assert_eq!(&hello, b"hello\n");
    Ok(())
}

/// A TCP that refuses resets for now still gets them. The admitted
/// connection counts against its peer while it is open, so the
/// peer's next one is reset, not served.
#[test]
fn a_tcp_that_refuses_commands_for_now_keeps_the_peer_count_and_resets() {
    world(Duration::from_secs(10), |fcx| async move {
        let server = Ipv4Addr::new(104, 18, 0, 2);
        let factory = tcp::Factory::new(|opening: tcp::Opening| Hesitant {
            inner: opening.tcp,
            refused: false,
        });
        let (attacher, attachments) = fictionet::attachments();
        Net::new(fictionet_extras::network::cdn_pools())
            .ipv4_only()
            .limits(Limits {
                connections_per_peer: 1,
                ..Default::default()
            })
            .host("echo", |host| {
                host.at(server).tcp_factory(factory).tcp_stack(
                    7,
                    fictionet::stdlib::layer::Discard,
                    |_| Echo::stack(),
                )
            })
            .start(&fcx, attachments)?;
        let client = fictionet_test_support::sandbox::machine(
            &fcx,
            attacher.attach("client")?,
            Ipv4Addr::new(10, 0, 0, 2),
        );
        let to = SocketAddr::from((server, 7));
        let mut first = fcx.run(client.tcp.connect(&fcx, to)).await?;
        greeting(&fcx, &mut first).await?;
        let mut second = fcx.run(client.tcp.connect(&fcx, to)).await?;
        let refused = fcx
            .race(
                Some(fcx.now() + Duration::from_secs(1)),
                fcx.until_cancelled(second.read(&mut [0; 1])),
            )
            .await;
        assert!(
            matches!(refused, Ok(Err(ConnError::Reset))),
            "the peer's second connection was not reset: {refused:?}"
        );
        // The first is still served.
        fcx.until_cancelled(first.write_all(b"ping\n")).await?;
        let mut echo = [0; 5];
        let mut used = 0;
        while used < echo.len() {
            let n = fcx.until_cancelled(first.read(&mut echo[used..])).await?;
            assert!(n > 0, "the admitted connection ended");
            used += n;
        }
        assert_eq!(&echo, b"ping\n");
        Ok(())
    });
}
