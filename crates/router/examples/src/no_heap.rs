//! Without a heap: a machine behind a TAP, a tunnel that carries bare IP
//! packets, two rules, and a server on the router. The two devices have
//! different types, so the ports hold an enum of them.

use core::mem::MaybeUninit;

use fictionet_core::{Address, Cidr, PrefixTooLong};
use fictionet_net::Route;
use fictionet_net::address::{HardwareAddress, IpProtocol, Ipv4Address};
use fictionet_net::phy::{Device, DeviceCapabilities};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{BorrowedNet, Limits, Net, Secrets, TcpListener};
use fictionet_router::{Hop, LinkSecrets, Origin, Packet, Port, Refusal, Router, Slot};

const TCP: TcpBuffers = TcpBuffers::new()
    .receive_bytes(1024)
    .send_bytes(1024)
    .early_runs(8);

const TAP: usize = 0;
const TUNNEL: usize = 1;

/// The network has the router for its device, which carries IP packets: it looks
/// up no neighbours, and 3 places are the fewest there can be. So are 4 for answers
/// to pings.
const SOCKETS: Limits<'_> = Limits::new().tcp(&[(2, TCP)]).neighbors(3).icmp_messages(4);

enum Side<T, U> {
    Tap(T),
    Tunnel(U),
}

impl<T: Device, U: Device> Side<T, U> {
    fn device(&mut self) -> &mut dyn Device {
        match self {
            Self::Tap(tap) => tap,
            Self::Tunnel(tunnel) => tunnel,
        }
    }
}

impl<T: Device, U: Device> Device for Side<T, U> {
    fn capabilities(&self) -> DeviceCapabilities {
        match self {
            Self::Tap(tap) => tap.capabilities(),
            Self::Tunnel(tunnel) => tunnel.capabilities(),
        }
    }

    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        self.device().receive(now)
    }

    fn release(&mut self) {
        self.device().release();
    }

    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        self.device().transmit(now, len)
    }

    fn send(&mut self) {
        self.device().send();
    }
}

fn only_tcp_from_the_tunnel(packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
    match (packet.origin(), hop) {
        (Origin::Port(TUNNEL), Hop::Port { port: TAP, .. })
            if packet.protocol()? != IpProtocol::Tcp =>
        {
            Err(Refusal::Reject)
        }
        _ => Ok(()),
    }
}

fn no_mail(packet: &mut Packet<'_>, _: &mut Hop) -> Result<(), Refusal> {
    if packet.protocol()? != IpProtocol::Tcp {
        return Ok(());
    }
    match packet.flow()? {
        Some(flow) if flow.destination.port == 25 => Err(Refusal::Reject),
        _ => Ok(()),
    }
}

/// Greets the next connection, if there is one, and closes it.
fn greet(
    net: &mut BorrowedNet<'_>,
    listener: &mut TcpListener,
) -> Result<(), fictionet_net::Error> {
    if let Some(stream) = net.accept(listener)? {
        net.tcp_mut(&stream).send(b"hello")?;
        net.close(stream)?;
    }
    Ok(())
}

/// `secrets` are the `Net`'s. `wait` sleeps until a
/// device has a frame or the time given has come.
pub fn no_heap<T: Device, U: Device, E>(
    (tap, tap_mac, tap_secrets): (T, HardwareAddress, LinkSecrets),
    (tunnel, tunnel_secrets): (U, LinkSecrets),
    slots: &mut [Slot<1500>],
    secrets: Secrets,
    mut wait: impl FnMut(Option<Instant>) -> Result<Instant, E>,
) -> Result<(), E>
where
    E: From<fictionet_router::Error> + From<fictionet_net::Error> + From<PrefixTooLong>,
{
    let machines = Cidr::new(Address::V4([198, 51, 100, 1]), 24)?;
    let near_end = Cidr::new(Address::V4([192, 0, 2, 2]), 24)?;
    let far_end = Ipv4Address::new(192, 0, 2, 1);
    let mut now = Instant::ZERO;

    let ports = [
        Port::new(Side::Tap(tap), tap_mac, tap_secrets, &[machines])?,
        Port::new(
            Side::Tunnel(tunnel),
            HardwareAddress::Ip,
            tunnel_secrets,
            &[near_end],
        )?,
    ];
    let mut router = Router::builder(ports, slots)
        .routes([(TUNNEL, Route::new_ipv4_gateway(far_end))])
        .rule((only_tcp_from_the_tunnel, no_mail))
        .build()?;

    #[expect(clippy::large_stack_arrays, reason = "the memory of the whole network")]
    let mut memory = [MaybeUninit::uninit(); SOCKETS.memory_bytes()];
    let mut net = Net::builder_in(HardwareAddress::Ip, secrets, SOCKETS)
        .build_in(&mut memory, &mut router, now)
        .map_err(fictionet_net::Error::from)?;
    router.attach(&mut net)?;
    let mut listener = net
        .listen(80, 1, TCP, TcpOptions::new())
        .map_err(fictionet_net::Error::from)?;

    loop {
        router.poll(now);
        net.poll(now, &mut router);
        greet(&mut net, &mut listener)?;
        net.poll(now, &mut router);
        now = wait(
            [router.poll_at(now), net.poll_at(now)]
                .into_iter()
                .flatten()
                .min(),
        )?;
    }
}
