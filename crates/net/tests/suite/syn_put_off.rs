//! A dial on bare IP to a peer whose path is so narrow that IPv4 sends without
//! DF, right after the host sent such datagrams to 64 other destinations: the
//! SYN goes at once, and again a second after it first went (RFC 6298 rule
//! (2.1)).

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{DfMode, UdpBuffers, UdpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{
    Net,
    phy::{Device, DeviceCapabilities, Medium},
};

use super::pair::unreachable;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(16).bytes(8192);

/// A link of bare IP that keeps what the host sends.
#[derive(Default)]
struct Wire {
    rx: Vec<Vec<u8>>,
    sent: Vec<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for Wire {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.pop()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

#[test]
fn a_syn_without_df_goes_at_once_and_again_in_time() {
    let mut wire = Wire::default();
    let mut now = Instant::ZERO;
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_capacity(1)
        .udp_capacity(2)
        .build(&mut wire, now)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    // A router reports a narrow path to 10.0.0.2, so IPv4 sends there without DF.
    let peer = Address::V4([10, 0, 0, 2]);
    let udp = net.bind_udp(8, UDP, UdpOptions::new()).unwrap();
    net.udp_mut(&udp)
        .send_to(&[7; 1000], Endpoint::new(peer, 9000))
        .unwrap();
    net.poll(now, &mut wire);
    let quote = wire.sent.pop().expect("the datagram");
    wire.rx.push(unreachable(4, 68, &quote[..28]));
    net.poll(now, &mut wire);
    // Datagrams without DF to 64 other destinations.
    let udp = net
        .bind_udp(9, UDP, UdpOptions::new().df_mode(DfMode::Dont))
        .unwrap();
    for group in 1..=64 {
        let to = Endpoint::new(Address::V4([239, 0, 0, group]), 9000);
        net.udp_mut(&udp).send_to(b"a", to).unwrap();
        net.poll(now, &mut wire);
    }
    wire.sent.clear();

    let client = net
        .connect(
            Endpoint::new(peer, 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let dialed = now.total_millis();
    let mut times = Vec::new();
    while net.tcp(&client).status().unwrap().state != State::Closed {
        net.poll(now, &mut wire);
        let syns = wire.sent.drain(..).filter(|p| p[9] == 6);
        times.extend(syns.map(|_| now.total_millis()));
        now += net
            .poll_delay(now)
            .unwrap_or(Duration::from_secs(1))
            .max(Duration::from_millis(1));
    }
    assert!(
        times.len() > 1 && times[0] == dialed && times[1] <= dialed + 1_001,
        "the SYNs went at {times:?} ms, and the connection ended by {} ms",
        now.total_millis()
    );
}
