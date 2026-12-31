//! A host talks to fifty others on its link, all of which answer: over one
//! UDP socket, and over a connection to each. Nothing it sends waits for a
//! neighbour to give up its place.

use fictionet_core::{Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpStream, UdpSocket};

use super::accept_wire::Wire;
use super::no_neighbour_place_free::on_link;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(1024).send_bytes(1024);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(OTHERS as usize).bytes(2048);

/// The hosts beside the first.
const OTHERS: u8 = 50;
/// How long after a send every host has what was sent to it.
const SOON: i64 = 200;
/// When every host has opened its connection.
const STARTED: i64 = 5600;

struct Host {
    net: OwnedNet,
    wire: Wire,
}

/// Hosts on one link, the first at place 0. Host `n` has the address that ends
/// in `n + 1`, and so has its hardware address.
struct Lan(Vec<Host>);

impl Lan {
    /// The hosts at 5 s, when their IPv6 addresses are theirs.
    fn new(v6: bool) -> Self {
        let mut lan = Self((1..=1 + OTHERS).map(|last| host(v6, last)).collect());
        for ms in (0..5000).step_by(10) {
            lan.poll(ms);
        }
        lan
    }

    /// Polls every host at `ms` until no frame is on the link.
    fn poll(&mut self, ms: i64) {
        let now = Instant::from_millis(ms);
        loop {
            let mut sent = Vec::new();
            for (from, host) in self.0.iter_mut().enumerate() {
                host.net.poll(now, &mut host.wire);
                sent.extend(host.wire.tx.drain(..).map(|frame| (from, frame)));
            }
            if sent.is_empty() {
                return;
            }
            for (from, frame) in sent {
                let group = frame[0] & 1 == 1;
                for (to, host) in self.0.iter_mut().enumerate() {
                    if to != from && (group || usize::from(frame[5]) == to + 1) {
                        host.wire.rx.push(frame.clone());
                    }
                }
            }
        }
    }
}

fn host(v6: bool, last: u8) -> Host {
    let mut wire = Wire::new(Medium::Ethernet);
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(hardware, super::secrets_of(last.into(), last))
        .tcp_capacity(usize::from(OTHERS))
        .udp_capacity(1)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    let prefix = if v6 { 64 } else { 24 };
    net.set_ip_addrs(&[Cidr::new(on_link(v6, last), prefix).unwrap()])
        .unwrap();
    Host { net, wire }
}

/// One socket sends every host a datagram each 100 ms.
fn datagrams(v6: bool) {
    let mut lan = Lan::new(v6);
    let bind = |host: &mut Host| host.net.bind_udp(9000, UDP, UdpOptions::new()).unwrap();
    let sockets: Vec<UdpSocket> = lan.0.iter_mut().map(bind).collect();
    for start in (5000..8000).step_by(100) {
        for last in 2..=1 + OTHERS {
            let to = Endpoint::new(on_link(v6, last), 9000);
            let sent = lan.0[0].net.udp_mut(&sockets[0]).send_to(b"round", to);
            assert_eq!(sent, Ok(()), "to {last} at {start} ms");
        }
        for ms in (start..start + 100).step_by(10) {
            lan.poll(ms);
        }
        for (host, socket) in lan.0.iter_mut().zip(&sockets).skip(1) {
            let got = host
                .net
                .udp_mut(socket)
                .recv_from_with(|data, _| data.to_vec());
            assert_eq!(got, Ok(b"round".to_vec()), "sent at {start} ms");
        }
    }
}

/// Every host opens a connection to the first, one each 10 ms; the first then
/// sends an octet on each of them every [`SOON`].
fn connections(v6: bool) {
    let mut lan = Lan::new(v6);
    let listen = |_| lan.0[0].net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let mut listeners: Vec<_> = (0..OTHERS).map(listen).collect();
    let server = Endpoint::new(on_link(v6, 1), 80);
    let mut clients: Vec<TcpStream> = Vec::new();
    for ms in (5000..STARTED).step_by(10) {
        if let Some(host) = lan.0.get_mut(clients.len() + 1) {
            clients.push(
                host.net
                    .connect(server, 5000, TCP, TcpOptions::new())
                    .unwrap(),
            );
        }
        lan.poll(ms);
    }
    let accept = |listener| lan.0[0].net.accept(listener).unwrap();
    let streams: Vec<TcpStream> = listeners.iter_mut().filter_map(accept).collect();
    assert_eq!(streams.len(), usize::from(OTHERS), "connections up");
    for start in (STARTED..8000).step_by(SOON as usize) {
        for stream in &streams {
            assert_eq!(lan.0[0].net.tcp_mut(stream).send(b"x"), Ok(1));
        }
        for ms in (start..start + SOON).step_by(10) {
            lan.poll(ms);
        }
        for (host, stream) in lan.0.iter_mut().skip(1).zip(&clients) {
            let got = host.net.tcp_mut(stream).recv(&mut [0; 8]);
            assert_eq!(got, Ok(1), "sent at {start} ms");
        }
    }
}

#[test]
fn one_socket_sends_to_fifty_hosts_over_ipv4() {
    datagrams(false);
}

#[test]
fn one_socket_sends_to_fifty_hosts_over_ipv6() {
    datagrams(true);
}

#[test]
fn fifty_connections_come_up_and_carry_data_over_ipv4() {
    connections(false);
}

#[test]
fn fifty_connections_come_up_and_carry_data_over_ipv6() {
    connections(true);
}
