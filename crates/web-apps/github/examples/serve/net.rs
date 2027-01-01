//! A private network for the client stream and the HTTP server.
use fictionet_core::{Address, Cidr};
use fictionet_net::{
    Net, OwnedNet, Secrets, TcpStream,
    address::HardwareAddress,
    phy::{Loopback, Medium},
    socket::{
        LocalPort,
        tcp::{TcpBuffers, TcpOptions},
    },
    time::Instant,
};
use fictionet_web::{Limits, Server, Site};

pub fn open<S: Site>() -> (OwnedNet, Loopback, TcpStream, Server<S>) {
    let mut device = Loopback::new(Medium::Ip);
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(3)
        .build(&mut device, Instant::ZERO)
        .unwrap();
    let ip = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(ip, 24).unwrap()]).unwrap();
    let buffers = TcpBuffers::new().receive_bytes(16384).send_bytes(16384);
    let listener = net.listen(80, 1, buffers, TcpOptions::new()).unwrap();
    let peer = net
        .connect((ip, 80), LocalPort::Any, buffers, TcpOptions::new())
        .unwrap();
    let server = Server::http1(listener, Limits::default());
    (net, device, peer, server)
}
