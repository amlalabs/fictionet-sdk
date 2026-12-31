// The hidden first line of the examples in the documentation includes this
// file: a network to try one call on.

const ADDRESS: fictionet_core::Address = fictionet_core::Address::V4([10, 0, 0, 1]);

/// The secrets of a network, fixed, so that the examples repeat.
fn secrets() -> Result<fictionet_net::Secrets, fictionet_net::Error> {
    Ok(fictionet_net::Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    })
}

/// A network at `ADDRESS` on a loopback device.
fn network() -> Result<(fictionet_net::OwnedNet, fictionet_net::phy::Loopback), fictionet_net::Error> {
    let mut device = fictionet_net::phy::Loopback::new(fictionet_net::phy::Medium::Ip);
    let mut net = fictionet_net::Net::builder(fictionet_net::address::HardwareAddress::Ip, secrets()?)
        .build(&mut device, fictionet_net::time::Instant::ZERO)?;
    net.set_ip_addrs(&[fictionet_core::Cidr::new(ADDRESS, 24)?])?;
    Ok((net, device))
}

/// The same network with an open connection: the client's end, and the server's.
fn connection() -> Result<
    (fictionet_net::OwnedNet, fictionet_net::phy::Loopback, fictionet_net::TcpStream, fictionet_net::TcpStream),
    Box<dyn std::error::Error>,
> {
    let (mut net, mut device) = network()?;
    let (buffers, options) = (fictionet_net::socket::tcp::TcpBuffers::new(), fictionet_net::socket::tcp::TcpOptions::new());
    let mut listener = net.listen(80, 1, buffers, options)?;
    let client = net.connect((ADDRESS, 80), fictionet_net::socket::LocalPort::Any, buffers, options)?;
    for ms in 0..5 {
        net.poll(fictionet_net::time::Instant::from_millis(ms), &mut device);
    }
    let server = net.accept(&mut listener)?.ok_or("no connection")?;
    Ok((net, device, client, server))
}
