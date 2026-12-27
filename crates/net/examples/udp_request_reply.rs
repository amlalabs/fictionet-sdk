//! A UDP request and its reply, on one network over a loopback device. The
//! server answers with the request in capitals.
//!
//! ```sh
//! cargo run -p fictionet-net --example udp_request_reply
//! ```

use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
use fictionet_net::LinkSources;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Config, Error, Net};

fn main() -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed so the output repeats. A real program reads each of these from
    // its platform's secure random source.
    let config = Config::new(
        HardwareAddress::Ip,
        IsnKey::new([1; 32]),
        PortSource::new([2; 32]),
        LinkSources {
            nd: NdSource::new([3; 32]),
            dad: DadSource::new([4; 32]),
        },
        Ipv4IdKey::new([6; 32]),
    )
    .udp_ports(UdpPortSource::new([5; 32]));
    // Two UDP sockets, each queuing 4 datagrams in 2048 bytes.
    let mut net = Net::builder(config)
        .udp(2, 4, 2048)
        .build(&mut device, Instant::ZERO)?;
    let address = IpAddress::v4(10, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(address, 24)?])?;

    let server = net.bind_udp(7000)?;
    let client = net.bind_udp(0)?; // Port 0: any free port.

    // Write the request into the socket's send queue.
    let request = b"ping";
    let to = IpEndpoint::new(address, 7000);
    net.udp_mut(&client)
        .send_to_with(request.len(), to, |room| {
            room.copy_from_slice(request);
            Some(())
        })?;
    net.poll(Instant::ZERO, &mut device); // The request goes out.
    net.poll(Instant::ZERO, &mut device); // The loopback hands it back.

    // Server: read the request where it lies, then write the reply.
    let mut reply = [0; 64];
    let (len, from) = net.udp_mut(&server).recv_from_with(|data, from| {
        let len = data.len().min(reply.len());
        reply[..len].copy_from_slice(&data[..len]);
        reply[..len].make_ascii_uppercase();
        println!("server got {:?} from {from}", String::from_utf8_lossy(data));
        (len, from)
    })?;
    net.udp_mut(&server).send_to_with(len, from, |room| {
        room.copy_from_slice(&reply[..len]);
        Some(())
    })?;
    net.poll(Instant::ZERO, &mut device);
    net.poll(Instant::ZERO, &mut device);

    // Client: read the reply.
    net.udp_mut(&client).recv_from_with(|data, from| {
        println!("client got {:?} from {from}", String::from_utf8_lossy(data));
        assert_eq!(data, b"PING");
    })?;
    Ok(())
}
