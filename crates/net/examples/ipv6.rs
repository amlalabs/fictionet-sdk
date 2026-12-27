//! TCP over IPv6: one line from a client to a server, on one network over a
//! loopback device. The calls are the same as for IPv4; only the addresses
//! differ.
//!
//! ```sh
//! cargo run -p fictionet-net --example ipv6
//! ```

use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource};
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
    );
    let mut net = Net::builder(config)
        .tcp(3, 4096, 4096)
        .build(&mut device, Instant::ZERO)?;
    // A unique local address (RFC 4193).
    let address = IpAddress::v6(0xfd00, 0, 0, 0, 0, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(address, 64)?])?;

    let mut listener = net.listen(80)?;
    let client = net.connect(IpEndpoint::new(address, 80), 0)?;
    let (mut server, mut sent) = (None, false);
    for ms in 0..1000 {
        net.poll(Instant::from_millis(ms), &mut device);
        if server.is_none() {
            server = net.accept(&mut listener)?;
        }
        if !sent && net.tcp(&client).status()?.may_send {
            net.tcp_mut(&client).send_with(|out| {
                let line = b"hello over IPv6";
                out[..line.len()].copy_from_slice(line);
                (line.len(), ())
            })?;
            sent = true;
        }
        let Some(stream) = &server else { continue };
        let status = net.tcp(stream).status()?;
        let Some(remote) = status.remote.map(IpEndpoint::from) else {
            continue;
        };
        if status.can_recv {
            net.tcp_mut(stream).recv_with(|data| {
                let text = String::from_utf8_lossy(data);
                println!("server got {text:?} from [{}]:{}", remote.addr, remote.port);
                (data.len(), ())
            })?;
            return Ok(());
        }
    }
    panic!("nothing arrived");
}
