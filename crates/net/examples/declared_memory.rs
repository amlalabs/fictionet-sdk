//! A network on memory declared at compile time: the network and its device
//! use no heap. The device is a fixed ring of frames, and the sockets'
//! buffers are sized by a constant.
//!
//! The second command builds `fictionet-net` without its `alloc` feature.
//!
//! ```sh
//! cargo run -p fictionet-net --example declared_memory
//! cargo run -p fictionet-net --example declared_memory --no-default-features
//! ```

use fictionet_net::iface::{
    DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource, UdpPortSource,
};
use fictionet_net::phy::{FixedLoopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Config, Error, Limits, Net, net_storage};

/// The most this program ever uses: two UDP sockets, each queuing 2
/// datagrams in 1500 bytes. A queue holds at least 1452 bytes.
const MAX: Limits = Limits::new().udp(2, 2, 1500);
// Declares `ram::Buffers` and `ram::Rows`, sized for `MAX`.
net_storage!(ram, MAX);

fn main() -> Result<(), Error> {
    // 4 frames of 1500 bytes.
    let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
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

    // All on the stack here. `Buffers` borrows nothing, so it can also be
    // placed wherever the program keeps its memory.
    let mut buffers = ram::Buffers::new();
    let mut rows = ram::Rows::new();
    let mut net = Net::builder(config).limits(MAX).build_in(
        rows.storage(&mut buffers),
        &mut device,
        Instant::ZERO,
    )?;
    let address = IpAddress::v4(10, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(address, 24)?])?;

    let receiver = net.bind_udp(9)?;
    let sender = net.bind_udp(1000)?;
    let message = b"no heap";
    let to = IpEndpoint::new(address, 9);
    net.udp_mut(&sender)
        .send_to_with(message.len(), to, |room| {
            room.copy_from_slice(message);
            Some(())
        })?;
    net.poll(Instant::ZERO, &mut device);
    net.poll(Instant::ZERO, &mut device);
    net.udp_mut(&receiver).recv_from_with(|data, from| {
        println!("got {:?} from {from}", core::str::from_utf8(data));
        assert_eq!(data, message);
    })?;
    println!("arenas: {:?}", ram::LAYOUT);
    Ok(())
}
