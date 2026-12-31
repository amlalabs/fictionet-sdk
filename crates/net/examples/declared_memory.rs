//! A network without a heap: its memory is an array of the program,
//! as large as a constant says. The device is a fixed ring of frames.
//!
//! The second command builds `fictionet-net` without its `alloc` feature.
//!
//! ```sh
//! cargo run -p fictionet-net --example declared_memory
//! cargo run -p fictionet-net --example declared_memory --no-default-features
//! ```

use core::mem::MaybeUninit;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{FixedLoopback, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Error, Limits, Net, Secrets};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(2).bytes(1500);

/// The most this program ever uses: two UDP sockets, each queuing 2
/// datagrams in 1500 bytes. A queue holds at least 1452 bytes. The network
/// talks to at most 8 hosts on its link at a time, and keeps at most 4 answers
/// to pings that can't be sent yet.
const MAX: Limits<'_> = Limits::new().udp(&[(2, UDP)]).neighbors(8).icmp_messages(4);

fn main() -> Result<(), Error> {
    // 4 frames of 1500 bytes.
    let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
    // Fixed so the output repeats. A real program reads each of these from
    // its platform's secure random source.
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [5; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [3; 32],
        duplicate_address_nonces: [4; 32],
    };

    // On the stack here. It is an ordinary array of bytes, so it can be in a
    // `static` as well.
    #[expect(
        clippy::large_stack_arrays,
        reason = "a computer's stack has room for it"
    )]
    let mut memory = [MaybeUninit::uninit(); MAX.memory_bytes()];
    // These could be other limits, chosen while the program runs, as long as
    // they need no more memory than there is.
    let mut net = Net::builder_in(HardwareAddress::Ip, secrets, MAX).build_in(
        &mut memory,
        &mut device,
        Instant::ZERO,
    )?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;

    let receiver = net.bind_udp(9, UDP, UdpOptions::new())?;
    let sender = net.bind_udp(1000, UDP, UdpOptions::new())?;
    let message = b"no heap";
    let to = Endpoint::new(address, 9);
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
    println!("the network takes {} bytes", MAX.memory_bytes());
    Ok(())
}
