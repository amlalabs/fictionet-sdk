//! A caller that sleeps for `poll_delay` while a neighbour does not answer
//! sleeps until the link's next try or the connection's own timer, whatever
//! number of TCP rows the host has.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Net;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::Device as _;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};

use super::support::fixed_pipe::FixedPipe;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);

/// How often a host of `rows` TCP rows is polled in the 130 s after it
/// connects to `remote`, which never answers, when the caller follows
/// `poll_delay`; a delay of zero costs it 50 microseconds.
fn polls_of_a_connect(remote: Address, rows: usize) -> u32 {
    let (mut device, mut far_end) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    let mut net = Net::builder(hardware, super::secrets_of(1, 5))
        .tcp_capacity(rows)
        .build(&mut device, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
        Cidr::new(
            Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1)),
            64,
        )
        .unwrap(),
    ])
    .unwrap();
    let mut now = Instant::ZERO;
    // Duplicate address detection ends before the connect.
    let start = Instant::from_secs(5);
    let end = Instant::from_secs(135);
    let mut polls = 0;
    let mut stream = None;
    while now < end {
        if now >= start && stream.is_none() {
            stream = Some(
                net.connect(
                    Endpoint::new(remote, 7),
                    LocalPort::Any,
                    TCP,
                    TcpOptions::new(),
                )
                .unwrap(),
            );
        }
        net.poll(now, &mut device);
        while far_end.receive(now).is_some() {}
        polls += u32::from(stream.is_some());
        let delay = net.poll_delay(now).unwrap_or(Duration::from_secs(130));
        let then = now + delay.max(Duration::from_micros(50));
        now = if stream.is_none() {
            then.min(start)
        } else {
            then
        };
    }
    polls
}

#[test]
fn a_silent_neighbour_does_not_make_the_caller_poll_over_and_over() {
    for remote in [
        Address::V4([10, 0, 0, 2]),
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
    ] {
        let one = polls_of_a_connect(remote, 1);
        assert!(one < 100, "{one} polls in 130 s, to {remote}");
        assert_eq!(one, polls_of_a_connect(remote, 2), "to {remote}");
    }
}
