//! Capacities whose layout exists but whose memory cannot be had are answered with
//! an error and no panic by `build`, and so are the buffers of a socket by the
//! call that opens it. An allocation that cannot be made is a refusal the caller
//! can see, as Linux answers `ENOMEM` for a socket or buffer it cannot allocate.

use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::error::{BindError, BuildError, ListenError};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Builder, Net};

/// Places for TCP sockets, which have a layout and which no allocator has room
/// for.
const PAST_MEMORY: usize = usize::MAX / 256;

/// The answer of `builder` on a device of `mtu` octets.
fn built(builder: Builder, medium: Medium, mtu: usize) -> Result<(), BuildError> {
    let mut device = Loopback::new(medium).with_mtu(mtu);
    builder.build(&mut device, Instant::ZERO).map(|_| ())
}

fn builder(medium: Medium) -> Builder {
    let address = match medium {
        Medium::Ip => HardwareAddress::Ip,
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1])),
    };
    Net::builder(address, super::secrets_of(1, 1))
}

#[test]
fn an_owned_build_past_memory_answers_an_error() {
    let past = builder(Medium::Ip).tcp_capacity(PAST_MEMORY);
    assert_eq!(built(past, Medium::Ip, 1500), Err(BuildError::Allocation));
}

/// Each count at the largest `usize` and near it is refused.
#[test]
fn every_count_past_memory_is_refused() {
    for huge in [usize::MAX, usize::MAX / 2, usize::MAX / 64] {
        for (which, builder) in [
            builder(Medium::Ip).tcp_capacity(huge),
            builder(Medium::Ip).udp_capacity(huge),
            builder(Medium::Ip).tcp_resets(huge),
            builder(Medium::Ip).neighbors(huge),
        ]
        .into_iter()
        .enumerate()
        {
            let answer = built(builder, Medium::Ip, 1500);
            assert!(
                matches!(answer, Err(BuildError::Layout(_) | BuildError::Allocation)),
                "{which}: {answer:?}"
            );
        }
    }
}

/// A buffer or table of a socket at the largest `usize` and near it is
/// refused by the call that opens the socket: a size no computer has as an
/// option, a size this one has not as memory.
#[test]
fn a_socket_past_memory_is_refused() {
    let mut device = Loopback::new(Medium::Ip);
    let mut net = builder(Medium::Ip)
        .build(&mut device, Instant::ZERO)
        .unwrap();
    for huge in [usize::MAX, usize::MAX / 2, usize::MAX / 64] {
        let tcp = TcpBuffers::new();
        for buffers in [
            tcp.receive_bytes(huge),
            tcp.send_bytes(huge),
            tcp.early_runs(huge),
        ] {
            let answer = net.listen(80, 1, buffers, TcpOptions::new()).err();
            assert!(
                matches!(answer, Some(ListenError::InvalidOption | ListenError::Full)),
                "{buffers:?}: {answer:?}"
            );
        }
        let udp = UdpBuffers::new();
        for buffers in [udp.datagrams(huge), udp.bytes(huge)] {
            let answer = net.bind_udp(80, buffers, UdpOptions::new()).err();
            assert!(
                matches!(answer, Some(BindError::InvalidOption | BindError::Full)),
                "{buffers:?}: {answer:?}"
            );
        }
    }
}

/// A device the stack refuses is refused before memory is asked for: the
/// answer is `Device`, also with a capacity past memory. A device MTU past what
/// the interface's arenas take is no refusal.
#[test]
fn the_device_is_checked_before_memory_is_asked_for() {
    for (medium, mtu) in [(Medium::Ip, 67), (Medium::Ethernet, 67), (Medium::Ip, 0)] {
        let answer = built(builder(medium).tcp_capacity(PAST_MEMORY), medium, mtu);
        assert!(
            matches!(answer, Err(BuildError::Device)),
            "{mtu}: {answer:?}"
        );
    }
    for medium in [Medium::Ip, Medium::Ethernet] {
        assert_eq!(built(builder(medium), medium, usize::MAX), Ok(()));
    }
}
