//! Owned `build` on limits whose layout exists but whose memory cannot be
//! had answers with an error and does not panic. `Builder::build` answers
//! a `Result` and allocates its memory at the build; an allocation it cannot
//! make is a refusal the caller can see, as Linux answers `ENOMEM` for a
//! socket or buffer it cannot allocate.

use fictionet_net::error::BuildError;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress};
use fictionet_net::{Limits, Net};

/// TCP rows of no octets, which have a layout and which no allocator has
/// room for.
const PAST_MEMORY: Limits = Limits::new()
    .tcp_sockets(usize::MAX / 8)
    .tcp_receive_bytes(0)
    .tcp_send_bytes(0)
    .tcp_early_runs(0);

#[test]
fn an_owned_build_past_memory_answers_an_error() {
    let limits = PAST_MEMORY;
    assert!(
        limits.layout().is_ok(),
        "the limits have a layout: {:?}",
        limits.layout()
    );
    let mut device = Loopback::new(Medium::Ip);
    let built = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1), limits)
        .build(&mut device, Instant::ZERO);
    assert!(
        matches!(built, Err(BuildError::ArenasRefused)),
        "the build did not answer ArenasRefused"
    );
}

/// The answer of `build` with `limits` on a device of `mtu` octets.
fn built(limits: Limits, medium: Medium, mtu: usize) -> Result<(), BuildError> {
    let mut device = Loopback::new(medium).with_mtu(mtu);
    let address = match medium {
        Medium::Ip => HardwareAddress::Ip,
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1])),
    };
    Net::builder(address, super::secrets_of(1, 1), limits)
        .build(&mut device, Instant::ZERO)
        .map(|_| ())
}

/// Each count and size at the largest `usize` and near it is refused.
#[test]
fn every_limit_past_memory_is_refused() {
    let base = Limits::new()
        .tcp_sockets(1)
        .tcp_receive_bytes(2048)
        .tcp_send_bytes(2048)
        .udp_sockets(1)
        .udp_datagrams(4)
        .udp_queue_bytes(2048);
    for huge in [usize::MAX, usize::MAX / 2, usize::MAX / 64] {
        for limits in [
            base.tcp_sockets(huge),
            base.tcp_receive_bytes(huge),
            base.tcp_send_bytes(huge),
            base.tcp_early_runs(huge),
            base.tcp_resets(huge),
            base.udp_sockets(huge),
            base.udp_datagrams(huge),
            base.udp_queue_bytes(huge),
        ] {
            let answer = built(limits, Medium::Ip, 1500);
            assert!(
                matches!(
                    answer,
                    Err(BuildError::Layout(_) | BuildError::ArenasRefused)
                ),
                "{limits:?}: {answer:?}"
            );
        }
    }
}

/// A device the stack refuses is refused before memory is asked for: the
/// answer is `Device`, also with limits past memory. A device MTU past what
/// the interface's arenas take is no refusal.
#[test]
fn the_device_is_checked_before_memory_is_asked_for() {
    for (medium, mtu) in [(Medium::Ip, 67), (Medium::Ethernet, 67), (Medium::Ip, 0)] {
        let answer = built(PAST_MEMORY, medium, mtu);
        assert!(
            matches!(answer, Err(BuildError::Device)),
            "{mtu}: {answer:?}"
        );
    }
    for medium in [Medium::Ip, Medium::Ethernet] {
        let small = Limits::new()
            .tcp_sockets(1)
            .tcp_receive_bytes(2048)
            .tcp_send_bytes(2048);
        assert_eq!(built(small, medium, usize::MAX), Ok(()));
    }
}
