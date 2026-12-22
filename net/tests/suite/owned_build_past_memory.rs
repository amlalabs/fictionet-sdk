//! Owned `build` on limits whose layout exists but whose memory cannot be
//! had answers with an error and does not panic. `Builder::build` answers
//! a `Result` and allocates its memory at the build; an allocation it cannot
//! make is a refusal the caller can see, as Linux answers `ENOMEM` for a
//! socket or buffer it cannot allocate.

use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress};
use fictionet_net::{Error, Limits, Net};

/// `usize::MAX / 2` TCP rows of no octets: `Limits::layout` accepts them,
/// and no allocator gives that many rows: the arenas are refused.
#[test]
fn an_owned_build_past_memory_answers_an_error() {
    let mut limits = Limits::new().tcp(usize::MAX / 2, 0, 0);
    limits.tcp.early_runs = 0;
    limits.tcp.runs = 0;
    assert!(
        limits.layout().is_ok(),
        "the limits have a layout: {:?}",
        limits.layout()
    );
    let mut device = Loopback::new(Medium::Ip);
    let built = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(limits)
        .build(&mut device, Instant::ZERO);
    assert!(
        matches!(built, Err(Error::ArenasRefused)),
        "the build did not answer ArenasRefused"
    );
}

/// The answer of `build` with `limits` on a device of `mtu` octets.
fn built(limits: Limits, medium: Medium, mtu: usize) -> Result<(), Error> {
    let mut device = Loopback::new(medium).with_mtu(mtu);
    let address = match medium {
        Medium::Ip => HardwareAddress::Ip,
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1])),
    };
    Net::builder(super::net_config_of(address, 1, 1))
        .limits(limits)
        .build(&mut device, Instant::ZERO)
        .map(|_| ())
}

/// Each count and size at the largest `usize` and near it is refused.
#[test]
fn every_limit_past_memory_is_refused() {
    let base = Limits::new().tcp(1, 2048, 2048).udp(1, 4, 2048);
    for huge in [usize::MAX, usize::MAX / 2, usize::MAX / 64] {
        let mut cases = vec![
            base.tcp(huge, 2048, 2048),
            base.tcp(1, huge, 2048),
            base.tcp(1, 2048, huge),
            base.udp(huge, 4, 2048),
            base.udp(1, huge, 2048),
            base.udp(1, 4, huge),
        ];
        for set in [
            |l: &mut Limits, n| l.tcp.runs = n,
            |l: &mut Limits, n| l.tcp.early_runs = n,
            |l: &mut Limits, n| l.tcp.resets = n,
        ] {
            let mut limits = base;
            set(&mut limits, huge);
            cases.push(limits);
        }
        for limits in cases {
            let answer = built(limits, Medium::Ip, 1500);
            assert!(
                matches!(answer, Err(Error::Layout(_) | Error::ArenasRefused)),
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
    let mut past = Limits::new().tcp(usize::MAX / 2, 0, 0);
    past.tcp.early_runs = 0;
    past.tcp.runs = 0;
    for (medium, mtu) in [(Medium::Ip, 67), (Medium::Ethernet, 67), (Medium::Ip, 0)] {
        let answer = built(past, medium, mtu);
        assert!(matches!(answer, Err(Error::Device)), "{mtu}: {answer:?}");
    }
    for medium in [Medium::Ip, Medium::Ethernet] {
        let small = Limits::new().tcp(1, 2048, 2048);
        assert_eq!(built(small, medium, usize::MAX), Ok(()));
    }
}
