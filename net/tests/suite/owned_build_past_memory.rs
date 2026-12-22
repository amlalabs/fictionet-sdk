//! Owned `build` on limits whose layout exists but whose memory cannot be
//! had answers with an error and does not panic. `Builder::build` answers
//! a `Result` and allocates its memory at the build; an allocation it cannot
//! make is a refusal the caller can see, as Linux answers `ENOMEM` for a
//! socket or buffer it cannot allocate.

use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::HardwareAddress;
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
