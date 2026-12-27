//! A failed IPv6 address lookup, as the user of a connection that waits for
//! none sees it.

use crate::common::{A_TO_B, Opens, made, pull};
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_layer_tcp::Ends;

/// Token 0 names no lookup, so its failure is no news to any connection: the
/// user of an IPv4 connection gets no ICMP report.
#[test]
fn a_failed_lookup_with_token_zero_reports_nothing() {
    let mut host = made(4096, 1000);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    host.connect(0, ends, 1).expect("the OPEN is taken");
    pull(&mut host, &mut [0; 1500], 1).expect("the SYN goes out");
    host.failed_v6(2, 0);
    let told = host.pull(2);
    assert!(
        matches!(told, Pulled::Nothing),
        "the user was told of a failure"
    );
}
