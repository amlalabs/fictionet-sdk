//! The fused transport paths ask IP before the link, as the layers do.
//!
//! In the joined stack a transport's unit goes to IP's `header` first,
//! and only a header IP answers `Now` goes to the link's (`Layer::header`
//! of the link refuses a family it cannot carry, `Never(LocalNetwork)`).
//! Each test drives the fused entrance and, on a second stack built the
//! same way, the layers one at a time in that order, and compares the
//! answers.

extern crate std;

use crate::tests::single::{ME6, YOU6, stack, tcp_opening, udp, udp_send};

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Sending};
use fictionet_layer_link::Medium as LinkMedium;

use crate::{HostStack, TcpIpStep, UdpIpStep};

/// What a prepare answered, as a `Sending` answers.
#[derive(Debug, PartialEq, Eq)]
enum Class {
    Now,
    Later,
    Never,
}

/// The layers' answer for the unit the transport prepares: IP's header,
/// then, for `Now`, the link's.
fn joined(stack: &mut HostStack, requested: &fictionet_layer_ip::Send) -> Class {
    match Layer::header(&mut stack.ip, requested) {
        Sending::Now(h) => match Layer::header(&mut stack.link, &h.requested) {
            Sending::Now(_) => Class::Now,
            Sending::Later => Class::Later,
            Sending::Never(_) => Class::Never,
        },
        Sending::Later => Class::Later,
        Sending::Never(_) => Class::Never,
    }
}

/// A bare IP link whose MTU (1000) is below IPv6's 1280 carries no IPv6
/// (RFC 8200 5): the link refuses the family, IP holds no IPv6 address.
fn bare_without_ipv6() -> HostStack {
    let stack = stack(LinkMedium::Ip, true, 1000, &mut crate::NoTransports);
    assert!(stack.link.ipv6_disabled());
    assert!(!stack.ip.host.holds6(ME6));
    stack
}

/// UDP: a datagram from `fd00::1`, which IP does not hold, to `fd00::2`
/// on a bare IP link without IPv6. IP answers its header first: `Later`
/// (the source is not assigned, RFC 4862 5.4). The fused path must answer
/// as the layers do, not refuse the datagram for the family before IP is
/// asked.
#[test]
fn udp_to_ipv6_on_a_link_without_ipv6_asks_ip_first() {
    let mut layers = bare_without_ipv6();
    let mut udp2 = udp();
    let now = layers.last_now();
    udp_send(&mut udp2, now, Address::v6(ME6), Address::v6(YOU6), 52);
    let unit = Layer::prepare(&mut udp2, now).expect("UDP owes the datagram");
    let want = joined(&mut layers, &unit.requested);

    let mut fused = bare_without_ipv6();
    let mut udp = udp();
    udp_send(&mut udp, now, Address::v6(ME6), Address::v6(YOU6), 52);
    let got = match fused.prepare_udp_ip(&mut udp) {
        UdpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
        UdpIpStep::Emit(_) => Class::Now,
        // A unit that did not go: UDP was told it waits (`Later`), or it
        // keeps the refusal (`Never`).
        UdpIpStep::Retry if udp.deferred_at != u64::MAX => Class::Later,
        UdpIpStep::None | UdpIpStep::Retry => Class::Never,
    };
    assert_eq!(
        got, want,
        "the fused path answers {got:?}, the layers {want:?}"
    );
}

/// TCP, the same: a SYN from `fd00::1` to `fd00::2`.
#[test]
fn tcp_to_ipv6_on_a_link_without_ipv6_asks_ip_first() {
    let mut layers = bare_without_ipv6();
    let now = layers.last_now();
    let mut tcp2 = tcp_opening(now, Address::v6(ME6), Address::v6(YOU6));
    let unit = Layer::prepare(&mut tcp2, now).expect("TCP owes the SYN");
    let want = joined(&mut layers, &unit.requested);

    let mut fused = bare_without_ipv6();
    let mut tcp = tcp_opening(now, Address::v6(ME6), Address::v6(YOU6));
    let got = match fused.prepare_tcp_ip(&mut tcp) {
        TcpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
        TcpIpStep::Emit(_) => Class::Now,
        // A segment that did not go: IP was asked to start what lets it go
        // (`Later`: IP's `want`), or TCP took the refusal (`Never`).
        TcpIpStep::Retry if fused.ip.host.want_wake != u64::MAX => Class::Later,
        TcpIpStep::None | TcpIpStep::Retry => Class::Never,
    };
    assert_eq!(
        got, want,
        "the fused path answers {got:?}, the layers {want:?}"
    );
}
