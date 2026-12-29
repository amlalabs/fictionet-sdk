//! How many places for neighbors the limits give.

use fictionet_layer_link::nd::ROUTERS6;
use fictionet_stack::sockets::LayoutError;

use super::Limits;

/// By default there is a place for each socket and for each datagram in one
/// socket's queue, and 64 at least; a count that is set is taken as it is, when
/// it has a place beside those of the default routers.
#[test]
fn the_places_follow_the_sockets_unless_they_are_set() {
    let places = |limits: Limits| limits.layout().map(|l| (l.neighbors, l.link_notices));
    let some = Limits::new().tcp_sockets(3).udp_sockets(2);
    assert_eq!(places(Limits::new()), Ok((64, 144)));
    assert_eq!(places(some.udp_datagrams(64)), Ok((64, 144)));
    assert_eq!(places(some.udp_datagrams(65)), Ok((65, 146)));
    assert_eq!(places(some.tcp_sockets(62)), Ok((64, 144)));
    assert_eq!(places(some.tcp_sockets(63)), Ok((65, 146)));
    assert_eq!(places(some.udp_datagrams(65).neighbors(5)), Ok((5, 26)));
    assert_eq!(places(some.neighbors(ROUTERS6 + 1)), Ok((3, 22)));
    for few in 0..=ROUTERS6 {
        let refused = Err(LayoutError::InvalidConfig);
        assert_eq!(places(some.neighbors(few)), refused, "{few}");
    }
    // Limits a layer refuses are refused before lengths that do not fit.
    let long = some.udp_sockets(usize::MAX);
    assert_eq!(places(long.neighbors(5)), Err(LayoutError::Overflow));
    assert_eq!(places(long.neighbors(0)), Err(LayoutError::InvalidConfig));
    assert_eq!(
        places(some.neighbors(usize::MAX)),
        Err(LayoutError::Overflow)
    );
}

/// Packets and messages that no memory has room for are refused before memory
/// is asked for.
#[test]
fn packets_and_messages_past_a_usize_have_no_layout() {
    let some = Limits::new();
    for limits in [
        some.packet_bytes(usize::MAX),
        some.icmp_messages(usize::MAX),
        some.packet_bytes(1 << 20).icmp_messages(usize::MAX >> 20),
    ] {
        assert_eq!(limits.layout(), Err(LayoutError::Overflow), "{limits:?}");
    }
}
