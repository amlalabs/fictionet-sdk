//! How many places for neighbors the limits give.

use fictionet_layer_link::nd::ROUTERS6;
use fictionet_stack::sockets::LayoutError;

use super::Limits;
use crate::socket::tcp::TcpBuffers;
use crate::socket::udp::UdpBuffers;

/// By default there is a place for each socket and for each datagram in the
/// longest queue of a socket, and 64 at least; a count that is set is taken as it
/// is, when it has a place beside those of the default routers.
#[test]
fn the_places_follow_the_sockets_unless_they_are_set() {
    let places = |limits: Limits<'_>| limits.layout().map(|l| (l.neighbors, l.link_notices));
    let of = |tcp: usize, udp: usize, datagrams| {
        let tcp = [(1, TcpBuffers::new()), (tcp - 1, TcpBuffers::new())];
        let long = UdpBuffers::new().datagrams(datagrams);
        let udp = [(1, long), (udp - 1, UdpBuffers::new())];
        places(Limits::new().tcp(&tcp).udp(&udp))
    };
    assert_eq!(places(Limits::new()), Ok((64, 144)));
    assert_eq!(of(3, 2, 64), Ok((64, 144)));
    assert_eq!(of(3, 2, 65), Ok((65, 146)));
    assert_eq!(of(62, 2, 1), Ok((64, 144)));
    assert_eq!(of(63, 2, 1), Ok((65, 146)));
    assert_eq!(of(usize::MAX, 2, 1), Err(LayoutError::Overflow));
    let many = [(1, UdpBuffers::new().datagrams(65))];
    let set = |count| places(Limits::new().udp(&many).neighbors(count));
    assert_eq!(set(5), Ok((5, 26)));
    assert_eq!(set(ROUTERS6 + 1), Ok((3, 22)));
    for few in 0..=ROUTERS6 {
        assert_eq!(set(few), Err(LayoutError::InvalidConfig), "{few}");
    }
    assert_eq!(set(usize::MAX), Err(LayoutError::Overflow));
    // Limits a layer refuses are refused before lengths that do not fit.
    let long = [(usize::MAX, TcpBuffers::new()), (1, TcpBuffers::new())];
    let long = Limits::new().tcp(&long);
    assert_eq!(places(long.neighbors(5)), Err(LayoutError::Overflow));
    assert_eq!(places(long.neighbors(0)), Err(LayoutError::InvalidConfig));
}

/// A group of no sockets has no queue, so its size asks for no place.
#[test]
fn a_group_of_no_sockets_adds_no_places() {
    let long = UdpBuffers::new().datagrams(1024);
    let bytes = |udp: &[(usize, UdpBuffers)]| Limits::new().udp(udp).memory_bytes();
    assert_eq!(bytes(&[(0, long)]), bytes(&[]));
    let one = (1, UdpBuffers::new());
    assert_eq!(bytes(&[(0, long), one]), bytes(&[one]));
    assert!(bytes(&[(1, long), one]) > bytes(&[one, one]));
}

/// Packets and messages that no memory has room for are refused before memory
/// is asked for.
#[test]
fn packets_and_messages_past_a_usize_have_no_layout() {
    let some = Limits::new();
    for limits in [
        some.packet_bytes(usize::MAX),
        some.icmp_messages(usize::MAX),
        some.icmp_messages(usize::MAX >> 9),
    ] {
        assert_eq!(limits.layout(), Err(LayoutError::Overflow), "{limits:?}");
    }
}
