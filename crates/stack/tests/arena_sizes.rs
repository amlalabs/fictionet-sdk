//! The octets of IP's arenas for a link MTU, asked at run time.

use fictionet_stack::{message_arena, reassembly_arena};

/// The arenas of the largest IP datagram, 65,535 octets (RFC 791 section
/// 3.1), have their exact size.
#[test]
fn the_arenas_of_the_largest_datagram_are_exact() {
    assert_eq!(message_arena(65_535, 8), 267_360);
    assert_eq!(message_arena(65_535, 20), 1_054_080);
    assert_eq!(reassembly_arena(65_535), 369_190);
}

/// An arena whose octets do not fit a `usize` is `usize::MAX` octets, which
/// no memory has; it is never a small size.
#[test]
fn an_arena_past_a_usize_is_usize_max() {
    for mtu in [usize::MAX / 2, usize::MAX - 1, usize::MAX] {
        assert_eq!(message_arena(mtu, 8), usize::MAX, "{mtu}");
        assert_eq!(reassembly_arena(mtu), usize::MAX, "{mtu}");
    }
    assert!(message_arena(usize::MAX / 4 - 2048, 8) < usize::MAX);
    assert_eq!(message_arena(usize::MAX / 4, 8), usize::MAX);
}
