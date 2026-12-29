//! The octets of IP's arenas for a link MTU, asked at run time.

use fictionet_stack::{arena_mtu, message_arena, reassembly_arena};

/// The arenas of the largest IP datagram, 65,535 octets (RFC 791 section
/// 3.1), have their exact size.
#[test]
fn the_arenas_of_the_largest_datagram_are_exact() {
    assert_eq!(message_arena(65_535, 4), 262_240);
    assert_eq!(message_arena(65_535, 16), 1_048_960);
    assert_eq!(reassembly_arena(65_535), 295_352);
}

/// An arena whose octets do not fit a `usize` is `usize::MAX` octets, which
/// no memory has; it is never a small size.
#[test]
fn an_arena_past_a_usize_is_usize_max() {
    for mtu in [usize::MAX / 2, usize::MAX - 1, usize::MAX] {
        assert_eq!(message_arena(mtu, 4), usize::MAX, "{mtu}");
        assert_eq!(reassembly_arena(mtu), usize::MAX, "{mtu}");
    }
    assert!(message_arena(usize::MAX / 4 - 64, 4) < usize::MAX);
    assert_eq!(message_arena(usize::MAX / 4, 4), usize::MAX);
}

/// No arena is for fewer messages than a stack keeps.
#[test]
#[should_panic(expected = "4 to 16 ICMP messages")]
fn an_arena_for_three_messages_is_refused() {
    let _ = message_arena(1500, 3);
}

/// No arena is for more messages than a stack keeps.
#[test]
#[should_panic(expected = "4 to 16 ICMP messages")]
fn an_arena_for_seventeen_messages_is_refused() {
    let _ = message_arena(1500, 17);
}

/// The MTU that arenas of any size take is at most what a reassembled
/// datagram holds.
#[test]
fn arenas_of_any_size_have_an_mtu() {
    assert_eq!(arena_mtu(usize::MAX, usize::MAX), 65_535);
    assert_eq!(arena_mtu(usize::MAX, 0), 20);
    assert_eq!(arena_mtu(0, usize::MAX), 20);
}
