//! A moment of the program's clock: its units, its last moment, and a wait added.

use core::time::Duration;

use fictionet_core::Time;

#[test]
fn a_part_of_a_unit_rounds_down_in_a_moment_and_up_in_a_wait() {
    assert_eq!(Time::from_micros(1_999).as_millis(), 1);
    assert_eq!(Time::micros_of(Duration::from_nanos(1_001)), 2);
    assert_eq!(
        Time::from_micros(5) + Duration::from_nanos(1),
        Time::from_micros(6)
    );
    assert_eq!(Time::from_micros(5) + Duration::ZERO, Time::from_micros(5));
}

#[test]
fn whole_milliseconds_come_back_as_they_went_in() {
    for ms in [0, 1, 999, 1_000, u64::MAX / 1000] {
        assert_eq!(Time::from_millis(ms).as_millis(), ms);
    }
}

#[test]
fn past_the_last_moment_is_the_last_moment() {
    assert_eq!(Time::from_millis(u64::MAX / 1000 + 1), Time::LAST);
    assert_eq!(Time::from_millis(u64::MAX), Time::LAST);
    assert_eq!(Time::LAST + Duration::from_nanos(1), Time::LAST);
    assert_eq!(Time::ZERO + Duration::MAX, Time::LAST);
    assert_eq!(Time::micros_of(Duration::MAX), u64::MAX);
}

/// What the models of `Duration` in the proofs say of it.
#[test]
fn a_span_is_whole_seconds_and_the_nanoseconds_left() {
    let parts = |span: Duration| (span.as_secs(), span.subsec_nanos());
    assert_eq!(parts(Duration::ZERO), (0, 0));
    assert_eq!(parts(Duration::from_nanos(999)), (0, 999));
    assert_eq!(parts(Duration::MAX), (u64::MAX, 999_999_999));
    for n in [0, 1, 999, 1_000, 999_999, 1_000_000, u64::MAX] {
        let of_micros = (n / 1_000_000, (n % 1_000_000) as u32 * 1_000);
        assert_eq!(parts(Duration::from_micros(n)), of_micros);
        let of_millis = (n / 1_000, (n % 1_000) as u32 * 1_000_000);
        assert_eq!(parts(Duration::from_millis(n)), of_millis);
    }
}
