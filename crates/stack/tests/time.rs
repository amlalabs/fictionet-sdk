//! The constructors of `Instant` and `Duration` at the ends of their range:
//! a count the type cannot hold gives the nearest value it holds.

use fictionet_stack::time::{Duration, Instant};

#[test]
fn duration_from_millis_stops_at_the_longest_span() {
    let last = Duration::from_millis(18_446_744_073_709_551);
    assert_eq!(last.total_micros(), 18_446_744_073_709_551_000);
    assert_eq!(
        Duration::from_millis(18_446_744_073_709_552).total_micros(),
        u64::MAX
    );
    assert_eq!(Duration::from_millis(u64::MAX).total_micros(), u64::MAX);
}

#[test]
fn duration_from_secs_stops_at_the_longest_span() {
    let last = Duration::from_secs(18_446_744_073_709);
    assert_eq!(last.total_micros(), 18_446_744_073_709_000_000);
    assert_eq!(
        Duration::from_secs(18_446_744_073_710).total_micros(),
        u64::MAX
    );
    assert_eq!(Duration::from_secs(u64::MAX).total_micros(), u64::MAX);
}

#[test]
fn instant_from_millis_stops_at_the_last_moment() {
    let last = Instant::from_millis(9_223_372_036_854_775);
    assert_eq!(last.total_micros(), 9_223_372_036_854_775_000);
    assert_eq!(
        Instant::from_millis(9_223_372_036_854_776).total_micros(),
        i64::MAX
    );
    assert_eq!(Instant::from_millis(i64::MAX).total_micros(), i64::MAX);
}

#[test]
fn instant_from_millis_stops_at_the_first_moment() {
    let first = Instant::from_millis(-9_223_372_036_854_775);
    assert_eq!(first.total_micros(), -9_223_372_036_854_775_000);
    assert_eq!(
        Instant::from_millis(-9_223_372_036_854_776).total_micros(),
        i64::MIN
    );
    assert_eq!(Instant::from_millis(i64::MIN).total_micros(), i64::MIN);
}

#[test]
fn instant_from_secs_stops_at_the_last_moment() {
    let last = Instant::from_secs(9_223_372_036_854);
    assert_eq!(last.total_micros(), 9_223_372_036_854_000_000);
    assert_eq!(
        Instant::from_secs(9_223_372_036_855).total_micros(),
        i64::MAX
    );
    assert_eq!(Instant::from_secs(i64::MAX).total_micros(), i64::MAX);
}

#[test]
fn instant_from_secs_stops_at_the_first_moment() {
    let first = Instant::from_secs(-9_223_372_036_854);
    assert_eq!(first.total_micros(), -9_223_372_036_854_000_000);
    assert_eq!(
        Instant::from_secs(-9_223_372_036_855).total_micros(),
        i64::MIN
    );
    assert_eq!(Instant::from_secs(i64::MIN).total_micros(), i64::MIN);
}
