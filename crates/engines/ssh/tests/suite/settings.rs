//! What the settings do at their ends.

use crate::support::*;

/// RFC 4252 section 4: "The server SHOULD have a timeout for authentication".
/// One that the clock cannot reach ends at the last moment it can name.
#[test]
fn a_login_deadline_past_the_end_of_the_clock_is_its_last_moment() {
    let last = Time(u64::MAX);
    for (start, timeout) in [
        (0, u64::MAX),
        (0, u64::MAX / 1000 + 1),
        (1000, u64::MAX / 1000),
        (u64::MAX - 1, 600_000),
    ] {
        let mut s = server();
        s.settings.auth_timeout = timeout;
        let mut e = s.open(Time(start));
        assert_eq!(e.wake(), Some(last), "opened at {start} with {timeout}");
        assert!(!e.step(Time(u64::MAX - 1)));
        assert!(e.step(last));
        assert!(e.is_closed());
    }
}
