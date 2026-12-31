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

fn with(set: fn(&mut Settings)) -> Server {
    let mut s = server();
    set(&mut s.settings);
    s
}

#[test]
fn a_zero_that_leaves_a_server_of_no_use_is_refused() {
    let zeros: [fn(&mut Settings); 3] = [
        // The connection would end as it opens.
        |s| s.auth_timeout = 0,
        // The client could never send data, whatever window it is granted.
        |s| s.receive_max_packet = 0,
        // The program could never send a global request.
        |s| s.global_limit = 0,
    ];
    for (at, zero) in zeros.into_iter().enumerate() {
        let s = with(zero);
        let opened = Ssh::new(Time(0), s.settings, s.world, s.accounts);
        assert!(opened.is_none(), "zero {at}");
    }
}

#[test]
fn with_no_failures_allowed_the_first_ends_the_connection() {
    let none = || with(|s| s.max_failures = 0).auth_started();
    let mut e = none();
    failure(
        &auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None),
        false,
    );
    assert!(e.is_closed());
    let mut e = none();
    let out = auth(&mut e, b"alice", b"ssh-connection", password());
    assert!(matches!(out[..], [Msg::UserauthSuccess]));
}

/// The data that arrives when the client sends "x" on channel `id`.
fn data(e: &mut Engine, id: u32) -> Vec<u8> {
    process(
        e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"x"),
        },
    );
    let _ = e.take_above(e.now(), Command::Read { id, bytes: 1 });
    let arrived = notices(e).into_iter().filter_map(|n| match n {
        Notice::Data { bytes, .. } => Some(bytes.as_ref().to_vec()),
        _ => None,
    });
    arrived.flatten().collect()
}

/// RFC 4254 section 5.2: the window is what the client may send.
#[test]
fn with_no_first_window_data_waits_for_a_grant() {
    let mut e = with(|s| s.receive_window = 0).connected();
    let id = channel(&mut e, 7, 64, 32);
    assert!(data(&mut e, id).is_empty());
    accepted(&mut e, Command::GrantWindow { id, bytes: 1 });
    assert_eq!(data(&mut e, id), b"x");
}

/// RFC 4254 section 5.4: a request that is not carried out is answered with
/// CHANNEL_FAILURE.
#[test]
fn with_no_channel_requests_allowed_channels_still_carry_data() {
    let mut e = with(|s| s.request_limit = 0).connected();
    let id = channel(&mut e, 7, 64, 32);
    let command = b(b"ls");
    request(&mut e, id, true, ChanReq::Exec { command });
    assert!(matches!(
        messages(&mut e)[..],
        [Msg::ChannelFailure { recipient: 7 }]
    ));
    assert_eq!(data(&mut e, id), b"x");
}
