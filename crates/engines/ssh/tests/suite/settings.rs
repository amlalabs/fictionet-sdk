//! What the settings do at 0, where they may be.

use crate::support::*;

fn with(set: fn(ServerBuilder) -> ServerBuilder) -> Setup {
    let mut s = server();
    s.set = set;
    s
}

#[test]
fn with_no_failures_allowed_the_first_ends_the_connection() {
    let none = || with(|s| s.failed_logins(0)).auth_started();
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
    let mut e = with(|s| s.window_bytes(0)).connected();
    let id = channel(&mut e, 7, 64, 32);
    assert!(data(&mut e, id).is_empty());
    accepted(&mut e, Command::GrantWindow { id, bytes: 1 });
    assert_eq!(data(&mut e, id), b"x");
}

/// RFC 4254 section 5.4: a request that is not carried out is answered with
/// CHANNEL_FAILURE.
#[test]
fn with_no_channel_requests_allowed_channels_still_carry_data() {
    let mut e = with(|s| s.channel_requests(0)).connected();
    let id = channel(&mut e, 7, 64, 32);
    let command = b(b"ls");
    request(&mut e, id, true, ChanReq::Exec { command });
    assert!(matches!(
        messages(&mut e)[..],
        [Msg::ChannelFailure { recipient: 7 }]
    ));
    assert_eq!(data(&mut e, id), b"x");
}
