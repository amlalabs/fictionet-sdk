//! What the builder refuses, and what a server has when nothing is set.

use crate::support::*;
use core::time::Duration;
use fictionet_engine_ssh::{BuildError, Setting};

type Case = (Setting, fn(ServerBuilder, usize) -> ServerBuilder);

const COUNT: usize = 1_048_576;
const OCTETS: usize = u32::MAX as usize;

fn builder() -> ServerBuilder {
    let s = server();
    Server::builder(s.world, s.accounts)
}

fn refused(builder: ServerBuilder) -> Option<BuildError> {
    builder.build(Time::ZERO).err()
}

#[test]
fn an_error_names_the_setting_and_its_bounds() {
    let counts: [Case; 10] = [
        (Setting::Channels, |b, n| b.channels(n)),
        (Setting::GlobalRequests, |b, n| b.global_requests(n)),
        (Setting::ReceivedPackets, |b, n| b.received_packets(n)),
        (Setting::ReceivedWhole, |b, n| b.received_whole(n)),
        (Setting::Notices, |b, n| b.notices(n)),
        (Setting::Messages, |b, n| b.messages(n)),
        (Setting::TransportMessages, |b, n| b.transport_messages(n)),
        (Setting::Outputs, |b, n| b.outputs(n)),
        (Setting::DataBytes, |b, n| b.data_bytes(n as u32)),
        (Setting::ReceivedLoginBytes, |b, n| {
            b.received_login_bytes(n as u32)
        }),
    ];
    for (setting, set) in counts {
        let octets = matches!(setting, Setting::DataBytes | Setting::ReceivedLoginBytes);
        let most = if octets { OCTETS } else { COUNT };
        let error = |value| {
            let least = 1;
            Some(BuildError::Setting {
                setting,
                value,
                least,
                most,
            })
        };
        assert_eq!(refused(set(builder(), 0)), error(0));
        assert_eq!(refused(set(builder(), 1)), None, "{setting:?}");
        // No `u32` is past the bound of a setting in octets.
        if !octets {
            assert_eq!(refused(set(builder(), COUNT + 1)), error(COUNT + 1));
        }
    }
}

/// RFC 4254 section 5.3: a close fails every request still open, and then
/// answers the close itself.
#[test]
fn replies_hold_one_more_than_the_requests_of_a_channel() {
    let with = |requests, replies| builder().channel_requests(requests).replies(replies);
    let error = |setting, value, least, most| {
        Some(BuildError::Setting {
            setting,
            value,
            least,
            most,
        })
    };
    assert_eq!(refused(with(4, 5)), None);
    assert_eq!(refused(with(4, 4)), error(Setting::Replies, 4, 5, COUNT));
    assert_eq!(refused(with(0, 0)), error(Setting::Replies, 0, 1, COUNT));
    assert_eq!(
        refused(with(4, COUNT + 1)),
        error(Setting::Replies, COUNT + 1, 5, COUNT)
    );
    assert_eq!(
        refused(with(COUNT, COUNT)),
        error(Setting::ChannelRequests, COUNT, 0, COUNT - 1)
    );
}

/// RFC 4252 section 4: "The server SHOULD have a timeout for authentication".
#[test]
fn a_login_time_the_clock_cannot_hold_is_refused() {
    for start in [0, 1000, u64::MAX - 1, u64::MAX] {
        // The clock goes on after the login time ends.
        let most = (u64::MAX - 1).saturating_sub(start);
        let build = |time| builder().login_time(time).build(Time::from_micros(start));
        let past = Duration::from_micros(most) + Duration::from_nanos(1);
        for (time, microseconds) in [
            (Duration::ZERO, 0),
            (past, most + 1),
            (Duration::MAX, u64::MAX),
        ] {
            let least = 1;
            let error = BuildError::LoginTime {
                microseconds,
                least,
                most,
            };
            assert_eq!(build(time).err(), Some(error), "from {start}");
        }
        if most > 0 {
            let longest = build(Duration::from_micros(most)).expect("the clock holds it");
            assert_eq!(longest.wake(), Some(Time::from_micros(u64::MAX - 1)));
        }
    }
}

#[test]
fn a_part_of_a_microsecond_of_the_login_time_counts_as_one() {
    let built = builder()
        .login_time(Duration::from_nanos(1001))
        .build(Time::from_micros(5));
    assert_eq!(
        built.expect("a valid time").wake(),
        Some(Time::from_micros(7))
    );
}

/// RFC 4252 section 4 recommends 10 minutes, and RFC 4254 section 5.1 tells
/// the client the window and the largest packet.
#[test]
fn a_server_with_nothing_set_has_the_defaults() {
    let mut e = builder().build(Time::ZERO).expect("the defaults are valid");
    assert_eq!(e.wake(), Some(Time::from_micros(600_000_000)));
    log_in(&mut e);
    let id = pending_open(&mut e, 7, 64, 32);
    accepted(
        &mut e,
        Command::AnswerOpen {
            id,
            accepted: true,
            reason: 1,
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenConfirmation {
            window: 2_097_152,
            max_packet: 32_755,
            ..
        }
    )));
}
