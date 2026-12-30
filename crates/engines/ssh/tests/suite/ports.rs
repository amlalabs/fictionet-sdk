use crate::support::*;
use fictionet_core::Time;
use fictionet_engine_ssh::{Command, TakeError};
use std::rc::Rc;

fn data(id: u32, bytes: &[u8]) -> Command<Buf, u64> {
    Command::SendData {
        id,
        code: None,
        bytes: b(bytes),
    }
}

#[test]
fn a_full_inbox_returns_both_owners_and_accepts_the_same_packet_after_a_step() {
    let mut ssh = connected();
    let id = channel(&mut ssh, 7, 64, 32);
    for _ in 0..settings().inbox_limit {
        assert!(ssh.room_below());
        let adjust = Msg::ChannelWindowAdjust {
            recipient: id,
            bytes: 1,
        };
        assert!(ssh.take_below(Time(5), (adjust, b(b"adjust"))).is_ok());
    }
    assert!(!ssh.room_below());
    let bytes = b(b"message");
    let payload = b(b"original payload");
    let owners = (bytes.data.clone(), payload.data.clone());
    let packet = (
        Msg::ChannelData {
            recipient: id,
            data: bytes,
        },
        payload,
    );
    let sequence = ssh.receive_sequence();
    let wake = ssh.wake();
    let Err(TakeError::Busy(packet)) = ssh.take_below(Time(u64::MAX), packet) else {
        panic!("the inbox is full");
    };
    let Msg::ChannelData { recipient, data } = &packet.0 else {
        panic!("the packet changed");
    };
    assert_eq!(*recipient, id);
    assert!(Rc::ptr_eq(&owners.0, &data.data));
    assert!(Rc::ptr_eq(&owners.1, &packet.1.data));
    assert_eq!(ssh.receive_sequence(), sequence);
    assert_eq!(ssh.now(), Time(5));
    assert_eq!(ssh.wake(), wake);
    assert!(ssh.step(Time(6)));
    assert!(ssh.room_below());
    assert!(ssh.take_below(Time(7), packet).is_ok());
    assert!(ssh.step(Time(7)));
    assert!(
        ssh.take_above(Time(7), Command::Read { id, bytes: 7 })
            .is_ok()
    );
    assert!(matches!(ssh.give_above(), Some(Notice::Data { bytes, .. })
        if Rc::ptr_eq(&owners.0, &bytes.data) && bytes.as_ref() == b"message"));
    assert!(ssh.give_above().is_none());
}

#[test]
fn a_full_output_returns_the_command_and_keeps_the_preambles_in_order() {
    let mut ssh = engine();
    for i in 0..settings().output_limit {
        assert!(ssh.room_above());
        assert!(
            ssh.take_above(
                Time(8),
                Command::Preamble {
                    text: b(&[b'a' + i as u8])
                }
            )
            .is_ok()
        );
    }
    assert!(!ssh.room_above());
    let text = b(b"last");
    let owner = text.data.clone();
    let wake = ssh.wake();
    let Err(TakeError::Busy(command)) = ssh.take_above(Time(u64::MAX), Command::Preamble { text })
    else {
        panic!("the output is full");
    };
    assert_eq!(ssh.now(), Time(8));
    assert_eq!(ssh.wake(), wake);
    assert!(matches!(ssh.give_below(), Some(TransportOutput::Preamble(t)) if t.as_ref() == b"a"));
    assert!(ssh.room_above());
    assert!(ssh.take_above(Time(9), command).is_ok());
    for i in 1..settings().output_limit {
        assert!(
            matches!(ssh.give_below(), Some(TransportOutput::Preamble(t))
            if t.as_ref() == [b'a' + i as u8])
        );
    }
    assert!(
        matches!(ssh.give_below(), Some(TransportOutput::Preamble(t))
        if Rc::ptr_eq(&owner, &t.data) && t.as_ref() == b"last")
    );
    assert!(ssh.give_below().is_none());
    assert!(matches!(
        ssh.take_above(
            Time(10),
            Command::Preamble {
                text: b(b"SSH-invalid")
            }
        ),
        Err(TakeError::Refused)
    ));
    assert!(ssh.give_below().is_none());
}

#[test]
fn a_decoded_packet_and_a_command_can_arrive_in_either_order() {
    for packet_first in [true, false] {
        let mut ssh = connected();
        let id = channel(&mut ssh, 7, 64, 32);
        let at = Time(120);
        let packet = (
            Msg::ChannelData {
                recipient: id,
                data: b(b"in"),
            },
            b(b"payload"),
        );
        let command = data(id, b"out");
        if packet_first {
            assert!(ssh.take_below(at, packet).is_ok());
            assert!(ssh.take_above(at, command).is_ok());
        } else {
            assert!(ssh.take_above(at, command).is_ok());
            assert!(ssh.take_below(at, packet).is_ok());
        }
        assert!(ssh.step(at));
        assert!(ssh.take_above(at, Command::Read { id, bytes: 2 }).is_ok());
        assert!(
            matches!(ssh.give_above(), Some(Notice::Data { bytes, .. }) if bytes.as_ref() == b"in")
        );
        let Some(TransportOutput::Packet(p)) = ssh.give_below() else {
            panic!("no output packet");
        };
        assert!(
            matches!(p.message, Msg::ChannelData { recipient: 7, data } if data.as_ref() == b"out")
        );
        assert!(ssh.give_below().is_none());
        assert!(ssh.give_above().is_none());
        assert!(!ssh.step(at));
    }
}

#[test]
fn the_authentication_timer_starts_at_opening_and_the_clock_never_rewinds() {
    let start = Time(7_000_000_123);
    let mut ssh = engine_at(start);
    let due = Time(start.0 + settings().auth_timeout * 1000);
    assert_eq!(ssh.wake(), Some(due));
    assert!(!ssh.step(Time(due.0 - 1)));
    assert!(ssh.take_above(start, Command::Identify).is_ok());
    assert_eq!(ssh.now(), Time(due.0 - 1));
    assert!(ssh.give_above().is_none());
    assert_eq!(ssh.wake(), Some(due));
    assert!(ssh.step(due));
    assert!(matches!(
        ssh.give_above(),
        Some(Notice::Disconnected { .. })
    ));
    assert_eq!(ssh.wake(), None);
    let mut late = engine_at(Time(u64::MAX - 1));
    assert_eq!(late.wake(), None);
    assert!(!late.step(Time(u64::MAX)));
}

#[test]
fn after_authentication_the_next_wake_rekeys_once() {
    let mut ssh = connected();
    let due = Time(3_600_000_000);
    assert_eq!(ssh.wake(), Some(due));
    assert!(!ssh.step(Time(due.0 - 1)));
    assert!(ssh.give_below().is_none());
    assert!(ssh.step(due));
    assert!(
        matches!(ssh.give_below(), Some(TransportOutput::Packet(p)) if matches!(p.message, Msg::Kexinit(_)))
    );
    assert_eq!(ssh.wake(), None);
    assert!(!ssh.step(due));
}

#[test]
fn full_service_and_packet_queues_still_allow_progress() {
    let mut ssh = connected();
    let id = channel(&mut ssh, 7, 64, 32);
    let now = Time(42);
    for i in 0..settings().held_limit {
        assert!(ssh.take_above(now, data(id, &[i as u8])).is_ok());
    }
    assert!(!ssh.room_above());
    let last = b(b"last");
    let owner = last.data.clone();
    let command = Command::SendData {
        id,
        code: None,
        bytes: last,
    };
    let Err(TakeError::Busy(command)) = ssh.take_above(Time(u64::MAX), command) else {
        panic!("service messages have filled their queue");
    };
    assert_eq!(ssh.now(), now);
    assert!(ssh.step(now));
    let Some(TransportOutput::Packet(first)) = ssh.give_below() else {
        panic!("expected the first message");
    };
    assert!(matches!(first.message, Msg::ChannelData { data, .. } if data.as_ref() == [0]));
    // A close can need one reply per pending request plus its own record.
    assert!(!ssh.room_above());
    for _ in 0..settings().inbox_limit {
        let adjust = Msg::ChannelWindowAdjust {
            recipient: id,
            bytes: 1,
        };
        assert!(ssh.take_below(now, (adjust, b(b"adjust"))).is_ok());
    }
    assert!(!ssh.room_below());
    // Reporting a sent packet releases the next send even with both ports full.
    let before = ssh.transmitted_bytes();
    let sent = Below::Transmitted {
        epoch: first.epoch,
        bytes: 64,
    };
    assert!(ssh.take_below(now, sent).is_ok());
    assert_eq!(ssh.transmitted_bytes(), before + 64);
    let send = |ssh: &mut Engine| {
        assert!(ssh.step(now));
        let Some(TransportOutput::Packet(p)) = ssh.give_below() else {
            panic!("missing service packet");
        };
        let Msg::ChannelData { data, .. } = p.message else {
            panic!("expected channel data");
        };
        assert!(
            ssh.take_below(
                now,
                Below::Transmitted {
                    epoch: p.epoch,
                    bytes: 64
                }
            )
            .is_ok()
        );
        data
    };
    for i in 1..=settings().request_limit {
        assert!(!ssh.room_above());
        assert_eq!(send(&mut ssh).as_ref(), [i as u8]);
    }
    assert!(ssh.room_above());
    assert!(ssh.take_above(now, command).is_ok());
    for i in settings().request_limit + 1..settings().held_limit {
        assert_eq!(send(&mut ssh).as_ref(), [i as u8]);
    }
    let last = send(&mut ssh);
    assert!(Rc::ptr_eq(&owner, &last.data));
    assert_eq!(last.as_ref(), b"last");
    assert!(!ssh.step(now));
    assert!(ssh.give_below().is_none());
    assert!(ssh.room_below() && ssh.room_above());
}

#[test]
fn out_of_sequence_input_is_distinct_from_backpressure() {
    let mut ssh = engine();
    let now = Time(100);
    let packet = (Msg::Ignore { data: b(b"") }, b(b"payload"));
    assert!(matches!(
        ssh.take_below(now, packet),
        Err(TakeError::Disabled)
    ));
    assert_eq!(ssh.now(), Time(0));
    assert!(ssh.take_above(now, Command::Identify).is_ok());
    assert!(matches!(
        ssh.take_above(Time(101), Command::Identify),
        Err(TakeError::Disabled)
    ));
    let report = Below::Transmitted {
        epoch: 0,
        bytes: 64,
    };
    assert!(matches!(
        ssh.take_below(Time(101), report),
        Err(TakeError::Disabled)
    ));
    assert_eq!(ssh.now(), now);
    assert!(matches!(
        ssh.give_below(),
        Some(TransportOutput::Identification(_))
    ));
    assert!(ssh.give_below().is_none());
}

/// The first report makes the engine start a key exchange, whose KEXINIT is
/// reported under the same keys.
#[test]
fn reported_sizes_add_up_to_the_largest_count() {
    let mut ssh = connected();
    let now = ssh.now();
    accepted(&mut ssh, Command::SendGeneric(Msg::Ignore { data: b(b"") }));
    for _ in 0..2 {
        ssh.step(now);
        let Some(TransportOutput::Packet(sent)) = ssh.give_below() else {
            panic!("missing packet");
        };
        let report = Below::Transmitted {
            epoch: sent.epoch,
            bytes: u64::MAX,
        };
        assert!(ssh.take_below(now, report).is_ok());
        assert_eq!(ssh.transmitted_bytes(), u64::MAX);
    }
}
