//! Properties of the engine's steps, each against the rule it implements.

mod fields;
mod hpack;
mod send;

use super::*;
use alloc::vec;

pub(crate) fn config(role: Role) -> Config<()> {
    Config {
        role,
        ours: Settings::initial(),
        authorities: vec![],
        rtt_milliseconds: 100,
        settings_processing_milliseconds: 5000,
        reserved_stream_limit: 100,
        queued_output_limit: 16,
        outstanding_settings_limit: 4,
        field_block_limit: 1 << 16,
        stored_stream_limit: 32,
        receive_buffer_limit: 1 << 20,
        queued_output_byte_limit: 1 << 20,
    }
}

pub(crate) fn engine(role: Role) -> Http2<()> {
    match Http2::new(config(role)) {
        Some(engine) => engine,
        None => panic!("a valid configuration starts"),
    }
}

/// The transmissions queued, oldest first, emptying the queue.
pub(crate) fn drain(engine: &mut Http2<()>) -> std::vec::Vec<Transmission<()>> {
    let mut out = std::vec::Vec::new();
    while let Some(transmission) = engine.transmission() {
        out.push(match transmission {
            Transmission::Settings(values) => Transmission::Settings(*values),
            Transmission::SettingsAck => Transmission::SettingsAck,
            Transmission::Ping { ack, data } => Transmission::Ping {
                ack: *ack,
                data: *data,
            },
            Transmission::Goaway { last, code } => Transmission::Goaway {
                last: *last,
                code: *code,
            },
            Transmission::Data {
                stream,
                end,
                padding,
                length,
                ..
            } => Transmission::Data {
                stream: *stream,
                end: *end,
                padding: *padding,
                data: (),
                length: *length,
            },
            Transmission::Headers {
                stream,
                end,
                fields,
                bytes,
            } => Transmission::Headers {
                stream: *stream,
                end: *end,
                fields: *fields,
                bytes: *bytes,
            },
            Transmission::CloseTransport => Transmission::CloseTransport,
        });
        assert!(engine.step(Input::DrainWire));
    }
    out
}

#[test]
fn invalid_settings_and_budgets_are_refused() {
    let mut bad = config(Role::Client);
    bad.ours.max_frame_size = 16383;
    assert!(Http2::new(bad).is_none());
    let mut bad = config(Role::Client);
    bad.ours.initial_window_size = MAX_WINDOW + 1;
    assert!(Http2::new(bad).is_none());
    let mut huge = config(Role::Client);
    huge.stored_stream_limit = MAX_RECORDS + 1;
    assert!(Http2::new(huge).is_none());
    let mut huge = config(Role::Client);
    huge.receive_buffer_limit = MAX_OCTETS + 1;
    assert!(Http2::new(huge).is_none());
    for zeroed in 0..4 {
        let mut bad = config(Role::Server);
        match zeroed {
            0 => bad.queued_output_limit = 0,
            1 => bad.outstanding_settings_limit = 0,
            2 => bad.receive_buffer_limit = 65534,
            _ => bad.queued_output_byte_limit = 35,
        }
        assert!(Http2::new(bad).is_none());
    }
}

#[test]
fn the_first_transmission_is_our_settings() {
    for role in [Role::Client, Role::Server] {
        let mut engine = engine(role);
        let sent = drain(&mut engine);
        assert_eq!(sent.len(), 1);
        assert!(matches!(sent[0], Transmission::Settings(_)));
        assert_eq!(engine.queued_bytes, 0);
        // The SETTINGS frame waits for its acknowledgment.
        assert!(engine.timer().is_some());
    }
}

/// RFC 9113 section 6.5.3: the acknowledgment timer runs from the write.
/// A connection that cannot write its SETTINGS for a long time does not
/// blame the peer; once written, the peer has the whole round trip plus
/// the allowance.
#[test]
fn the_settings_timer_starts_when_the_frame_is_written() {
    let mut engine = engine(Role::Client);
    assert_eq!(engine.timer(), None);
    assert!(engine.step(Input::Tick(1_000_000)));
    assert!(engine.step(Input::SettingsTimeout));
    assert!(engine.failure().is_none());
    assert_eq!(engine.unacknowledged(0).map(|(_, sent)| sent), Some(None));
    let _ = drain(&mut engine);
    assert_eq!(
        engine.unacknowledged(0).map(|(_, sent)| sent),
        Some(Some(1_000_000))
    );
    let Some(due) = engine.timer() else {
        panic!("the written SETTINGS wait for an ACK")
    };
    assert_eq!(due, 100 + 5000);
    assert!(engine.step(Input::Tick(due as u64 - 1)));
    assert!(engine.step(Input::SettingsTimeout));
    assert!(engine.failure().is_none());
    assert!(engine.step(Input::Tick(1)));
    assert_eq!(engine.timer(), Some(0));
    assert!(engine.step(Input::SettingsTimeout));
    assert!(matches!(engine.failure(), Some(ErrorCode::SettingsTimeout)));
    let sent = drain(&mut engine);
    assert_eq!(sent.len(), 2);
    assert!(matches!(
        sent[0],
        Transmission::Goaway {
            code: ErrorCode::SettingsTimeout,
            ..
        }
    ));
    assert!(matches!(sent[1], Transmission::CloseTransport));
    assert!(matches!(
        engine.event(),
        Some(Event::Error(ErrorCode::SettingsTimeout))
    ));
    assert_eq!(engine.timer(), None);
}

/// RFC 9113 section 5.4.1: a connection error before the preface is
/// written keeps the SETTINGS frame first, then GOAWAY and the close.
#[test]
fn an_error_before_the_first_write_keeps_the_settings_first() {
    let mut engine = engine(Role::Client);
    assert!(engine.step(Input::DecoderError(ErrorCode::ProtocolError)));
    let sent = drain(&mut engine);
    assert_eq!(sent.len(), 3);
    assert!(matches!(sent[0], Transmission::Settings(_)));
    assert!(matches!(
        sent[1],
        Transmission::Goaway {
            code: ErrorCode::ProtocolError,
            ..
        }
    ));
    assert!(matches!(sent[2], Transmission::CloseTransport));
}

/// The wait is exact at the largest round trip and allowance: no
/// overflow, and 0 exactly when the timeout would fail the connection.
#[test]
fn the_settings_timer_is_exact_at_the_largest_values() {
    let mut big = config(Role::Server);
    big.rtt_milliseconds = u64::MAX;
    big.settings_processing_milliseconds = u64::MAX;
    let Some(mut engine) = Http2::new(big) else {
        panic!("a valid configuration starts")
    };
    let _ = drain(&mut engine);
    assert_eq!(engine.timer(), Some(2 * u64::MAX as u128));
    assert!(engine.step(Input::Tick(u64::MAX)));
    assert_eq!(engine.timer(), Some(u64::MAX as u128));
    assert!(engine.step(Input::SettingsTimeout));
    assert!(engine.failure().is_none());
    assert!(engine.step(Input::RttEstimate(0)));
    assert_eq!(engine.timer(), Some(0));
    assert!(engine.step(Input::SettingsTimeout));
    assert!(matches!(engine.failure(), Some(ErrorCode::SettingsTimeout)));
}

#[test]
fn a_failed_connection_keeps_only_the_new_goaway_after_a_drained_preface() {
    let mut engine = engine(Role::Server);
    let _ = drain(&mut engine);
    assert!(engine.step(Input::Ping([1; 8])));
    assert!(engine.step(Input::DecoderError(ErrorCode::Unknown(5))));
    // A code that cannot be sent becomes INTERNAL_ERROR, and the queued
    // PING is dropped.
    let sent = drain(&mut engine);
    assert_eq!(sent.len(), 2);
    assert!(matches!(
        sent[0],
        Transmission::Goaway {
            code: ErrorCode::InternalError,
            ..
        }
    ));
    // Later errors change nothing.
    assert!(engine.step(Input::CompressionFailure));
    assert!(matches!(engine.failure(), Some(ErrorCode::InternalError)));
    assert_eq!(drain(&mut engine).len(), 0);
    // Time stops for a failed connection.
    let before = engine.now;
    assert!(engine.step(Input::Tick(10)));
    assert_eq!(engine.now, before);
}

#[test]
fn pings_are_refused_when_their_octets_do_not_fit() {
    let mut small = config(Role::Client);
    small.queued_output_byte_limit = 36;
    let Some(mut engine) = Http2::new(small) else {
        panic!("valid")
    };
    // A client's first SETTINGS carry four entries, 24 octets; one PING
    // fits beside them, a second does not.
    assert_eq!(engine.queued_bytes, 24);
    assert!(engine.step(Input::Ping([0; 8])));
    let queued = engine.queued_bytes;
    let work = engine.output_work();
    assert!(!engine.step(Input::Ping([1; 8])));
    assert_eq!(engine.queued_bytes, queued);
    assert_eq!(engine.output_work(), work);
    assert_eq!(engine.ping_count, 1);
}

#[test]
fn scratch_covers_the_larger_of_output_and_field_block_budgets() {
    let mut cfg = config(Role::Server);
    cfg.queued_output_byte_limit = 64;
    cfg.field_block_limit = 4096;
    let Some(engine) = Http2::new(cfg) else {
        panic!("valid")
    };
    assert_eq!(engine.scratch.len(), 3 * 4096 + 128);

    let mut cfg = config(Role::Server);
    cfg.queued_output_byte_limit = 2048;
    cfg.field_block_limit = 128;
    let Some(engine) = Http2::new(cfg) else {
        panic!("valid")
    };
    assert_eq!(engine.scratch.len(), 3 * 2048 + 128);
}

#[test]
fn only_the_newest_pings_are_remembered() {
    let mut engine = engine(Role::Client);
    for round in 0..(PING_LIMIT as u8 + 3) {
        let _ = drain(&mut engine);
        assert!(engine.step(Input::Ping([round; 8])));
    }
    assert_eq!(engine.ping_count, PING_LIMIT);
    let mut keys = std::vec::Vec::new();
    for at in 0..engine.ping_count {
        keys.push(engine.pings[engine.ping_order[at]].key);
    }
    let expected: std::vec::Vec<u64> = (3..(PING_LIMIT as u8 + 3))
        .map(|round| u64::from_be_bytes([round; 8]))
        .collect();
    assert_eq!(keys, expected);
}

#[test]
fn a_closed_connection_takes_no_ping() {
    let mut engine = engine(Role::Client);
    assert!(engine.step(Input::DecoderError(ErrorCode::ProtocolError)));
    assert!(!engine.step(Input::Ping([0; 8])));
}

#[test]
fn unknown_streams_have_no_notices_to_give() {
    let mut engine = engine(Role::Server);
    for id in [0, 1, 2, 7, MAX_WINDOW] {
        assert!(engine.step(Input::EndStream(id)));
        assert!(engine.step(Input::Closed(id)));
        assert!(engine.step(Input::TunnelConnected(id)));
    }
    assert!(engine.event().is_none());
    assert_eq!(engine.stored(), 0);
}

#[test]
fn stream_table_keeps_ascending_identifiers_and_erases_defaults() {
    let mut table = Streams::with_capacity(4, false);
    let mut open = Stream::new();
    open.state = State::Opened;
    for id in [5u32, 1, 3] {
        assert!(table.put(id, open));
    }
    assert_eq!(table.count(), 3);
    for at in 1..table.count() {
        assert!(table.id(table.slot(at - 1)) < table.id(table.slot(at)));
    }
    assert!(table.put(3, Stream::new()));
    assert_eq!(table.count(), 2);
    assert!(table.stored(table.find(3)).is_default());
    assert!(!table.stored(table.find(5)).is_default());
    assert!(table.put(7, open));
    assert!(table.put(9, open));
    assert!(!table.put(11, open));
    assert_eq!(table.count(), 4);
}

#[test]
fn the_table_counts_follow_every_change() {
    let mut table = Streams::with_capacity(8, false);
    let states = [
        State::Opened,
        State::ReservedRemote,
        State::HalfClosedLocal,
        State::Closed,
        State::Refused,
        State::Idle,
    ];
    let mut seed = 7u32;
    for _ in 0..400 {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        let id = 1 + (seed >> 8) % 12;
        let mut stream = Stream::new();
        stream.state = states[((seed >> 16) % 6) as usize];
        stream.closed_delivered = (seed >> 20).is_multiple_of(2);
        stream.failed = (seed >> 21).is_multiple_of(3);
        let _ = table.put(id, stream);
        assert!(table.counts_hold());
    }
}

/// The arena against a plain list per stream: appends, front drops and
/// clears in any order, with chunks shared between streams.
#[test]
fn arena_content_matches_a_list_per_stream() {
    use octets::{Arena, Octets};
    let mut arena = Arena::with_chunks(12);
    let mut held = [Octets::empty(); 3];
    let mut model: [std::vec::Vec<u8>; 3] = Default::default();
    let mut seed = 11u32;
    for round in 0..2000u32 {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        let which = (seed >> 8) as usize % 3;
        match (seed >> 12) % 4 {
            0 | 1 => {
                let size = (seed >> 16) as usize % 700;
                let data: std::vec::Vec<u8> =
                    (0..size).map(|i| (round as usize + i) as u8).collect();
                let used: usize = model.iter().map(|m| m.len()).sum();
                let fitted = arena.append(&mut held[which], &data);
                if fitted {
                    model[which].extend_from_slice(&data);
                } else {
                    assert!(used + size > 12 * CHUNK - 3 * 2 * CHUNK);
                }
            }
            2 => {
                let count = (seed >> 16) as usize % 600;
                arena.drop_front(&mut held[which], count);
                let gone = count.min(model[which].len());
                model[which].drain(..gone);
            }
            _ => {
                arena.clear(&mut held[which]);
                model[which].clear();
            }
        }
        for at in 0..3 {
            assert_eq!(held[at].len(), model[at].len());
            for (index, octet) in model[at].iter().enumerate() {
                assert_eq!(arena.get(&held[at], index), Some(*octet));
            }
        }
        let empty = model.iter().all(|m| m.is_empty());
        assert!(!empty || arena.free() == 12);
    }
}

/// The notice octet ring against a queue.
#[test]
fn byte_ring_is_first_in_first_out() {
    use octets::ByteRing;
    let mut ring = ByteRing::with_capacity(37);
    let mut model = std::collections::VecDeque::new();
    let mut seed = 3u32;
    for round in 0..3000u32 {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        if (seed >> 9).is_multiple_of(2) {
            let size = (seed >> 16) as usize % 20;
            let data: std::vec::Vec<u8> =
                (0..size).map(|i| (round as usize * 3 + i) as u8).collect();
            let fitted = ring.push(&data);
            assert_eq!(fitted, model.len() + size <= 37);
            if fitted {
                model.extend(data);
            }
        } else {
            let count = (seed >> 16) as usize % 20;
            ring.pop(count);
            for _ in 0..count.min(model.len()) {
                model.pop_front();
            }
        }
        assert_eq!(ring.len(), model.len());
        let mut index = 0;
        while index < model.len() {
            let run = ring.run(index);
            assert!(!run.is_empty());
            for octet in run {
                assert_eq!(*octet, model[index]);
                assert_eq!(ring.get(index), Some(*octet));
                index += 1;
            }
        }
    }
}

#[test]
fn stream_notices_follow_their_conditions() {
    let mut engine = engine(Role::Server);
    let mut stream = Stream::new();
    stream.state = State::Closed;
    stream.recv_phase = Phase::Ended;
    stream.received = 4;
    stream.delivered = 3;
    engine.remote_high = 1;
    assert!(engine.streams.put(1, stream));
    // Undelivered content holds back the end of the stream.
    assert!(engine.step(Input::EndStream(1)));
    assert!(engine.event().is_none());
    stream.delivered = 4;
    assert!(engine.streams.put(1, stream));
    // The close waits for the end.
    assert!(engine.step(Input::Closed(1)));
    assert!(engine.event().is_none());
    assert!(engine.step(Input::EndStream(1)));
    assert!(matches!(engine.event(), Some(Event::EndStream(1))));
    assert!(engine.stream(1).end_delivered);
    assert!(engine.step(Input::EndStream(1)));
    assert!(engine.step(Input::Closed(1)));
    assert!(engine.step(Input::DrainEvent));
    assert!(matches!(engine.event(), Some(Event::Closed(1))));
    // Once the notices drain and the peer has seen the close, the record
    // is retired.
    let _ = drain(&mut engine);
    assert!(engine.step(Input::DrainEvent));
    assert!(engine.holds_record(1));
    engine.settings_acked = 1;
    assert!(engine.step(Input::Tick(0)));
    assert!(!engine.holds_record(1));
    // The identifier stays below the high-water mark: it reads as closed.
    assert!(engine.stream(1).state.same_as_closed());
}

#[test]
fn a_reset_record_waits_a_round_trip_before_retiring() {
    let mut engine = engine(Role::Server);
    let _ = drain(&mut engine);
    let mut stream = Stream::new();
    stream.state = State::Closed;
    stream.failed = true;
    stream.peer_saw = true;
    stream.has_reset_at = true;
    engine.remote_high = 1;
    assert!(engine.streams.put(1, stream));
    assert!(engine.step(Input::Tick(100)));
    assert!(engine.holds_record(1));
    assert!(engine.step(Input::Tick(1)));
    assert!(!engine.holds_record(1));
}

#[test]
fn a_failed_server_resets_its_tunnels() {
    let mut engine = engine(Role::Server);
    let mut tunnel = Stream::new();
    tunnel.state = State::Opened;
    tunnel.tunnel = true;
    let mut plain = Stream::new();
    plain.state = State::Opened;
    engine.remote_high = 5;
    assert!(engine.streams.put(5, tunnel));
    assert!(engine.streams.put(3, plain));
    assert!(engine.streams.put(1, tunnel));
    assert!(engine.step(Input::DecoderError(ErrorCode::ProtocolError)));
    let mut events = std::vec::Vec::new();
    while let Some(event) = engine.event() {
        events.push(event);
        assert!(engine.step(Input::DrainEvent));
    }
    assert_eq!(events.len(), 3);
    assert!(matches!(events[0], Event::Error(ErrorCode::ProtocolError)));
    assert!(matches!(events[1], Event::TunnelReset(1)));
    assert!(matches!(events[2], Event::TunnelReset(5)));
}

/// The clock reaches 2^64 - 1 exactly; a tick past it is refused and
/// changes nothing; a failed connection's clock stops, so every tick is
/// taken there.
#[test]
fn a_tick_past_the_clock_limit_is_refused() {
    let mut engine = engine(Role::Client);
    assert!(engine.step(Input::Tick(1000)));
    assert!(!engine.step(Input::Tick(u64::MAX - 999)));
    assert_eq!(engine.now(), 1000);
    assert!(engine.step(Input::Tick(u64::MAX - 1000)));
    assert_eq!(engine.now(), u64::MAX);
    assert!(!engine.step(Input::Tick(1)));
    assert!(engine.step(Input::Tick(0)));
    assert_eq!(engine.now(), u64::MAX);
    assert!(engine.step(Input::DecoderError(ErrorCode::ProtocolError)));
    assert!(engine.step(Input::Tick(u64::MAX)));
    assert_eq!(engine.now(), u64::MAX);
}

#[test]
fn a_fork_keeps_an_outstanding_ping_and_can_queue_another() {
    let mut original = engine(Role::Client);
    let _ = drain(&mut original);
    let first = 1u64.to_be_bytes();
    let second = 2u64.to_be_bytes();
    assert!(original.step(Input::Ping(first)));
    let mut fork = original.clone();

    for engine in [&mut original, &mut fork] {
        assert!(engine.step(Input::Ping(second)));
        assert_eq!(engine.outstanding_ping(0), Some((1, 0)));
        assert_eq!(engine.outstanding_ping(1), Some((2, 0)));
        let sent = drain(engine);
        assert!(matches!(sent.as_slice(), [
            Transmission::Ping { ack: false, data: a },
            Transmission::Ping { ack: false, data: b }
        ] if *a == first && *b == second));
    }
}
