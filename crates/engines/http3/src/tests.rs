//! Properties of the engine: RFC 9114 rules it must keep, and the
//! refusal contract (a refused event changes nothing).

use super::*;
use std::format;
use std::string::String;
use std::vec::Vec;

type Engine = Http3<160, 64, 128>;

/// `handle`, as whether the event was taken.
trait Take {
    fn take(&mut self, event: Event) -> bool;
}

impl Take for Engine {
    fn take(&mut self, event: Event) -> bool {
        self.handle(event).is_ok()
    }
}

fn config(role: Role) -> Config {
    Config {
        role,
        decoder_required: true,
        settings_count: 3,
        field_max: 100,
        capacity: Capacity {
            lower: 40,
            upper: 128,
            outstanding: 0,
            mandatory: 24,
            lower_items: 40,
            upper_items: 128,
        },
        max_bidirectional: 100,
        bidirectional_credit: 100,
        max_unidirectional: 3,
        unidirectional_credit: 1024,
        push_wait: 1000,
        idle_timeout: 30_000,
        maximum_remembered_pushes: 16,
        maximum_unknown_bytes: 1000,
        maximum_local_streams: 32,
        idempotent_empty: false,
        table_capacity_bytes: 4096,
        blocked_streams_max: 1,
    }
}

/// The SETTINGS defaults: nothing remembered.
const DEFAULTS: PeerSettings = PeerSettings {
    fields: None,
    table: 0,
    blocked: 0,
};

const ESTABLISHED: Setup = Setup {
    early_attempted: false,
    early_accepted: false,
    remembered: DEFAULTS,
};

fn lower_all(engine: &mut Engine) -> Vec<Lower> {
    let mut out = Vec::new();
    while let Some(command) = engine.pop_lower() {
        out.push(command);
    }
    out
}

fn upper_all(engine: &mut Engine) -> Vec<Upper> {
    let mut out = Vec::new();
    while let Some(note) = engine.pop_upper() {
        out.push(note);
    }
    out
}

/// The single `RequestOpen` among `commands`.
fn request_in(commands: &[Lower]) -> OpenRequest {
    let requests: Vec<OpenRequest> = commands
        .iter()
        .filter_map(|c| match c {
            Lower::RequestOpen(r) => Some(*r),
            _ => None,
        })
        .collect();
    assert_eq!(requests.len(), 1);
    requests[0]
}

/// An engine whose control stream is open on `stream`.
fn started(role: Role, stream: u64) -> Engine {
    let mut engine = Engine::new(config(role), ESTABLISHED).expect("valid configuration");
    assert!(engine.take(Event::SendOpportunity));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream }));
    engine
}

fn closed_with(engine: &mut Engine, error: Error) -> bool {
    upper_all(engine).iter().any(|u| match u {
        Upper::Closed(CloseCause::Application(code)) => *code == error.code(),
        _ => false,
    })
}

#[test]
fn invalid_configuration_is_refused() {
    let mut few = config(Role::Server);
    few.max_unidirectional = 2;
    assert!(Engine::new(few, ESTABLISHED).is_none());
    let mut no_idle = config(Role::Client);
    no_idle.idle_timeout = 0;
    assert!(Engine::new(no_idle, ESTABLISHED).is_none());
}

/// RFC 9114 section 6.2.1: the control stream starts with its type and
/// then SETTINGS, ahead of anything queued before it opened.
#[test]
fn control_stream_starts_with_type_then_settings() {
    for (role, stream) in [(Role::Client, 2), (Role::Server, 3)] {
        let mut engine = Engine::new(config(role), ESTABLISHED).unwrap();
        assert!(engine.take(Event::SendOpportunity));
        let request = request_in(&lower_all(&mut engine));
        assert_eq!(request.ticket, Critical::Control.ticket());
        // A peer stream of unknown type, stopped, before control exists.
        let peer_uni = match role {
            Role::Client => 3,
            Role::Server => 2,
        };
        assert!(engine.take(Event::PeerOpen(peer_uni)));
        assert!(engine.take(Event::Prefix {
            stream: peer_uni,
            kind: 0x21,
            stop_unknown: true,
        }));
        // STOP_SENDING is a QUIC frame, not an HTTP/3 one: it leaves before
        // control exists.
        assert!(matches!(engine.pop_lower(), Some(Lower::Stop { .. })));
        assert!(engine.pop_lower().is_none());
        assert!(engine.take(Event::Opened { request, stream }));
        let commands = lower_all(&mut engine);
        let on_control: Vec<&Lower> = commands
            .iter()
            .filter(|c| match c {
                Lower::Prefix { stream: s, .. } | Lower::Settings { stream: s } => *s == stream,
                _ => false,
            })
            .collect();
        assert!(matches!(
            on_control[0],
            Lower::Prefix {
                critical: Critical::Control,
                ..
            }
        ));
        assert!(matches!(on_control[1], Lower::Settings { .. }));
    }
}

/// Review finding H3-1: optional STOP_SENDING commands for peer streams of
/// unknown type, queued before the control stream exists, must not hold
/// the mandatory budget the control stream's type and SETTINGS need. At
/// the floor (three settings, mandatory capacity 12) seven held stops left
/// five units for a completion that needs six, and none could leave.
#[test]
fn stops_before_control_do_not_block_startup() {
    let mut tight = config(Role::Client);
    tight.capacity.mandatory = tight.settings_count + 9;
    tight.max_unidirectional = 7;
    let mut engine = Engine::new(tight, ESTABLISHED).expect("valid configuration");
    assert!(engine.take(Event::SendOpportunity));
    let request = request_in(&lower_all(&mut engine));
    for k in 0..7 {
        let stream = 3 + 4 * k;
        assert!(engine.take(Event::PeerOpen(stream)));
        assert!(engine.take(Event::Prefix {
            stream,
            kind: 0x21,
            stop_unknown: true,
        }));
    }
    let stops = lower_all(&mut engine);
    assert_eq!(stops.len(), 7);
    assert!(stops.iter().all(|c| matches!(c, Lower::Stop { .. })));
    assert!(engine.take(Event::Opened { request, stream: 2 }));
    let commands = lower_all(&mut engine);
    assert!(matches!(
        commands[0],
        Lower::Prefix {
            critical: Critical::Control,
            ..
        }
    ));
    assert!(matches!(commands[1], Lower::Settings { stream: 2 }));
}

/// Requests that end before their HEADERS each owe a Stream Cancellation,
/// which waits for the decoder stream (RFC 9204 section 4.4.2). However many
/// there are, and whenever they come, the critical streams still open.
#[test]
fn owed_cancellations_leave_room_for_the_critical_streams() {
    /// Resets new requests until the engine takes no more.
    fn fill(engine: &mut Engine, next: &mut u64) {
        loop {
            assert!(engine.take(Event::PeerOpen(*next)));
            let taken = engine.take(Event::Reset {
                stream: *next,
                error: Error::RequestCancelled,
            });
            *next += 4;
            if !taken {
                return;
            }
            let _ = upper_all(engine);
        }
    }
    let mut tight = config(Role::Server);
    tight.capacity.mandatory = tight.settings_count + 9;
    for filled in 0..4 {
        let mut engine = Engine::new(tight, ESTABLISHED).expect("valid configuration");
        let mut next = 0;
        for (turn, stream) in [(0, 3), (2, 7)] {
            if turn == 2 && next == 0 {
                assert!(engine.take(Event::PeerOpen(next)));
                assert!(engine.take(Event::Reset {
                    stream: next,
                    error: Error::RequestCancelled,
                }));
                next += 4;
            }
            if filled == turn {
                fill(&mut engine, &mut next);
            }
            assert!(engine.take(Event::SendOpportunity));
            let request = request_in(&lower_all(&mut engine));
            if filled == turn + 1 {
                fill(&mut engine, &mut next);
            }
            assert!(engine.take(Event::Opened { request, stream }));
            let commands = lower_all(&mut engine);
            assert!(matches!(commands[0], Lower::Prefix { .. }));
        }
        // The decoder stream sent what was owed, so there is room again.
        assert!(engine.take(Event::PeerOpen(next)));
        assert!(engine.take(Event::Reset {
            stream: next,
            error: Error::RequestCancelled,
        }));
    }
}

/// RFC 9114 section 6.2.1: a second peer control stream is a connection
/// error of type H3_STREAM_CREATION_ERROR.
#[test]
fn second_peer_control_stream_closes() {
    let mut engine = started(Role::Server, 3);
    for stream in [2, 6] {
        assert!(engine.take(Event::PeerOpen(stream)));
        assert!(engine.take(Event::Prefix {
            stream,
            kind: 0,
            stop_unknown: false,
        }));
    }
    assert!(engine.is_closed());
    assert!(closed_with(&mut engine, Error::StreamCreation));
}

/// RFC 9114 sections 7.1 and 8, RFC 9204 section 6: a frame error on the
/// peer's control stream closes the connection; a fault the stream cannot
/// carry, or on a stream no longer read, is refused.
#[test]
fn reader_faults_close_or_are_refused() {
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(2)));
    assert!(engine.take(Event::Prefix {
        stream: 2,
        kind: 0,
        stop_unknown: false,
    }));
    let stream_scope = Fault {
        error: Error::Frame,
        scope: Scope::Stream,
    };
    assert!(!engine.take(Event::Malformed {
        stream: 2,
        fault: stream_scope,
    }));
    let decoder_fault = Fault {
        error: Error::DecoderStream,
        scope: Scope::Connection,
    };
    assert!(!engine.take(Event::Malformed {
        stream: 2,
        fault: decoder_fault,
    }));
    assert!(!engine.take(Event::Malformed {
        stream: 6,
        fault: decoder_fault,
    }));
    assert!(!engine.is_closed());
    let frame_fault = Fault {
        error: Error::Frame,
        scope: Scope::Connection,
    };
    assert!(engine.take(Event::Malformed {
        stream: 2,
        fault: frame_fault,
    }));
    assert!(closed_with(&mut engine, Error::Frame));
}

/// RFC 9204 section 2.2.3: a decompression failure on a request closes the
/// connection with QPACK_DECOMPRESSION_FAILED.
#[test]
fn request_decompression_failure_closes() {
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    let fault = Fault {
        error: Error::Decompression,
        scope: Scope::Stream,
    };
    assert!(engine.take(Event::Malformed { stream: 0, fault }));
    assert!(closed_with(&mut engine, Error::Decompression));
}

/// RFC 9114 section 6.2.2: a client-initiated push stream is a connection
/// error of type H3_STREAM_CREATION_ERROR.
#[test]
fn push_stream_to_server_closes() {
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(2)));
    assert!(engine.take(Event::Prefix {
        stream: 2,
        kind: 1,
        stop_unknown: false,
    }));
    assert!(closed_with(&mut engine, Error::StreamCreation));
}

/// RFC 9114 section 6.2.1: closing a critical stream is a connection
/// error of type H3_CLOSED_CRITICAL_STREAM, while a stream of unknown type
/// may end at any time.
#[test]
fn critical_stream_end_closes_and_unknown_end_does_not() {
    let mut engine = started(Role::Client, 2);
    for (stream, kind) in [(3, 0x21), (7, 0)] {
        assert!(engine.take(Event::PeerOpen(stream)));
        assert!(engine.take(Event::Prefix {
            stream,
            kind,
            stop_unknown: false,
        }));
    }
    assert!(engine.take(Event::Finish(3)));
    assert!(!engine.is_closed());
    assert!(engine.take(Event::Finish(7)));
    assert!(closed_with(&mut engine, Error::ClosedCritical));
}

/// RFC 9000 section 4.6: a peer stream beyond the granted credit is not
/// admitted, and retiring a finished row returns its credit.
#[test]
fn peer_streams_stay_within_credit() {
    let mut engine = started(Role::Server, 3);
    let limit = config(Role::Server).max_unidirectional;
    for k in 0..limit {
        assert!(engine.take(Event::PeerOpen(2 + 4 * k)));
    }
    let next = 2 + 4 * limit;
    assert!(!engine.take(Event::PeerOpen(next)));
    assert!(!engine.take(Event::RetireStream(2)));
    assert!(engine.take(Event::Finish(2)));
    assert!(engine.take(Event::RetireStream(2)));
    assert!(engine.take(Event::PeerOpen(next)));
}

/// RFC 9114 section 10.5: unknown-stream octets beyond the allowance close
/// the connection with H3_EXCESSIVE_LOAD; octets within it do not.
#[test]
fn unknown_octets_are_bounded() {
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(2)));
    assert!(engine.take(Event::Prefix {
        stream: 2,
        kind: 0x21,
        stop_unknown: false,
    }));
    let allowance = config(Role::Server).maximum_unknown_bytes;
    // No chunk of one stream reaches 2^62 octets (RFC 9000 section 16).
    assert!(!engine.take(Event::UnknownData {
        stream: 2,
        length: 1 << 62,
    }));
    assert!(!engine.is_closed());
    assert!(engine.take(Event::UnknownData {
        stream: 2,
        length: allowance,
    }));
    assert!(!engine.is_closed());
    assert!(engine.take(Event::UnknownData {
        stream: 2,
        length: 1,
    }));
    assert!(closed_with(&mut engine, Error::ExcessiveLoad));
}

/// RFC 9114 section 7.2.4.2 and RFC 9001 section 4.6.2: rejected early data
/// discards queued output, restarts only after the provider's barrier, and
/// then starts over in the next epoch.
#[test]
fn rejected_early_data_restarts_in_the_next_epoch() {
    let setup = Setup {
        early_attempted: true,
        early_accepted: false,
        remembered: DEFAULTS,
    };
    let mut engine = Engine::new(config(Role::Client), setup).unwrap();
    assert!(engine.take(Event::SendOpportunity));
    // Peer stream events wait for the early-data verdict.
    assert!(!engine.take(Event::PeerOpen(3)));
    assert!(engine.take(Event::EarlyOutcome {
        epoch: 0,
        accepted: false,
    }));
    assert!(!engine.take(Event::SendOpportunity));
    assert!(!engine.take(Event::EarlyRestarted { old: 0, new: 1 }));
    let commands = lower_all(&mut engine);
    assert_eq!(commands.len(), 1);
    assert!(matches!(
        commands[0],
        Lower::DiscardEarly { old: 0, new: 1 }
    ));
    assert!(engine.take(Event::EarlyRestarted { old: 0, new: 1 }));
    assert!(engine.take(Event::SendOpportunity));
    let request = request_in(&lower_all(&mut engine));
    assert_eq!(request.epoch, 1);
    assert!(engine.take(Event::PeerOpen(3)));
}

/// A small deterministic generator of events around one connection.
struct Events(u64);

impl Events {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn error(&mut self) -> Error {
        match self.below(3) {
            0 => Error::NoError,
            1 => Error::RequestCancelled,
            _ => Error::Unknown(self.below(1 << 20)),
        }
    }

    fn event(&mut self, seen: &[OpenRequest]) -> Event {
        let stream = self.below(24);
        match self.below(34) {
            0 => Event::SendOpportunity,
            1 => Event::OpenQpack(match self.below(3) {
                0 => Critical::Control,
                1 => Critical::Encoder,
                _ => Critical::Decoder,
            }),
            2 => Event::Allocate(if self.below(2) == 0 {
                Direction::Bidi
            } else {
                Direction::Uni
            }),
            3 => Event::AbandonAllocation {
                direction: Direction::Uni,
                stream,
            },
            4 => Event::RetireStream(stream),
            5 | 6 => match seen.last() {
                Some(request) => Event::Opened {
                    request: *request,
                    stream,
                },
                None => Event::Tick(self.below(100)),
            },
            7 => match seen.last() {
                Some(request) => Event::OpenFailed {
                    request: *request,
                    reason: OpenFailure::Closed,
                },
                None => Event::TransportActivity,
            },
            8 | 9 => Event::PeerOpen(stream),
            10 | 11 => Event::Prefix {
                stream,
                kind: self.below(6),
                stop_unknown: self.below(2) == 0,
            },
            12 => Event::UnknownData {
                stream,
                length: self.below(300),
            },
            13 => Event::Finish(stream),
            14 => Event::Reset {
                stream,
                error: self.error(),
            },
            15 => Event::Stop {
                stream,
                error: self.error(),
            },
            16 => Event::Tick(self.below(100_000)),
            17 => Event::TransportActivity,
            18 => Event::EarlyOutcome {
                epoch: self.below(2),
                accepted: self.below(2) == 0,
            },
            19 => Event::EarlyRestarted {
                old: self.below(2),
                new: self.below(3),
            },
            20 => Event::Keepalive,
            21 => Event::IdleClose,
            22 => Event::Excessive,
            23 => Event::OriginInvalid,
            24 => Event::Malformed {
                stream,
                fault: Fault {
                    error: match self.below(4) {
                        0 => Error::Frame,
                        1 => Error::Decompression,
                        2 => Error::EncoderStream,
                        _ => Error::DecoderStream,
                    },
                    scope: if self.below(2) == 0 {
                        Scope::Stream
                    } else {
                        Scope::Connection
                    },
                },
            },
            25 => Event::StopReading(stream),
            26 => Event::CancelRequest {
                stream,
                error: self.error(),
            },
            27 => Event::SectionRequired {
                stream,
                push: None,
                encoded: self.below(4),
            },
            28 => Event::SectionPrefix {
                stream,
                push: None,
                prefix: Prefix {
                    insert_count: self.below(4),
                    sign: self.below(2) == 0,
                    delta_base: self.below(3),
                },
            },
            29 => Event::SectionTooLarge {
                stream,
                minimum: self.below(200),
            },
            30 => Event::Encoder {
                stream,
                instruction: if self.below(2) == 0 {
                    EncoderInstruction::SetCapacity(self.below(5000))
                } else {
                    EncoderInstruction::Duplicate(self.below(3))
                },
            },
            31 => Event::Encode(if self.below(2) == 0 {
                EncoderInstruction::SetCapacity(self.below(5000))
            } else {
                EncoderInstruction::Duplicate(self.below(3))
            }),
            32 => Event::DataChunk {
                stream,
                length: self.below(300),
            },
            _ => Event::ServiceUnavailable,
        }
    }
}

fn show(engine: &mut Engine) -> String {
    format!("{:?} {:?}", lower_all(engine), upper_all(engine))
}

/// Over many random runs: a refused event changes nothing (a twin that
/// never sees the refused events behaves identically), a closed
/// connection takes no event, and peer rows never exceed their credit.
#[test]
fn refusal_changes_nothing_and_closure_is_final() {
    for seed in 1..400u64 {
        for role in [Role::Client, Role::Server] {
            let setup = Setup {
                early_attempted: seed % 3 == 0,
                early_accepted: seed % 6 == 0,
                remembered: DEFAULTS,
            };
            let mut engine = Engine::new(config(role), setup).unwrap();
            let mut twin = Engine::new(config(role), setup).unwrap();
            let mut events = Events(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
            let mut seen: Vec<OpenRequest> = Vec::new();
            for step in 0..200 {
                let event = events.event(&seen);
                let was_closed = engine.is_closed();
                if engine.take(event) {
                    assert!(!was_closed);
                    assert!(twin.take(event));
                } else {
                    assert_eq!(engine.is_closed(), was_closed);
                }
                assert!(engine.peer_uni <= config(role).max_unidirectional);
                assert!(engine.peer_bidi <= config(role).max_bidirectional);
                // Drain sometimes, both engines the same way.
                if step % 5 == 0 {
                    let mine = lower_all(&mut engine);
                    let theirs = lower_all(&mut twin);
                    for command in &mine {
                        if let Lower::RequestOpen(r) = command {
                            seen.push(*r);
                        }
                    }
                    assert_eq!(format!("{mine:?}"), format!("{theirs:?}"));
                    assert_eq!(
                        format!("{:?}", upper_all(&mut engine)),
                        format!("{:?}", upper_all(&mut twin))
                    );
                }
            }
            assert_eq!(show(&mut engine), show(&mut twin));
        }
    }
}

/// The scheduler starts the control stream, then retires finished rows by
/// itself, oldest first; the driver never names one.
#[test]
fn service_starts_control_then_retires_finished_rows() {
    let mut engine = Engine::new(config(Role::Server), ESTABLISHED).unwrap();
    let start = engine.drive(Opportunity::Service);
    assert!(matches!(start, Some(Event::SendOpportunity)));
    assert!(engine.take(start.unwrap()));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 3 }));
    assert!(engine.drive(Opportunity::Service).is_none());
    for stream in [2, 6, 10] {
        assert!(engine.take(Event::PeerOpen(stream)));
    }
    assert!(engine.take(Event::Finish(10)));
    assert!(engine.take(Event::Finish(6)));
    for expected in [6, 10] {
        let chosen = engine.drive(Opportunity::Service);
        assert!(matches!(chosen, Some(Event::RetireStream(s)) if s == expected));
        assert!(engine.take(chosen.unwrap()));
    }
    assert!(engine.drive(Opportunity::Service).is_none());
}

/// RFC 9114 section 6.2: a unidirectional stream that ends before its header
/// is tolerated, so a client forgets it and takes the next one.
#[test]
fn a_client_forgets_streams_that_end_before_their_header() {
    let mut engine = started(Role::Client, 2);
    for k in 0..8 {
        let stream = 3 + 4 * k;
        assert!(engine.take(Event::PeerOpen(stream)));
        if k % 2 == 0 {
            // A push stream, before its push ID.
            assert!(engine.take(Event::Prefix {
                stream,
                kind: 1,
                stop_unknown: false,
            }));
        }
        if k < 4 {
            assert!(engine.take(Event::Finish(stream)));
        } else {
            assert!(engine.take(Event::Reset {
                stream,
                error: Error::NoError,
            }));
        }
        let chosen = engine.drive(Opportunity::Service);
        assert!(matches!(chosen, Some(Event::RetireStream(s)) if s == stream));
        assert!(engine.take(chosen.unwrap()));
    }
}

/// FIN on a request stream before its HEADERS cancels it with
/// H3_REQUEST_INCOMPLETE; with the dynamic table in use the decoder owes a
/// Stream Cancellation, so a service turn asks for the decoder stream and
/// its opening sends the cancellation after the stream type.
#[test]
fn request_fin_cancels_and_owes_stream_cancellation() {
    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(Event::Finish(0)));
    let commands = lower_all(&mut engine);
    assert!(commands.iter().any(|c| matches!(
        c,
        Lower::Reset {
            stream: 0,
            error: Error::RequestIncomplete
        }
    )));
    let notes = upper_all(&mut engine);
    assert!(notes.iter().any(|u| matches!(
        u,
        Upper::Cancelled {
            stream: 0,
            error: Error::RequestIncomplete,
            ..
        }
    )));
    // A second FIN changes nothing: the receiving half already ended.
    assert!(engine.take(Event::Finish(0)));
    assert!(lower_all(&mut engine).is_empty());
    assert!(upper_all(&mut engine).is_empty());
    let turn = engine.drive(Opportunity::Service);
    assert!(matches!(turn, Some(Event::SendOpportunity)));
    assert!(engine.take(turn.unwrap()));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 7 }));
    let commands = lower_all(&mut engine);
    let cancel = commands.iter().position(|c| {
        matches!(
            c,
            Lower::StreamCancel {
                decoder: 7,
                stream: 0
            }
        )
    });
    let prefix = commands
        .iter()
        .position(|c| matches!(c, Lower::Prefix { stream: 7, .. }));
    assert!(prefix.is_some() && cancel.is_some() && prefix < cancel);
    // The row ended both halves and was told; the service turn retires it.
    let chosen = engine.drive(Opportunity::Service);
    assert!(matches!(chosen, Some(Event::RetireStream(0))));
}

fn section(stream: u64, encoded: u64) -> Event {
    Event::SectionRequired {
        stream,
        push: None,
        encoded,
    }
}

/// RFC 9204 sections 2.1.2 and 4.5.1.1 and RFC 9114 section 7.1: a
/// section's Required Insert Count is reconstructed when it arrives; one
/// section at a time per stream; a count no encoder could send, a blocked
/// stream past the limit, and FIN inside a section each close.
#[test]
fn sections_begin_block_and_truncate() {
    // A table of 4096 octets holds 128 entries: encoded counts above 256
    // name no count, and 2 names a count of 1, which blocks.
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(Event::PeerOpen(4)));
    let _ = lower_all(&mut engine);
    assert!(engine.take(section(0, 2)));
    // One section at a time: the second waits with the provider.
    let before = show(&mut engine);
    assert!(!engine.take(section(0, 0)));
    assert_eq!(show(&mut engine), before);
    // A second blocked stream is one more than the local settings allow.
    assert!(engine.take(section(4, 2)));
    assert!(closed_with(&mut engine, Error::Decompression));

    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(section(0, 257)));
    assert!(closed_with(&mut engine, Error::Decompression));

    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(Event::PeerOpen(4)));
    // Static references only: nothing blocks, so both streams begin.
    assert!(engine.take(section(0, 0)));
    assert!(engine.take(section(4, 0)));
    let _ = upper_all(&mut engine);
    assert!(engine.take(Event::Finish(0)));
    assert!(closed_with(&mut engine, Error::Frame));
}

fn prefix(stream: u64, encoded: u64, sign: bool, delta_base: u64) -> Event {
    Event::SectionPrefix {
        stream,
        push: None,
        prefix: Prefix {
            insert_count: encoded,
            sign,
            delta_base,
        },
    }
}

/// RFC 9204 sections 2.2.1 and 4.5.1.2: the rest of a prefix continues the
/// section begun, once it is not blocked; a Base below zero closes.
#[test]
fn section_prefix_continues_the_section() {
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    let _ = lower_all(&mut engine);
    // No section begun: nothing to continue.
    assert!(!engine.take(prefix(0, 0, false, 0)));
    assert!(engine.take(section(0, 0)));
    // Another section's count, or the wrong kind of frame: refused.
    let before = show(&mut engine);
    assert!(!engine.take(prefix(0, 1, false, 0)));
    assert!(!engine.take(Event::SectionPrefix {
        stream: 0,
        push: Some(0),
        prefix: Prefix {
            insert_count: 0,
            sign: false,
            delta_base: 0,
        },
    }));
    assert_eq!(show(&mut engine), before);
    // Base 0 + 5: the section holds its whole prefix, once.
    assert!(engine.take(prefix(0, 0, false, 5)));
    assert!(!engine.take(prefix(0, 0, false, 5)));
    assert_eq!(show(&mut engine), before);

    // A blocked count waits for its inserts.
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    let _ = lower_all(&mut engine);
    assert!(engine.take(section(0, 2)));
    let before = show(&mut engine);
    assert!(!engine.take(prefix(0, 2, false, 0)));
    assert_eq!(show(&mut engine), before);

    // Sign set with Delta Base 0 against count 0: Base -1.
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(section(0, 0)));
    assert!(engine.take(prefix(0, 0, true, 0)));
    assert!(closed_with(&mut engine, Error::Decompression));
}

/// RFC 9114 section 4.2.2: a request whose field section passes the
/// advertised limit gets a 431 response, FIN and STOP_SENDING, and the
/// stream ends both halves. A size within the limit, or below one field
/// line's 32, names no oversized section.
#[test]
fn section_too_large_answers_431() {
    let too_large = |minimum| Event::SectionTooLarge { stream: 0, minimum };
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    let _ = lower_all(&mut engine);
    // No section begun, or only its count: refused.
    assert!(!engine.take(too_large(101)));
    assert!(engine.take(section(0, 0)));
    assert!(!engine.take(too_large(101)));
    assert!(engine.take(prefix(0, 0, false, 0)));
    let before = show(&mut engine);
    // Within the limit of 100: refused.
    assert!(!engine.take(too_large(100)));
    assert_eq!(show(&mut engine), before);
    assert!(engine.take(too_large(101)));
    let commands = lower_all(&mut engine);
    assert!(matches!(
        commands.as_slice(),
        [
            Lower::Status {
                stream: 0,
                status: Status::FieldsTooLarge
            },
            Lower::Finish(0),
            Lower::Stop {
                stream: 0,
                error: Error::NoError
            }
        ]
    ));
    // The stream no longer receives.
    assert!(!engine.take(too_large(101)));
    assert!(!engine.take(section(0, 0)));

    let mut small = config(Role::Server);
    small.field_max = 10;
    let mut engine = Engine::new(small, ESTABLISHED).expect("valid configuration");
    assert!(engine.take(Event::SendOpportunity));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 3 }));
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(section(0, 0)));
    assert!(engine.take(prefix(0, 0, false, 0)));
    assert!(!engine.take(too_large(31)));
    assert!(engine.take(too_large(32)));
}

/// RFC 9000 section 3.3: a stream that was reset carries no more frames, so
/// a request the client stopped gets no 431; the server only stops reading.
#[test]
fn section_too_large_on_a_reset_stream_sends_no_response() {
    let mut engine = started(Role::Server, 3);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(section(0, 0)));
    assert!(engine.take(prefix(0, 0, false, 0)));
    assert!(engine.take(Event::Stop {
        stream: 0,
        error: Error::RequestCancelled,
    }));
    let commands = lower_all(&mut engine);
    assert!(matches!(
        commands.last(),
        Some(Lower::Reset { stream: 0, .. })
    ));
    assert!(engine.take(Event::SectionTooLarge {
        stream: 0,
        minimum: 101,
    }));
    assert!(matches!(
        lower_all(&mut engine).as_slice(),
        [Lower::Stop {
            stream: 0,
            error: Error::NoError
        }]
    ));
    assert!(!engine.take(section(0, 0)));
}

/// RESET_STREAM on a request stream tells the application the request was
/// aborted and leaves the response half open.
#[test]
fn request_reset_aborts_and_keeps_response_half() {
    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert!(engine.take(Event::PeerOpen(4)));
    assert!(engine.take(Event::Reset {
        stream: 4,
        error: Error::RequestCancelled,
    }));
    assert!(
        upper_all(&mut engine)
            .iter()
            .any(|u| matches!(u, Upper::RequestAborted(4)))
    );
    assert!(engine.take(Event::Stop {
        stream: 4,
        error: Error::RequestCancelled,
    }));
    assert!(
        lower_all(&mut engine)
            .iter()
            .any(|c| matches!(c, Lower::Reset { stream: 4, .. }))
    );
}

#[test]
fn server_stops_reading_a_request_once() {
    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert!(engine.take(Event::PeerOpen(4)));
    assert!(engine.take(Event::StopReading(4)));
    let commands = lower_all(&mut engine);
    assert!(commands.iter().any(|c| matches!(
        c,
        Lower::Stop {
            stream: 4,
            error: Error::NoError
        }
    )));
    assert_eq!(engine.handle(Event::StopReading(4)), Err(Refusal::Invalid));
    assert_eq!(engine.handle(Event::StopReading(8)), Err(Refusal::Invalid));
    let mut client = started(Role::Client, 2);
    assert_eq!(client.handle(Event::StopReading(0)), Err(Refusal::Invalid));
}

#[test]
fn server_rejects_a_request_once() {
    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert!(engine.take(Event::PeerOpen(4)));
    assert_eq!(
        engine.handle(Event::CancelRequest {
            stream: 4,
            error: Error::RequestCancelled,
        }),
        Err(Refusal::Invalid)
    );
    let reject = Event::CancelRequest {
        stream: 4,
        error: Error::RequestRejected,
    };
    assert!(engine.take(reject));
    let commands = lower_all(&mut engine);
    assert!(commands.iter().any(|c| matches!(
        c,
        Lower::Reset {
            stream: 4,
            error: Error::RequestRejected
        }
    )));
    assert!(commands.iter().any(|c| matches!(
        c,
        Lower::Stop {
            stream: 4,
            error: Error::RequestRejected
        }
    )));
    let notices = upper_all(&mut engine);
    assert_eq!(
        notices
            .iter()
            .filter(|u| matches!(
                u,
                Upper::Cancelled {
                    stream: 4,
                    retry: true,
                    ..
                }
            ))
            .count(),
        1
    );
    assert!(engine.take(reject));
    assert!(lower_all(&mut engine).is_empty());
    assert!(upper_all(&mut engine).is_empty());
}

/// RFC 9114 section 4.1.1: H3_REQUEST_REJECTED is for a request that was not
/// processed. One already answered is not reported as cancelled.
#[test]
fn an_answered_request_is_not_rejected() {
    let cancel = Event::CancelRequest {
        stream: 0,
        error: Error::RequestRejected,
    };
    for reject in [cancel, Event::SendGoaway(0)] {
        let mut engine = started(Role::Server, 3);
        assert!(engine.take(Event::PeerOpen(0)));
        assert!(engine.take(section(0, 0)));
        assert!(engine.take(prefix(0, 0, false, 0)));
        assert!(engine.take(Event::SectionTooLarge {
            stream: 0,
            minimum: 101,
        }));
        assert!(engine.take(reject));
        assert!(upper_all(&mut engine).is_empty());
    }
}

/// Before the control stream exists, a lower opportunity offers the
/// leading stream requests and stream frames; the control stream's type
/// and SETTINGS follow its opening.
#[test]
fn lower_opportunity_before_control() {
    let mut engine = Engine::new(config(Role::Client), ESTABLISHED).unwrap();
    assert!(engine.take(Event::SendOpportunity));
    assert!(engine.take(Event::PeerOpen(3)));
    assert!(engine.take(Event::Prefix {
        stream: 3,
        kind: 0x21,
        stop_unknown: true,
    }));
    let offered = engine.drive(Opportunity::Lower(10));
    assert!(matches!(offered, Some(Event::Drain { lower: 2, upper: 0 })));
    let request = match engine.pop_lower() {
        Some(Lower::RequestOpen(request)) => request,
        other => panic!("{other:?}"),
    };
    assert!(matches!(
        engine.pop_lower(),
        Some(Lower::Stop { stream: 3, .. })
    ));
    assert!(engine.drive(Opportunity::Lower(10)).is_none());
    assert!(engine.take(Event::Opened { request, stream: 2 }));
    // The control stream's type and SETTINGS.
    let offered = engine.drive(Opportunity::Lower(10));
    assert!(matches!(offered, Some(Event::Drain { lower: 2, upper: 0 })));
}

/// An application call with a transition but no room is busy, one with
/// no transition is invalid, and a provider event without room waits;
/// none changes anything.
#[test]
fn refusals_say_why() {
    let mut small = config(Role::Client);
    small.capacity.lower = 1;
    let mut engine = Engine::new(small, ESTABLISHED).unwrap();
    assert_eq!(
        engine.handle(Event::OpenQpack(Critical::Encoder)),
        Err(Refusal::Invalid)
    );
    assert!(engine.take(Event::SendOpportunity));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 2 }));
    assert!(engine.take(Event::OpenQpack(Critical::Decoder)));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 6 }));
    assert!(engine.take(Event::Allocate(Direction::Bidi)));
    assert_eq!(
        engine.handle(Event::Allocate(Direction::Uni)),
        Err(Refusal::Busy)
    );
    let mut full = config(Role::Client);
    full.capacity.upper = full.field_max + 2;
    let mut engine = Engine::new(full, ESTABLISHED).unwrap();
    for _ in 0..full.capacity.upper {
        assert!(engine.take(Event::ServiceUnavailable));
    }
    let before = format!("{:?}", engine.upper_at(0));
    assert_eq!(
        engine.handle(Event::TransportClosed(CloseCause::IdleTimeout)),
        Err(Refusal::Pending)
    );
    assert!(!engine.is_closed());
    assert_eq!(before, format!("{:?}", engine.upper_at(0)));
    // The notification slots run out while charge is left.
    let mut slots = config(Role::Client);
    slots.capacity.upper_items = 2;
    let mut engine = Engine::new(slots, ESTABLISHED).unwrap();
    assert!(engine.take(Event::ServiceUnavailable));
    assert!(engine.take(Event::ServiceUnavailable));
    assert_eq!(
        engine.handle(Event::TransportClosed(CloseCause::IdleTimeout)),
        Err(Refusal::Pending)
    );
    assert!(!engine.is_closed());
    // So do the application command slots, while mandatory work goes on.
    let mut slots = config(Role::Client);
    slots.capacity.lower_items = 1;
    let mut engine = Engine::new(slots, ESTABLISHED).unwrap();
    assert!(engine.take(Event::SendOpportunity));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 2 }));
    assert!(engine.take(Event::OpenQpack(Critical::Decoder)));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 6 }));
    assert!(engine.take(Event::Allocate(Direction::Bidi)));
    assert_eq!(
        engine.handle(Event::Allocate(Direction::Uni)),
        Err(Refusal::Busy)
    );
    assert!(engine.take(Event::OpenQpack(Critical::Encoder)));
}

/// `new` refuses a configuration the types cannot hold or whose capacity
/// is below the spec's floor. The queues are sized by item counts, not by
/// charge: a large octet budget needs no more slots.
#[test]
fn capacity_must_fit_and_meet_the_floor() {
    let mut low = config(Role::Server);
    low.capacity.mandatory = low.settings_count + 8;
    assert!(Engine::new(low, ESTABLISHED).is_none());
    let mut big = config(Role::Server);
    big.capacity.lower_items = 41;
    assert!(Engine::new(big, ESTABLISHED).is_none());
    let mut big = config(Role::Server);
    big.capacity.upper_items = 129;
    assert!(Engine::new(big, ESTABLISHED).is_none());
    let mut few = config(Role::Server);
    few.capacity.upper_items = 1;
    assert!(Engine::new(few, ESTABLISHED).is_none());
    // The floor holds one request open: no application room is refused.
    let mut closed = config(Role::Client);
    closed.capacity.lower = 0;
    assert!(Engine::new(closed, ESTABLISHED).is_none());
    let mut closed = config(Role::Client);
    closed.capacity.lower_items = 0;
    assert!(Engine::new(closed, ESTABLISHED).is_none());
    let mut least = config(Role::Client);
    least.capacity.lower = 1;
    least.capacity.lower_items = 1;
    let mut engine = Engine::new(least, ESTABLISHED).unwrap();
    assert!(engine.take(Event::SendOpportunity));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 2 }));
    assert!(engine.take(Event::OpenQpack(Critical::Decoder)));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 6 }));
    assert!(engine.take(Event::Allocate(Direction::Bidi)));
    assert_eq!(
        engine.handle(Event::Allocate(Direction::Uni)),
        Err(Refusal::Busy)
    );
    let mut octets = config(Role::Server);
    octets.field_max = 16384;
    octets.capacity.lower = 1 << 20;
    octets.capacity.upper = 16386;
    assert!(Engine::new(octets, ESTABLISHED).is_some());
    let mut rows = config(Role::Server);
    rows.max_bidirectional = 200;
    assert!(Engine::new(rows, ESTABLISHED).is_none());
}

/// A client whose control stream is open on 2 and whose peer control
/// stream 3 is typed.
fn peer_control() -> Engine {
    let mut engine = started(Role::Client, 2);
    lower_all(&mut engine);
    assert!(engine.take(Event::PeerOpen(3)));
    assert!(engine.take(Event::Prefix {
        stream: 3,
        kind: 0,
        stop_unknown: false,
    }));
    engine
}

fn settings(table: u64) -> PeerFrame {
    PeerFrame::Settings(SettingsFrame {
        values: PeerSettings {
            fields: Some(16384),
            table,
            blocked: 0,
        },
        reserved: false,
        distinct: true,
    })
}

fn frame(stream: u64, frame: PeerFrame) -> Event {
    Event::Frame {
        stream,
        frame,
        reject_duplicates: true,
    }
}

/// RFC 9114 sections 6.2.1 and 7.2.4: SETTINGS comes first on the control
/// stream, and only once.
#[test]
fn settings_come_first_and_once() {
    let mut engine = peer_control();
    assert!(engine.take(frame(3, PeerFrame::Goaway(0))));
    assert!(closed_with(&mut engine, Error::MissingSettings));

    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    assert!(!engine.is_closed());
    assert!(engine.take(frame(3, settings(0))));
    assert!(closed_with(&mut engine, Error::FrameUnexpected));
}

/// RFC 9114 sections 4.1, 6.2.1 and 7.2.1: DATA on the control stream is
/// H3_MISSING_SETTINGS before SETTINGS and H3_FRAME_UNEXPECTED after; DATA
/// on a request before its HEADERS is H3_FRAME_UNEXPECTED; DATA on a stream
/// the frame reader does not read, or past the varint range, is refused.
#[test]
fn data_before_its_place_closes() {
    let data = |stream| Event::DataChunk { stream, length: 5 };
    let mut engine = peer_control();
    assert!(engine.take(data(3)));
    assert!(closed_with(&mut engine, Error::MissingSettings));

    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    assert!(engine.take(data(3)));
    assert!(closed_with(&mut engine, Error::FrameUnexpected));

    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(!engine.take(Event::DataChunk {
        stream: 0,
        length: VARINT_MAX + 1,
    }));
    assert!(!engine.take(data(4)));
    assert!(engine.take(Event::PeerOpen(2)));
    assert!(!engine.take(data(2)));
    assert!(!engine.is_closed());
    assert!(engine.take(data(0)));
    assert!(closed_with(&mut engine, Error::FrameUnexpected));
}

/// RFC 9114 section 7.2.4.1: a setting HTTP/2 reserved closes with
/// H3_SETTINGS_ERROR, and so does a repeated one when the reader rejects
/// duplicates.
#[test]
fn reserved_or_repeated_settings_close() {
    for (reserved, distinct) in [(true, true), (false, false)] {
        let mut engine = peer_control();
        let values = PeerSettings {
            fields: None,
            table: 0,
            blocked: 0,
        };
        let entries = SettingsFrame {
            values,
            reserved,
            distinct,
        };
        assert!(engine.take(frame(3, PeerFrame::Settings(entries))));
        assert!(closed_with(&mut engine, Error::Settings));
    }
}

/// RFC 9114 sections 5.2 and 7.2.6: a GOAWAY is reported, its bound never
/// grows, a client's bound is a request stream, and no request opens after
/// it.
#[test]
fn goaway_bounds_shrink_and_stop_requests() {
    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    assert!(engine.take(Event::Allocate(Direction::Bidi)));
    assert!(engine.take(frame(3, PeerFrame::Goaway(8))));
    assert!(
        upper_all(&mut engine)
            .iter()
            .any(|u| matches!(u, Upper::Goaway(8)))
    );
    assert!(engine.take(frame(3, PeerFrame::Goaway(4))));
    assert!(!engine.is_closed());
    assert!(engine.take(frame(3, PeerFrame::Goaway(8))));
    assert!(closed_with(&mut engine, Error::Id));

    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    assert!(engine.take(frame(3, PeerFrame::Goaway(5))));
    assert!(closed_with(&mut engine, Error::Id));
}

/// A peer GOAWAY stops new requests (RFC 9114 section 5.2).
#[test]
fn no_request_after_goaway() {
    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    assert!(engine.take(frame(3, PeerFrame::Goaway(0))));
    assert!(!engine.take(Event::Allocate(Direction::Bidi)));
}

/// RFC 9114 section 7.2.7: MAX_PUSH_ID from a server is unexpected.
/// Section 7.2.8: an unknown frame type is ignored and counted, a reserved
/// one closes.
#[test]
fn push_limits_and_unknown_frames() {
    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    assert!(engine.take(frame(
        3,
        PeerFrame::Unknown {
            kind: 0x21,
            length: 10
        }
    )));
    assert!(!engine.is_closed());
    assert!(engine.take(frame(3, PeerFrame::MaxPushId(4))));
    assert!(closed_with(&mut engine, Error::FrameUnexpected));

    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    assert!(engine.take(frame(
        3,
        PeerFrame::Unknown {
            kind: 0x2,
            length: 0
        }
    )));
    assert!(closed_with(&mut engine, Error::FrameUnexpected));
}

/// RFC 9114 sections 4.6, 7.2.3 and 7.2.7: only a client with its control
/// stream open sends MAX_PUSH_ID; the maximum never shrinks and allows no
/// more pushes than the client may remember. CANCEL_PUSH for an allowed
/// push ID is remembered once, first seen when it arrived; one with no
/// MAX_PUSH_ID allowing it is H3_ID_ERROR.
#[test]
fn push_ids_allowed_then_cancelled() {
    let mut engine = Engine::new(config(Role::Client), ESTABLISHED).unwrap();
    assert_eq!(engine.handle(Event::IncreasePush(0)), Err(Refusal::Invalid));
    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert_eq!(engine.handle(Event::IncreasePush(0)), Err(Refusal::Invalid));

    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    assert!(engine.take(frame(3, PeerFrame::CancelPush(0))));
    assert!(closed_with(&mut engine, Error::Id));

    let mut engine = peer_control();
    assert!(engine.take(frame(3, settings(0))));
    let remembered = config(Role::Client).maximum_remembered_pushes;
    assert_eq!(
        engine.handle(Event::IncreasePush(remembered)),
        Err(Refusal::Invalid)
    );
    assert!(engine.take(Event::IncreasePush(5)));
    assert!(matches!(
        lower_all(&mut engine)[..],
        [Lower::MaxPushId { stream: 2, push: 5 }]
    ));
    assert_eq!(engine.handle(Event::IncreasePush(4)), Err(Refusal::Invalid));
    assert!(engine.take(Event::IncreasePush(5)));
    assert!(engine.take(Event::Tick(7)));
    assert!(engine.take(frame(3, PeerFrame::CancelPush(5))));
    assert!(engine.take(Event::Tick(9)));
    assert!(engine.take(frame(3, PeerFrame::CancelPush(2))));
    assert!(engine.take(frame(3, PeerFrame::CancelPush(5))));
    assert!(!engine.is_closed());
    assert_eq!(engine.pushes.len(), 2);
    let first = engine.pushes.get(0);
    assert!((engine.pushes.id(0) == 5) & first.cancelled & (first.first_seen == 7));
    assert_eq!(engine.pushes.id(1), 2);
    assert_eq!(engine.handle(Event::Excessive), Err(Refusal::Pending));
    assert!(engine.take(frame(3, PeerFrame::CancelPush(6))));
    assert!(closed_with(&mut engine, Error::Id));
}

/// No frame is read on a stream that is not framed, and a defined frame
/// type cannot arrive as an unknown one.
#[test]
fn frames_need_a_framed_stream() {
    let mut engine = peer_control();
    assert!(!engine.take(frame(7, settings(0))));
    assert!(!engine.take(frame(
        3,
        PeerFrame::Unknown {
            kind: 0x7,
            length: 1
        }
    )));
    assert!(!engine.take(frame(3, settings(1 << 62))));
    assert!(!engine.is_closed());
    assert!(engine.take(frame(3, settings((1 << 62) - 1))));
    assert!(!engine.is_closed());
}

/// RFC 9114 sections 5.2 and 7.2.6: a local GOAWAY needs the control
/// stream; a server's bound is a client-initiated bidirectional stream ID,
/// and a bound never grows.
#[test]
fn local_goaway_bounds() {
    let mut engine = Engine::new(config(Role::Server), ESTABLISHED).unwrap();
    assert_eq!(engine.handle(Event::SendGoaway(0)), Err(Refusal::Invalid));
    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert_eq!(engine.handle(Event::SendGoaway(6)), Err(Refusal::Invalid));
    assert_eq!(
        engine.handle(Event::SendGoaway(1 << 62)),
        Err(Refusal::Invalid)
    );
    assert!(engine.take(Event::SendGoaway(8)));
    assert!(matches!(
        lower_all(&mut engine)[..],
        [Lower::Goaway {
            stream: 3,
            bound: 8
        }]
    ));
    assert_eq!(engine.handle(Event::SendGoaway(12)), Err(Refusal::Invalid));
    assert!(engine.take(Event::SendGoaway(4)));
    assert!(engine.take(Event::SendGoaway(4)));

    let mut engine = started(Role::Client, 2);
    let _ = lower_all(&mut engine);
    assert!(engine.take(Event::SendGoaway(7)));
    assert!(matches!(
        lower_all(&mut engine)[..],
        [Lower::Goaway {
            stream: 2,
            bound: 7
        }]
    ));
}

/// A server's GOAWAY rejects the requests at or above its bound, and the
/// ones that arrive later; after the rest end, the connection closes with
/// H3_NO_ERROR (RFC 9114 sections 5.2 and 8).
#[test]
fn server_goaway_rejects_then_closes() {
    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(Event::PeerOpen(4)));
    assert!(engine.take(Event::PeerOpen(8)));
    assert_eq!(engine.handle(Event::GracefulClose), Err(Refusal::Invalid));
    assert!(engine.take(Event::SendGoaway(4)));
    let commands = lower_all(&mut engine);
    let rejected = |stream: u64| {
        commands.iter().any(|c| {
            matches!(c, Lower::Reset { stream: s, error: Error::RequestRejected } if *s == stream)
        }) && commands.iter().any(|c| {
            matches!(c, Lower::Stop { stream: s, error: Error::RequestRejected } if *s == stream)
        })
    };
    assert!(matches!(
        commands[0],
        Lower::Goaway {
            stream: 3,
            bound: 4
        }
    ));
    assert!(!rejected(0));
    assert!(rejected(4));
    assert!(rejected(8));
    let notices = upper_all(&mut engine);
    assert_eq!(notices.len(), 2);
    assert!(engine.take(Event::PeerOpen(12)));
    let commands = lower_all(&mut engine);
    assert!(commands.iter().any(|c| matches!(
        c,
        Lower::Reset {
            stream: 12,
            error: Error::RequestRejected
        }
    )));
    assert!(matches!(
        upper_all(&mut engine)[..],
        [Upper::Cancelled {
            stream: 12,
            retry: true,
            ..
        }]
    ));
    // Request 0 is still open both ways.
    assert_eq!(engine.handle(Event::GracefulClose), Err(Refusal::Invalid));
    assert!(engine.take(Event::CancelRequest {
        stream: 0,
        error: Error::RequestRejected,
    }));
    let _ = lower_all(&mut engine);
    let _ = upper_all(&mut engine);
    assert!(engine.take(Event::GracefulClose));
    assert!(engine.is_closed());
    assert!(matches!(
        lower_all(&mut engine)[..],
        [Lower::Close(Error::NoError)]
    ));
}

/// A decoder-stream instruction from the peer (RFC 9204 section 4.4): the
/// engine never inserts, so a Stream Cancellation changes nothing while a
/// Section Acknowledgment or an Insert Count Increment closes the
/// connection with H3_QPACK_DECODER_STREAM_ERROR; on any other stream the
/// instruction has no step.
#[test]
fn decoder_instructions() {
    let typed = || {
        let mut engine = peer_control();
        assert!(engine.take(Event::PeerOpen(7)));
        assert!(engine.take(Event::Prefix {
            stream: 7,
            kind: 3,
            stop_unknown: false,
        }));
        engine
    };
    let mut engine = typed();
    let before = format!("{:?}", engine.lower_at(0));
    assert!(engine.take(Event::Decoder {
        stream: 7,
        instruction: DecoderInstruction::StreamCancel(0),
    }));
    assert!(!engine.is_closed());
    assert_eq!(before, format!("{:?}", engine.lower_at(0)));
    assert_eq!(
        engine.handle(Event::Decoder {
            stream: 3,
            instruction: DecoderInstruction::StreamCancel(0),
        }),
        Err(Refusal::Pending)
    );
    for instruction in [
        DecoderInstruction::SectionAck(0),
        DecoderInstruction::InsertCountIncrement(1),
        DecoderInstruction::InsertCountIncrement(0),
    ] {
        let mut engine = typed();
        assert!(engine.take(Event::Decoder {
            stream: 7,
            instruction,
        }));
        assert!(engine.is_closed());
        assert!(closed_with(&mut engine, Error::DecoderStream));
    }
}

/// Instructions on the peer's encoder stream (RFC 9204 sections 3.2.3 and
/// 4.3): a capacity up to the advertised 4096 is taken and changes no
/// output; a larger one, or a Duplicate into the empty table, closes with
/// QPACK_ENCODER_STREAM_ERROR; on a stream that is not an encoder stream
/// the instruction has no step. With no dynamic table advertised every
/// instruction closes.
/// `encode` (RFC 9204 sections 3.2.3 and 4.3): with the local encoder
/// stream open, Set Dynamic Table Capacity up to the peer's maximum goes out
/// on that stream as an application command. Past the maximum, a Duplicate
/// (the table holds no entry), no encoder stream, or a peer maximum of zero
/// have no step: invalid, nothing changes.
#[test]
fn encode_set_capacity() {
    let open = |table: u64| {
        let setup = Setup {
            early_attempted: true,
            early_accepted: false,
            remembered: PeerSettings {
                fields: None,
                table,
                blocked: 0,
            },
        };
        let mut engine = Engine::new(config(Role::Client), setup).unwrap();
        assert_eq!(
            engine.handle(Event::Encode(EncoderInstruction::SetCapacity(0))),
            Err(Refusal::Invalid)
        );
        assert!(engine.take(Event::SendOpportunity));
        let request = request_in(&lower_all(&mut engine));
        assert!(engine.take(Event::Opened { request, stream: 2 }));
        assert!(engine.take(Event::OpenQpack(Critical::Encoder)));
        let request = request_in(&lower_all(&mut engine));
        assert!(engine.take(Event::Opened { request, stream: 6 }));
        lower_all(&mut engine);
        engine
    };
    let mut engine = open(100);
    for capacity in [100, 0, 64] {
        assert!(engine.take(Event::Encode(EncoderInstruction::SetCapacity(capacity))));
        let out = lower_all(&mut engine);
        assert_eq!(out.len(), 1);
        assert!(matches!(
            out[0],
            Lower::Encoder {
                stream: 6,
                instruction: EncoderInstruction::SetCapacity(c),
            } if c == capacity
        ));
    }
    for instruction in [
        EncoderInstruction::SetCapacity(101),
        EncoderInstruction::Duplicate(0),
    ] {
        let before = show(&mut engine);
        assert_eq!(
            engine.handle(Event::Encode(instruction)),
            Err(Refusal::Invalid)
        );
        assert_eq!(before, show(&mut engine));
    }
    let mut engine = open(0);
    assert_eq!(
        engine.handle(Event::Encode(EncoderInstruction::SetCapacity(0))),
        Err(Refusal::Invalid)
    );
}

#[test]
fn encoder_instructions() {
    let typed = |table: u64| {
        let mut engine = Engine::new(
            Config {
                table_capacity_bytes: table,
                decoder_required: table != 0,
                ..config(Role::Client)
            },
            ESTABLISHED,
        )
        .unwrap();
        assert!(engine.take(Event::PeerOpen(3)));
        assert!(engine.take(Event::PeerOpen(7)));
        assert!(engine.take(Event::Prefix {
            stream: 7,
            kind: 2,
            stop_unknown: false,
        }));
        engine
    };
    let mut engine = typed(4096);
    let before = format!("{:?}", engine.lower_at(0));
    for capacity in [0, 4096, 100] {
        assert!(engine.take(Event::Encoder {
            stream: 7,
            instruction: EncoderInstruction::SetCapacity(capacity),
        }));
        assert!(!engine.is_closed());
    }
    assert_eq!(before, format!("{:?}", engine.lower_at(0)));
    assert_eq!(
        engine.handle(Event::Encoder {
            stream: 3,
            instruction: EncoderInstruction::SetCapacity(0),
        }),
        Err(Refusal::Pending)
    );
    for (table, instruction) in [
        (4096, EncoderInstruction::SetCapacity(4097)),
        (4096, EncoderInstruction::SetCapacity(u64::MAX)),
        (4096, EncoderInstruction::Duplicate(0)),
        (0, EncoderInstruction::SetCapacity(0)),
    ] {
        let mut engine = typed(table);
        assert!(engine.take(Event::Encoder {
            stream: 7,
            instruction,
        }));
        assert!(closed_with(&mut engine, Error::EncoderStream));
    }
}

/// The application sends owed Stream Cancellations one at a time, in any
/// order; nothing that is not owed goes out (RFC 9204 section 4.4).
#[test]
fn owed_feedback_goes_one_at_a_time() {
    let cancel = |stream| Event::Feedback(DecoderInstruction::StreamCancel(stream));
    let mut engine = started(Role::Server, 3);
    let _ = lower_all(&mut engine);
    assert!(engine.take(Event::PeerOpen(0)));
    assert!(engine.take(Event::Finish(0)));
    // No decoder stream yet: nothing can be sent.
    assert_eq!(engine.handle(cancel(0)), Err(Refusal::Invalid));
    assert!(engine.take(Event::SendOpportunity));
    let request = request_in(&lower_all(&mut engine));
    assert!(engine.take(Event::Opened { request, stream: 7 }));
    let _ = lower_all(&mut engine);
    for stream in [4, 8] {
        assert!(engine.take(Event::PeerOpen(stream)));
        assert!(engine.take(Event::Finish(stream)));
    }
    let _ = lower_all(&mut engine);
    let _ = upper_all(&mut engine);
    for refused in [
        cancel(12),
        cancel(0),
        Event::Feedback(DecoderInstruction::SectionAck(4)),
        Event::Feedback(DecoderInstruction::InsertCountIncrement(1)),
    ] {
        let before = show(&mut engine);
        assert_eq!(engine.handle(refused), Err(Refusal::Invalid));
        assert_eq!(before, show(&mut engine));
    }
    assert!(engine.take(cancel(8)));
    let sent = lower_all(&mut engine);
    assert!(matches!(
        sent.as_slice(),
        [Lower::StreamCancel {
            decoder: 7,
            stream: 8
        }]
    ));
    assert_eq!(engine.handle(cancel(8)), Err(Refusal::Invalid));
    assert!(engine.take(Event::SendOpportunity));
    let flushed = lower_all(&mut engine);
    assert!(matches!(
        flushed.as_slice(),
        [Lower::StreamCancel {
            decoder: 7,
            stream: 4
        }]
    ));
}

#[test]
fn a_fork_keeps_the_pending_control_stream_open() {
    let mut original = Engine::new(config(Role::Client), ESTABLISHED).expect("valid configuration");
    assert!(original.take(Event::SendOpportunity));
    let mut fork = original.clone();

    for engine in [&mut original, &mut fork] {
        let request = request_in(&lower_all(engine));
        assert_eq!(request.ticket, Critical::Control.ticket());
        assert!(engine.take(Event::Opened { request, stream: 2 }));
        assert!(matches!(
            lower_all(engine).as_slice(),
            [
                Lower::Prefix {
                    stream: 2,
                    critical: Critical::Control
                },
                Lower::Settings { stream: 2 }
            ]
        ));
    }
}
