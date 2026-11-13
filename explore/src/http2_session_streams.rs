//! Every transport partition of bounded stream-rule witnesses on Session.
//!
//! These witnesses cover the named reactions and compression continuity. They
//! do not exhaust all four-frame permutations of the retained stream model.

use crate::{Model, StateKey};
use fictionet::stdlib::protocols::http2::{self as h2, ErrorCode, Event, Session, SessionKey};

/// A caller's treatment of events from the other direction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Routing {
    Correct,
    OmitReset,
    OmitRemoteEnd,
    SkipDiscardedBlock,
}

/// Independent protocol witnesses, selected before transport fragmentation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Case {
    EndedData,
    EndedHeaders,
    ResetData,
    ResetHeaders,
    ResetCompression,
    ResetDynamic,
    RetiredHeaders,
    RetiredResetData,
    ResetWatermark,
    InterleavedData,
    InterleavedHeaders,
    WrongContinuation,
    ContinuationAlone,
    ContinuationCompletes,
    Compression,
    PriorityIdle,
    PriorityEven,
    PriorityEnded,
    PriorityLength,
    PrioritySelf,
    PriorityInsideBlock,
    HeadersSelf,
    Push,
    PushIncomplete,
    PushReset,
    TrailersWithoutEnd,
    TrailersEnd,
}

const CASES: [Case; 27] = [
    Case::EndedData,
    Case::EndedHeaders,
    Case::ResetData,
    Case::ResetHeaders,
    Case::ResetCompression,
    Case::ResetDynamic,
    Case::RetiredHeaders,
    Case::RetiredResetData,
    Case::ResetWatermark,
    Case::InterleavedData,
    Case::InterleavedHeaders,
    Case::WrongContinuation,
    Case::ContinuationAlone,
    Case::ContinuationCompletes,
    Case::Compression,
    Case::PriorityIdle,
    Case::PriorityEven,
    Case::PriorityEnded,
    Case::PriorityLength,
    Case::PrioritySelf,
    Case::PriorityInsideBlock,
    Case::HeadersSelf,
    Case::Push,
    Case::PushIncomplete,
    Case::PushReset,
    Case::TrailersWithoutEnd,
    Case::TrailersEnd,
];

/// The production session, pending transport input and protocol observations.
pub struct State {
    session: Session,
    case: Option<Case>,
    input: Vec<u8>,
    offset: usize,
    observed: Vec<Reaction>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    session: SessionKey,
    case: Option<Case>,
    input: Vec<u8>,
    offset: usize,
    observed: Vec<Reaction>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;
    fn key(&self) -> Key {
        Key {
            session: self.session.exploration_key(),
            case: self.case,
            input: self.input.clone(),
            offset: self.offset,
            observed: self.observed.clone(),
        }
    }
    fn clock(&self) -> u8 {
        0
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Reaction {
    Headers {
        stream: u32,
        end: bool,
        dynamic: bool,
    },
    Data,
    Trailers,
    Priority,
    StreamError(ErrorCode),
    Error(ErrorCode),
    Other,
}

impl Reaction {
    fn from(event: Result<Event, h2::Error>) -> Self {
        match event {
            Err(error) => Self::Error(error.code),
            Ok(Event::Headers {
                stream,
                fields,
                end,
            }) => Self::Headers {
                stream,
                end,
                dynamic: fields.iter().any(|(n, v)| n == b"x" && v == b"y"),
            },
            Ok(Event::Data { .. }) => Self::Data,
            Ok(Event::Trailers { .. }) => Self::Trailers,
            Ok(Event::Priority(_)) => Self::Priority,
            Ok(Event::StreamError { error, .. }) => Self::StreamError(error.code),
            Ok(_) => Self::Other,
        }
    }
}

/// One fragment of a selected witness.
#[derive(Clone, Copy, Debug)]
pub enum Choice {
    Select(Case),
    Deliver(usize),
}

/// The particular stream obligation that failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    HalfClosedRemote,
    ServerResetDiscarded,
    BlocksDecoded,
    RetiredStream,
    Interleave,
    ContWithoutBlock,
    Compression,
    PriorityAnyState,
    PriorityMalformed,
    SelfDependentHeaders,
    PushRefused,
    TrailersEnd,
    CompletedBlock,
}

/// The real parser driven by a correct or faulty caller.
pub struct Streams {
    pub routing: Routing,
}

fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let n = payload.len();
    let mut bytes = vec![(n >> 16) as u8, (n >> 8) as u8, n as u8, kind, flags];
    bytes.extend_from_slice(&stream.to_be_bytes());
    bytes.extend_from_slice(payload);
    bytes
}

fn feed(session: &mut Session, bytes: &[u8]) -> Vec<Reaction> {
    assert_eq!(session.push(bytes), bytes.len());
    let mut out = Vec::new();
    while let Some(event) = session.next() {
        out.push(Reaction::from(event));
    }
    out
}

impl Case {
    fn prepare(self, session: &mut Session, routing: Routing) -> Vec<u8> {
        use Case::*;
        let ended = matches!(
            self,
            EndedData | EndedHeaders | RetiredHeaders | PriorityEnded
        );
        let reset = matches!(
            self,
            ResetData
                | ResetHeaders
                | ResetCompression
                | ResetDynamic
                | RetiredResetData
                | ResetWatermark
                | PushReset
        );
        let open = ended || reset || matches!(self, TrailersWithoutEnd | TrailersEnd);
        if open {
            let flags = 4 | u8::from(ended && routing != Routing::OmitRemoteEnd);
            let reactions = feed(session, &frame(1, flags, 1, &[0x82]));
            assert!(matches!(reactions.as_slice(), [Reaction::Headers { .. }]));
        }
        if reset && routing != Routing::OmitReset {
            session.peer_reset(1);
        }
        if matches!(
            self,
            RetiredHeaders | RetiredResetData | ResetWatermark | ResetDynamic
        ) {
            session.retire(1);
        }
        if self == ResetWatermark && routing != Routing::OmitReset {
            session.peer_reset(3);
            session.peer_reset(5);
        }
        if matches!(
            self,
            InterleavedData
                | InterleavedHeaders
                | WrongContinuation
                | ContinuationCompletes
                | PriorityInsideBlock
        ) {
            assert!(feed(session, &frame(1, 0, 1, &[0x82])).is_empty());
        }
        match self {
            EndedData | ResetData | RetiredResetData | ResetWatermark | InterleavedData => {
                frame(0, 0, 1, &[42])
            }
            EndedHeaders | ResetHeaders | RetiredHeaders | InterleavedHeaders
            | TrailersWithoutEnd => frame(1, 4, 1, &[]),
            ResetCompression | Compression => frame(1, 4, 1, &[0x80]),
            ResetDynamic => {
                // Incremental indexing inserts x:y even though stream one is reset.
                let mut bytes = if routing == Routing::SkipDiscardedBlock {
                    Vec::new()
                } else {
                    frame(1, 4, 1, &[0x40, 1, b'x', 1, b'y'])
                };
                bytes.extend(frame(1, 4, 3, &[0xbe]));
                bytes
            }
            WrongContinuation => frame(9, 4, 3, &[]),
            ContinuationAlone | ContinuationCompletes => frame(9, 4, 1, &[]),
            PriorityIdle | PriorityEnded => frame(2, 0, 1, &[0; 5]),
            PriorityEven => frame(2, 0, 2, &[0; 5]),
            PriorityLength | PriorityInsideBlock => frame(2, 0, 1, &[0; 4]),
            PrioritySelf => frame(2, 0, 1, &[0, 0, 0, 1, 0]),
            HeadersSelf => frame(1, 0x24, 1, &[0, 0, 0, 1, 0, 0x82]),
            Push | PushReset => frame(5, 4, 1, &[0, 0, 0, 2]),
            PushIncomplete => frame(5, 0, 1, &[0, 0, 0, 2]),
            TrailersEnd => frame(1, 5, 1, &[]),
        }
    }

    fn expected(self) -> (Vec<Reaction>, Violation) {
        use Case::*;
        use ErrorCode::*;
        let (reaction, property) = match self {
            EndedData | EndedHeaders => (
                Some(Reaction::Error(StreamClosed)),
                Violation::HalfClosedRemote,
            ),
            ResetData | ResetHeaders | RetiredResetData | ResetWatermark => {
                (None, Violation::ServerResetDiscarded)
            }
            ResetCompression | Compression => (
                Some(Reaction::Error(CompressionError)),
                Violation::Compression,
            ),
            ResetDynamic => (
                Some(Reaction::Headers {
                    stream: 3,
                    end: false,
                    dynamic: true,
                }),
                Violation::BlocksDecoded,
            ),
            RetiredHeaders => (
                Some(Reaction::Error(StreamClosed)),
                Violation::RetiredStream,
            ),
            InterleavedData | InterleavedHeaders | WrongContinuation => {
                (Some(Reaction::Error(ProtocolError)), Violation::Interleave)
            }
            ContinuationAlone => (
                Some(Reaction::Error(ProtocolError)),
                Violation::ContWithoutBlock,
            ),
            ContinuationCompletes => (
                Some(Reaction::Headers {
                    stream: 1,
                    end: false,
                    dynamic: false,
                }),
                Violation::CompletedBlock,
            ),
            PriorityIdle | PriorityEven | PriorityEnded => {
                (Some(Reaction::Priority), Violation::PriorityAnyState)
            }
            PriorityLength => (
                Some(Reaction::StreamError(FrameSizeError)),
                Violation::PriorityMalformed,
            ),
            PrioritySelf => (
                Some(Reaction::StreamError(ProtocolError)),
                Violation::PriorityMalformed,
            ),
            PriorityInsideBlock => (
                Some(Reaction::Error(FrameSizeError)),
                Violation::PriorityMalformed,
            ),
            HeadersSelf => (
                Some(Reaction::Error(ProtocolError)),
                Violation::SelfDependentHeaders,
            ),
            Push | PushIncomplete | PushReset => {
                (Some(Reaction::Error(ProtocolError)), Violation::PushRefused)
            }
            TrailersWithoutEnd => (Some(Reaction::Error(ProtocolError)), Violation::TrailersEnd),
            TrailersEnd => (Some(Reaction::Trailers), Violation::TrailersEnd),
        };
        (reaction.into_iter().collect(), property)
    }
}

impl Model for Streams {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        let mut session = Session::client_side(h2::Limits {
            streams: 1,
            ..h2::Limits::default()
        });
        feed(&mut session, h2::PREFACE);
        feed(&mut session, &frame(4, 0, 0, &[]));
        State {
            session,
            case: None,
            input: Vec::new(),
            offset: 0,
            observed: Vec::new(),
        }
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.case.is_none() {
            out.extend(CASES.map(Choice::Select));
        } else if !state.session.is_done() {
            out.extend((1..=state.input.len() - state.offset).map(Choice::Deliver));
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        match choice {
            Choice::Select(case) => {
                state.case = Some(case);
                state.input = case.prepare(&mut state.session, self.routing);
            }
            Choice::Deliver(n) => {
                state.observed.extend(feed(
                    &mut state.session,
                    &state.input[state.offset..state.offset + n],
                ));
                state.offset += n;
            }
        }
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        let Some(case) = state.case else {
            return Ok(());
        };
        let (expected, property) = case.expected();
        let done = state.offset == state.input.len() || state.session.is_done();
        if !expected.starts_with(&state.observed) || (done && expected != state.observed) {
            return Err(property);
        }
        Ok(())
    }
    fn settled(&self, state: &State) -> bool {
        state.case.is_some() && (state.offset == state.input.len() || state.session.is_done())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    const BOUNDS: Bounds = Bounds {
        states: 200_000,
        depth: 64,
    };

    #[test]
    fn stream_reactions_survive_every_transport_partition() {
        let report = explore(
            &Streams {
                routing: Routing::Correct,
            },
            BOUNDS,
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn caller_omissions_fail_the_named_stream_obligation() {
        for (routing, expected) in [
            (Routing::OmitReset, Violation::ServerResetDiscarded),
            (Routing::OmitRemoteEnd, Violation::HalfClosedRemote),
            (Routing::SkipDiscardedBlock, Violation::BlocksDecoded),
        ] {
            let model = Streams { routing };
            let report = explore(&model, BOUNDS);
            let Verdict::Violated { path, violation } = report.verdict else {
                panic!("{report}");
            };
            assert_eq!(violation, expected);
            assert_eq!(model.check(&replay(&model, &path)), Err(expected));
        }
    }
}
