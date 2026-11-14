//! Fragmented flow-control frames through the production HTTP/2 reader.
//!
//! The key includes every reader field, the remaining peer input, and all
//! observations. These parser properties do not replace the connection's
//! window accounting, child credit, SETTINGS acknowledgment, or liveness proofs.

use crate::{Model, StateKey};
use fictionet::stdlib::layer::Chunk;
use fictionet::stdlib::protocols::http2::{
    Begin, Control, DEFAULT_FRAME_SIZE, ErrorCode, ErrorScope, FrameReader, MAX_WINDOW, Read,
};

/// The adapter keeps the reader between transport deliveries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Policy {
    /// Preserve the reader and the announced frame limit.
    Preserve,
    /// A broken adapter loses partial headers on every delivery.
    Restart,
    /// A broken adapter configures a limit smaller than the protocol minimum.
    Undersized,
}

/// A bounded collection of RFC flow-control frame envelopes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Case {
    /// Ordered duplicate initial-window settings and an unknown setting.
    Settings,
    /// A window larger than the protocol permits.
    InitialOverflow,
    /// A frame-size setting below the protocol minimum.
    FrameTooSmall,
    /// A frame-size setting above the wire maximum.
    FrameTooLarge,
    /// ENABLE_PUSH is boolean.
    InvalidPush,
    /// SETTINGS belongs to the connection.
    SettingsOnStream,
    /// SETTINGS entries occupy six bytes each.
    SettingsLength,
    /// A SETTINGS acknowledgment carries no payload.
    AckPayload,
    /// A connection WINDOW_UPDATE cannot grant zero.
    ZeroConnection,
    /// A stream WINDOW_UPDATE cannot grant zero.
    ZeroStream,
    /// The reserved increment bit is excluded from credit.
    ReservedIncrement,
    /// Padded DATA counts the length byte and padding for flow control.
    PaddedData,
    /// Padding with no application body still consumes flow credit.
    PaddingOnly,
    /// A pad length cannot exceed the payload that contains it.
    ExcessPadding,
}

const CASES: [Case; 14] = [
    Case::Settings,
    Case::InitialOverflow,
    Case::FrameTooSmall,
    Case::FrameTooLarge,
    Case::InvalidPush,
    Case::SettingsOnStream,
    Case::SettingsLength,
    Case::AckPayload,
    Case::ZeroConnection,
    Case::ZeroStream,
    Case::ReservedIncrement,
    Case::PaddedData,
    Case::PaddingOnly,
    Case::ExcessPadding,
];

/// Complete observable semantics of these frames, independent of fragmentation.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Observed {
    settings: Vec<(u16, u32)>,
    credit: Vec<(u32, u32)>,
    data: Vec<u8>,
    data_lengths: Vec<(usize, usize)>,
    errors: Vec<(ErrorCode, ErrorScope)>,
    ended: usize,
    fatal: bool,
}

/// The entire production parser plus the finite peer and observer state.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct State {
    reader: FrameReader,
    case: Option<Case>,
    input: Vec<u8>,
    offset: usize,
    observed: Observed,
}

impl StateKey for State {
    type Key = Self;
    type Clock = u8;

    fn key(&self) -> Self {
        self.clone()
    }
    fn clock(&self) -> u8 {
        0
    }
}

/// The peer chooses a frame and any subsequent transport fragment boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Select the frame before transmitting it.
    Frame(Case),
    /// Deliver this many bytes of the remaining stream.
    Deliver(usize),
}

/// A frame's semantics changed or bytes were lost at a delivery boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// An error had the wrong code or stream/connection scope.
    ErrorClassification,
    /// A valid setting was lost, reordered, or accepted after its invalid entry.
    SettingsOrder,
    /// Credit included the reserved bit or failed to preserve the increment.
    WindowIncrement,
    /// Padding reached the application or was missing from the flow length.
    PaddingAccounting,
    /// A frame was lost, duplicated, or incompletely consumed.
    FrameCompletion,
}

/// All fragmentations of the bounded flow-control frames.
pub struct Frames {
    /// Which transport adapter drives the public parser API.
    pub policy: Policy,
}

fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let n = payload.len();
    let mut bytes = vec![(n >> 16) as u8, (n >> 8) as u8, n as u8, kind, flags];
    bytes.extend_from_slice(&stream.to_be_bytes());
    bytes.extend_from_slice(payload);
    bytes
}

fn settings(entries: &[(u16, u32)]) -> Vec<u8> {
    entries
        .iter()
        .flat_map(|(id, value)| {
            let [a, b] = id.to_be_bytes();
            let [c, d, e, f] = value.to_be_bytes();
            [a, b, c, d, e, f]
        })
        .collect()
}

impl Case {
    fn input(self) -> Vec<u8> {
        let mut bytes = match self {
            Self::Settings => frame(4, 0, 0, &settings(&[(4, 0), (9, 7), (4, MAX_WINDOW)])),
            Self::InitialOverflow => frame(4, 0, 0, &settings(&[(4, MAX_WINDOW + 1)])),
            Self::FrameTooSmall => frame(4, 0, 0, &settings(&[(5, DEFAULT_FRAME_SIZE as u32 - 1)])),
            Self::FrameTooLarge => frame(4, 0, 0, &settings(&[(5, 0x1000000)])),
            Self::InvalidPush => frame(4, 0, 0, &settings(&[(2, 2)])),
            Self::SettingsOnStream => frame(4, 0, 1, &settings(&[(4, 1)])),
            Self::SettingsLength => frame(4, 0, 0, &[0]),
            Self::AckPayload => frame(4, 1, 0, &settings(&[(4, 1)])),
            Self::ZeroConnection => frame(8, 0, 0, &[0; 4]),
            Self::ZeroStream => frame(8, 0, 1, &[0; 4]),
            Self::ReservedIncrement => frame(8, 0, 1, &0x80000001u32.to_be_bytes()),
            Self::PaddedData => frame(0, 8, 1, &[2, b'a', b'b', 0, 0]),
            Self::PaddingOnly => frame(0, 8, 1, &[2, 0, 0]),
            Self::ExcessPadding => frame(0, 8, 1, &[2, 0]),
        };
        // The following valid frame must survive skipping a refused payload.
        bytes.extend(frame(4, 0, 0, &[]));
        bytes
    }

    fn expected(self) -> Observed {
        let mut expected = Observed {
            ended: 1,
            ..Observed::default()
        };
        let failure = match self {
            Self::Settings => {
                expected.settings = vec![(4, 0), (9, 7), (4, MAX_WINDOW)];
                None
            }
            Self::ReservedIncrement => {
                expected.credit.push((1, 1));
                None
            }
            Self::PaddedData => {
                expected.data = b"ab".to_vec();
                expected.data_lengths.push((5, 2));
                None
            }
            Self::PaddingOnly => {
                expected.data_lengths.push((3, 0));
                None
            }
            Self::InitialOverflow => Some((ErrorCode::FlowControlError, ErrorScope::Connection)),
            Self::SettingsLength | Self::AckPayload => {
                Some((ErrorCode::FrameSizeError, ErrorScope::Connection))
            }
            Self::ZeroStream => Some((ErrorCode::ProtocolError, ErrorScope::Stream)),
            _ => Some((ErrorCode::ProtocolError, ErrorScope::Connection)),
        };
        if let Some(error) = failure {
            expected.errors.push(error);
        } else {
            expected.ended += 1;
        }
        expected
    }
}

impl Model for Frames {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            reader: FrameReader::with_limit(if self.policy == Policy::Undersized {
                1
            } else {
                DEFAULT_FRAME_SIZE
            }),
            case: None,
            input: Vec::new(),
            offset: 0,
            observed: Observed::default(),
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.case.is_none() {
            out.extend(CASES.map(Choice::Frame));
        } else if !state.observed.fatal {
            out.extend((1..=state.input.len() - state.offset).map(Choice::Deliver));
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        match choice {
            Choice::Frame(case) => {
                state.case = Some(case);
                state.input = case.input();
            }
            Choice::Deliver(n) => {
                if self.policy == Policy::Restart {
                    state.reader = FrameReader::with_limit(DEFAULT_FRAME_SIZE);
                }
                let mut chunk = Chunk::unpaid(state.input[state.offset..state.offset + n].to_vec());
                state.offset += n;
                while let Some(read) = state.reader.next(&mut chunk) {
                    match read {
                        Ok(Read::Setting(setting)) => {
                            state.observed.settings.push((setting.id, setting.value))
                        }
                        Ok(Read::Begin(Begin::Data { header, len })) => {
                            state.observed.data_lengths.push((header.length, len))
                        }
                        Ok(Read::Begin(Begin::Control {
                            control: Control::WindowUpdate(update),
                            ..
                        })) => state
                            .observed
                            .credit
                            .push((update.stream, update.increment)),
                        Ok(Read::Content(data)) => state.observed.data.extend_from_slice(&data),
                        Ok(Read::Refused { error, scope, .. }) => {
                            state.observed.errors.push((error.code, scope))
                        }
                        Ok(Read::End(_)) => state.observed.ended += 1,
                        Ok(_) => (),
                        Err(_) => {
                            state.observed.fatal = true;
                            break;
                        }
                    }
                }
                assert!(chunk.is_empty() || state.observed.fatal);
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        let Some(case) = state.case else {
            return Ok(());
        };
        let expected = case.expected();
        let done = state.offset == state.input.len() || state.observed.fatal;
        let observed = &state.observed;
        if !expected.errors.starts_with(&observed.errors)
            || (done && observed.errors != expected.errors)
        {
            return Err(Violation::ErrorClassification);
        }
        if !expected.settings.starts_with(&observed.settings)
            || (done && observed.settings != expected.settings)
        {
            return Err(Violation::SettingsOrder);
        }
        if !expected.credit.starts_with(&observed.credit)
            || (done && observed.credit != expected.credit)
        {
            return Err(Violation::WindowIncrement);
        }
        if !expected.data.starts_with(&observed.data)
            || !expected.data_lengths.starts_with(&observed.data_lengths)
            || (done
                && (observed.data != expected.data
                    || observed.data_lengths != expected.data_lengths))
        {
            return Err(Violation::PaddingAccounting);
        }
        if observed.fatal
            || observed.ended > expected.ended
            || (done && (observed.ended != expected.ended || state.reader.finish().is_err()))
        {
            return Err(Violation::FrameCompletion);
        }
        Ok(())
    }

    fn settled(&self, state: &State) -> bool {
        state.case.is_some() && state.offset == state.input.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    #[test]
    fn every_fragmentation_preserves_flow_frame_semantics() {
        let model = Frames {
            policy: Policy::Preserve,
        };
        let report = explore(
            &model,
            Bounds {
                states: 100_000,
                depth: 64,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report:?}");
    }

    #[test]
    fn broken_transport_adapters_are_detected_and_replay() {
        for (policy, expected) in [
            (Policy::Restart, Violation::SettingsOrder),
            (Policy::Undersized, Violation::ErrorClassification),
        ] {
            let model = Frames { policy };
            let report = explore(
                &model,
                Bounds {
                    states: 100_000,
                    depth: 64,
                },
            );
            let Verdict::Violated { path, violation } = report.verdict else {
                panic!("adapter fault was not detected: {report:?}");
            };
            assert_eq!(violation, expected);
            assert_eq!(model.check(&replay(&model, &path)), Err(violation));
        }
    }
}
