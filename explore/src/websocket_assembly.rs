//! Allocation and assembly checks on bounded streams of real frames.
//!
//! The existing counting allocator measures only decoder work. Inputs,
//! snapshots and the search graph belong to the environment. Each decoder
//! has its own allocation owner across steps, including frees and output
//! transfer. Requested bytes count the full new size of each reallocation,
//! so prior held storage plus all requests also bounds a moving
//! reallocation's old and new blocks, conservatively ignoring frees.

use fictionet::stdlib::codec::{AssembleError, Decode, Side, Step};
use fictionet::stdlib::protocols::websocket::{
    Error, Frames, FramesSnapshot, Message, Messages, MessagesSnapshot, Opcode,
};

use crate::{Model, StateKey};

#[allow(unsafe_code)]
#[path = "../../verification/resources/alloc.rs"]
mod alloc;

const LIMIT: usize = 5;

/// The implementation driven through the decoder interface.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Implementation {
    /// The production decoder.
    Production,
    /// A decoder that copies a frame before checking its assembled size.
    CopyBeforeAdmission,
    /// An assembler that lets vector growth exceed the message limit.
    UnclampedGrowth,
    /// A decoder that reports length instead of retained capacity.
    ReportLength,
}

/// Three frames, with payload lengths from zero through three bytes.
pub struct Assembly {
    /// Which decoder to drive.
    pub implementation: Implementation,
}

/// One binary fragment, optionally ending its message.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fragment {
    /// The number of payload bytes.
    pub len: u8,
    /// Whether this fragment ends the message.
    pub fin: bool,
}

/// The property rejected by the shared measurement and behavior checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// A refused header allocated before admission.
    StepPaid,
    /// Retained storage exceeded its reservation.
    RetainedPaid,
    /// The decoder's report differs from measured live storage.
    HeldTracks,
    /// The step exceeded its scratch or copying allowance.
    StepWithinLimit,
    /// Bytes, consumption, or admission differed from the input contract.
    Shape,
}

struct Decoder {
    messages: Messages,
    frames: Frames,
    partial: Option<Vec<u8>>,
    implementation: Implementation,
}

impl Decode for Decoder {
    type Item = Message;
    type Error = AssembleError<Error>;
    const NAME: &'static str = "Measured WebSocket messages";

    fn capacity(&self) -> usize {
        self.messages.capacity()
    }

    fn held(&self) -> usize {
        match self.implementation {
            Implementation::UnclampedGrowth | Implementation::CopyBeforeAdmission => {
                self.partial.as_ref().map_or(0, Vec::capacity)
            }
            Implementation::ReportLength => {
                self.messages.snapshot().partial.map_or(0, |p| p.data.len())
            }
            _ => self.messages.held(),
        }
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Message>, Self::Error> {
        if matches!(
            self.implementation,
            Implementation::Production | Implementation::ReportLength
        ) {
            return self.messages.decode(input, eof);
        }
        let header = fictionet::stdlib::protocols::websocket::Header::parse(input)
            .map_err(AssembleError::Inner)?;
        if self.implementation != Implementation::CopyBeforeAdmission
            && header.is_some_and(|h| self.partial.as_ref().map_or(0, Vec::len) + h.len > LIMIT)
        {
            return Err(AssembleError::Inner(Error::TooBig));
        }
        match self
            .frames
            .decode(input, eof)
            .map_err(AssembleError::Inner)?
        {
            Step::Item(frame, used) => {
                let want = self.partial.as_ref().map_or(0, Vec::len) + frame.payload.len();
                if want > LIMIT {
                    return Err(AssembleError::Inner(Error::TooBig));
                }
                if let Some(partial) = &mut self.partial {
                    if self.implementation == Implementation::CopyBeforeAdmission
                        && want > partial.capacity()
                    {
                        let capacity = (2 * partial.capacity()).min(LIMIT).max(want);
                        partial.reserve_exact(capacity - partial.len());
                    }
                    partial.extend_from_slice(&frame.payload);
                } else {
                    self.partial = Some(frame.payload);
                }
                if frame.fin {
                    Ok(Step::Item(
                        Message::Binary(self.partial.take().unwrap()),
                        used,
                    ))
                } else {
                    Ok(Step::Skip(used))
                }
            }
            Step::Need => Ok(Step::Need),
            Step::Skip(used) => Ok(Step::Skip(used)),
            Step::End => Ok(Step::End),
        }
    }
}

/// A running decoder and its independently measured retained storage.
pub struct State {
    decoder: Decoder,
    owner: alloc::Owner,
    live: i128,
    expected: Option<Vec<u8>>,
    made: u8,
    stopped: bool,
    fault: Option<Violation>,
}

/// Complete production state and the environment's remaining choices.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    messages: MessagesSnapshot,
    frames: FramesSnapshot,
    control_partial: Option<(Vec<u8>, usize)>,
    implementation: Implementation,
    live: i128,
    expected: Option<Vec<u8>>,
    made: u8,
    stopped: bool,
    fault: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            messages: self.decoder.messages.snapshot(),
            frames: self.decoder.frames.snapshot(),
            control_partial: self
                .decoder
                .partial
                .as_ref()
                .map(|p| (p.clone(), p.capacity())),
            implementation: self.decoder.implementation,
            live: self.live,
            expected: self.expected.clone(),
            made: self.made,
            stopped: self.stopped,
            fault: self.fault,
        }
    }

    fn clock(&self) -> u8 {
        self.made
    }
}

impl Model for Assembly {
    type State = State;
    type Choice = Fragment;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            decoder: Decoder {
                messages: Messages::for_receiver(Side::Client).with_limit(LIMIT),
                frames: Frames::for_receiver(Side::Client).with_limit(LIMIT),
                partial: None,
                implementation: self.implementation,
            },
            owner: alloc::Owner::new(),
            live: 0,
            expected: None,
            made: 0,
            stopped: false,
            fault: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Fragment>) {
        if state.made < 3 && !state.stopped {
            for len in 0..=3 {
                for fin in [false, true] {
                    out.push(Fragment { len, fin });
                }
            }
        }
    }

    fn apply(&self, state: &mut State, fragment: Fragment) {
        let opcode = if state.expected.is_some() {
            Opcode::Continuation
        } else {
            Opcode::Binary
        };
        let mut input = vec![
            opcode.to_u8() | if fragment.fin { 0x80 } else { 0 },
            fragment.len,
        ];
        input.resize(2 + usize::from(fragment.len), b'a' + state.made);
        let expected = state.expected.get_or_insert_with(Vec::new);
        let refused = expected.len() + usize::from(fragment.len) > LIMIT;
        if !refused {
            expected.extend_from_slice(&input[2..]);
        }
        let held = state.decoder.held();
        let (correct, stats, change) =
            alloc::measuring_as(state.owner, || match state.decoder.decode(&input, false) {
                Err(AssembleError::Inner(Error::TooBig)) => refused,
                Ok(Step::Skip(used)) => !refused && !fragment.fin && used == input.len(),
                Ok(Step::Item(Message::Binary(bytes), used)) => {
                    !refused && fragment.fin && used == input.len() && bytes == *expected
                }
                _ => false,
            });
        state.made += 1;
        if refused {
            state.stopped = true;
        }
        if fragment.fin && !refused {
            state.expected = None;
        }
        let peak = state.live + stats.peak_live_bytes as i128;
        state.live += change;
        state.fault = if refused && stats.allocations != 0 {
            Some(Violation::StepPaid)
        } else if state.live > LIMIT as i128 {
            Some(Violation::RetainedPaid)
        } else if state.live != state.decoder.held() as i128 {
            Some(Violation::HeldTracks)
        } else if peak > (held + usize::from(fragment.len) + LIMIT) as i128
            || stats.bytes_requested > usize::from(fragment.len) + LIMIT
        {
            Some(Violation::StepWithinLimit)
        } else if !correct || state.live < 0 {
            Some(Violation::Shape)
        } else {
            None
        };
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        state.fault.map_or(Ok(()), Err)
    }

    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    #[test]
    fn bounded_assembly_and_allocation_hold() {
        let report = explore(
            &Assembly {
                implementation: Implementation::Production,
            },
            Bounds {
                states: 10_000,
                depth: 4,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report:?}");
    }

    #[test]
    fn wrong_decoders_break_the_named_allocation_properties() {
        for (implementation, expected) in [
            (Implementation::CopyBeforeAdmission, Violation::StepPaid),
            (Implementation::UnclampedGrowth, Violation::RetainedPaid),
            (Implementation::ReportLength, Violation::HeldTracks),
        ] {
            let model = Assembly { implementation };
            let report = explore(
                &model,
                Bounds {
                    states: 10_000,
                    depth: 4,
                },
            );
            let Verdict::Violated { path, violation } = report.verdict else {
                panic!("{report:?}")
            };
            assert_eq!(violation, expected);
            let state = replay(&model, &path);
            assert_eq!(model.check(&state), Err(expected));
        }
    }

    #[test]
    fn allocation_counterexamples_replay_through_the_decoder() {
        for (implementation, lengths, expected) in [
            (
                Implementation::CopyBeforeAdmission,
                &[3, 3][..],
                Violation::StepPaid,
            ),
            (
                Implementation::UnclampedGrowth,
                &[1, 1][..],
                Violation::RetainedPaid,
            ),
            (
                Implementation::ReportLength,
                &[1, 2, 1][..],
                Violation::HeldTracks,
            ),
        ] {
            let path: Vec<_> = lengths
                .iter()
                .map(|&len| Fragment { len, fin: false })
                .collect();
            let model = Assembly { implementation };
            assert_eq!(model.check(&replay(&model, &path)), Err(expected));
            let production = Assembly {
                implementation: Implementation::Production,
            };
            assert_eq!(production.check(&replay(&production, &path)), Ok(()));
        }
    }
}
