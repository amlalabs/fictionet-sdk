//! Receive rules exercised on the production WebSocket message decoder.
//!
//! Each choice supplies a complete frame, including malformed control frames.
//! Errors end the caller's stream. A close does not end exploration: subsequent
//! frames must produce End without consuming or changing anything. Allocation,
//! retained bytes and UTF-8 progress are all included in the decoder's key.
//! The frame alphabet covers text, binary, continuation, ping, pong and close,
//! both FIN values, and payload lengths zero, one, two, 125 and 126. Data and
//! close reasons use ASCII; arbitrary UTF-8, close codes and incomplete wire
//! encodings remain the parser proofs' domain. A decoder waiting for more input
//! is settled: this model claims receive safety, not a peer's eventual progress.

use fictionet::stdlib::{
    codec::{AssembleError, Decode, Side, Step},
    protocols::websocket::{Error, Header, Message, Messages, MessagesSnapshot, Opcode},
};

use crate::{Model, StateKey};

/// How the caller configures and retains its decoder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Caller {
    /// Retain the decoder and respect the configured message bound.
    Retain,
    /// Configure a larger limit than the application permits.
    ExcessiveLimit,
    /// Replace the decoder after receiving close.
    RestartAfterClose,
    /// Replace the decoder only to process another close.
    RestartForRepeatedClose,
    /// Reconfigure after a ping or pong, dropping any partial message.
    ResetAfterControl,
    /// Refuse a control whose payload exceeds the application's data limit.
    ChargeControl,
    /// Rewrite an out-of-order data opcode instead of rejecting the frame.
    RepairFragmentOrder,
    /// Interpret malformed control frames as final binary data.
    AcceptMalformedControl,
    /// Interpret a one-byte close body as a ping payload.
    AcceptShortClose,
}

/// A wrong public decoder adapter that retries protocol errors as other frames.
/// It owns no hidden state: all persistent state remains in the real decoder.
struct RepairingReceiver<'a> {
    inner: &'a mut Messages,
    caller: Caller,
}

impl Decode for RepairingReceiver<'_> {
    type Item = Message;
    type Error = AssembleError<Error>;
    const NAME: &'static str = "Repairing WebSocket receiver";

    fn capacity(&self) -> usize {
        self.inner.capacity()
    }

    fn held(&self) -> usize {
        self.inner.held()
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Message>, Self::Error> {
        if self.caller == Caller::ChargeControl {
            let snapshot = self.inner.snapshot();
            if !snapshot.closed
                && let Ok(Some(header)) = Header::parse(input)
                && header.opcode.is_control()
                && header.len > snapshot.limit
            {
                return Err(AssembleError::Inner(Error::TooBig));
            }
        }
        let result = self.inner.decode(input, eof);
        let opcode = match (&result, self.caller) {
            (
                Err(AssembleError::Inner(Error::UnexpectedContinuation)),
                Caller::RepairFragmentOrder,
            ) => Opcode::Binary,
            (
                Err(AssembleError::Inner(Error::ExpectedContinuation)),
                Caller::RepairFragmentOrder,
            ) => Opcode::Continuation,
            (
                Err(AssembleError::Inner(Error::FragmentedControl | Error::ControlTooLong)),
                Caller::AcceptMalformedControl,
            ) => {
                let receiver = self.inner.snapshot().receiver;
                *self.inner = Messages::for_receiver(receiver).with_limit(126);
                Opcode::Binary
            }
            (Err(AssembleError::Inner(Error::CloseShort)), Caller::AcceptShortClose) => {
                Opcode::Ping
            }
            _ => return result,
        };
        let mut repaired = input.to_vec();
        repaired[0] = (repaired[0] & 0xf0) | opcode.to_u8();
        if self.caller == Caller::AcceptMalformedControl {
            repaired[0] |= 0x80;
        }
        self.inner.decode(&repaired, eof)
    }
}

/// A bounded sequence of frames, using either receiver's masking direction.
pub struct Receive {
    /// The receiver's role.
    pub receiver: Side,
    /// The most frames supplied on a path.
    pub frames: u8,
    /// The application's data message bound.
    pub limit: usize,
    /// The caller used around the production decoder.
    pub caller: Caller,
}

/// One complete wire frame supplied by a potentially misbehaving peer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Frame {
    /// The opcode carried on the wire.
    pub opcode: Opcode,
    /// Whether this frame ends its message.
    pub fin: bool,
    /// The payload length, including a close code when present.
    pub len: usize,
}

impl Frame {
    fn bytes(self, receiver: Side) -> Vec<u8> {
        let mask = receiver == Side::Server;
        let mut bytes = vec![self.opcode.to_u8() | if self.fin { 128 } else { 0 }];
        let flag = if mask { 128 } else { 0 };
        if self.len < 126 {
            bytes.push(flag | self.len as u8);
        } else {
            bytes.push(flag | 126);
            bytes.extend_from_slice(&(self.len as u16).to_be_bytes());
        }
        let key = [1, 2, 3, 4];
        if mask {
            bytes.extend_from_slice(&key);
        }
        let mut payload = vec![b'x'; self.len];
        if self.opcode == Opcode::Close && self.len >= 2 {
            payload[..2].copy_from_slice(&1000_u16.to_be_bytes());
        }
        for (index, byte) in payload.into_iter().enumerate() {
            bytes.push(if mask { byte ^ key[index % 4] } else { byte });
        }
        bytes
    }
}

/// The receive rule that was broken.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// Continuations require a partial message; new data requires none.
    FragmentOrder,
    /// Control frames must be final and carry at most 125 bytes.
    ControlAtomic,
    /// A close body cannot consist of one byte.
    CloseBody,
    /// Accepted data must fit before its payload is copied.
    ChargedBeforeGrowth,
    /// Ping and pong must retain the entire partial message.
    ControlPreservesPartial,
    /// Valid controls are independent of data message limits.
    ValidControlAccepted,
    /// Every call after close must end without consuming a frame.
    DiscardAfterClose,
    /// At most one close may be delivered.
    OneReceivedClose,
    /// Complete valid input must be consumed in full.
    CompleteFrame,
    /// The retained message or emitted payload did not match its frames.
    Payload,
    /// A valid data frame within the bound was refused.
    ValidDataAccepted,
    /// A rejected frame changed the decoder despite failing before assembly.
    RejectedFrameChangesState,
    /// The close flag changed without receiving a close.
    CloseState,
}

/// Production decoder plus the caller's terminal state and property result.
pub struct State {
    decoder: Messages,
    made: u8,
    failed: bool,
    closes: u8,
    fault: Option<Violation>,
}

/// Every production field and every caller field affecting future choices.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    decoder: MessagesSnapshot,
    made: u8,
    failed: bool,
    closes: u8,
    fault: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            decoder: self.decoder.snapshot(),
            made: self.made,
            failed: self.failed,
            closes: self.closes,
            fault: self.fault,
        }
    }

    fn clock(&self) -> u8 {
        self.made
    }
}

impl Receive {
    fn decoder(&self) -> Messages {
        Messages::for_receiver(self.receiver).with_limit(if self.caller == Caller::ExcessiveLimit {
            self.limit.saturating_add(126)
        } else {
            self.limit
        })
    }
}

impl Model for Receive {
    type State = State;
    type Choice = Frame;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            decoder: self.decoder(),
            made: 0,
            failed: false,
            closes: 0,
            fault: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Frame>) {
        if state.made == self.frames || state.failed || state.fault.is_some() {
            return;
        }
        for opcode in [
            Opcode::Binary,
            Opcode::Text,
            Opcode::Continuation,
            Opcode::Ping,
            Opcode::Pong,
            Opcode::Close,
        ] {
            for fin in [false, true] {
                for len in [0, 1, 2, 125, 126] {
                    out.push(Frame { opcode, fin, len });
                }
            }
        }
    }

    fn apply(&self, state: &mut State, frame: Frame) {
        let before = state.decoder.snapshot();
        let bytes = frame.bytes(self.receiver);
        state.made += 1;
        if state.closes > 0
            && (self.caller == Caller::RestartAfterClose
                || (self.caller == Caller::RestartForRepeatedClose
                    && frame.opcode == Opcode::Close
                    && frame.fin
                    && frame.len != 1
                    && frame.len <= 125))
        {
            state.decoder = self.decoder();
        }
        let result = RepairingReceiver {
            inner: &mut state.decoder,
            caller: self.caller,
        }
        .decode(&bytes, false);
        if self.caller == Caller::ResetAfterControl
            && matches!(frame.opcode, Opcode::Ping | Opcode::Pong)
            && matches!(result, Ok(Step::Item(..)))
        {
            state.decoder = state.decoder.clone().with_limit(self.limit);
        }
        let accepted = matches!(result, Ok(Step::Item(..) | Step::Skip(_)));
        state.failed = result.is_err();
        if accepted && frame.opcode == Opcode::Close {
            state.closes += 1;
        }
        let after = state.decoder.snapshot();
        let partial = before.partial.as_ref();
        let control = frame.opcode.is_control();
        let ordered = match frame.opcode {
            Opcode::Continuation => partial.is_some(),
            Opcode::Binary | Opcode::Text => partial.is_none(),
            _ => true,
        };
        let atomic = !control || (frame.fin && frame.len <= 125);
        let close_body = frame.opcode != Opcode::Close || frame.len != 1;
        let assembled = partial.map_or(0, |p| p.data.len()) + frame.len;
        state.fault = if matches!(result, Ok(Step::Need)) {
            Some(Violation::CompleteFrame)
        } else if state.closes > 1 {
            Some(Violation::OneReceivedClose)
        } else if before.closed
            && (!matches!(result, Ok(Step::End)) || before != after || state.failed)
        {
            Some(Violation::DiscardAfterClose)
        } else if accepted && !ordered {
            Some(Violation::FragmentOrder)
        } else if accepted && !atomic {
            Some(Violation::ControlAtomic)
        } else if accepted && !close_body {
            Some(Violation::CloseBody)
        } else if result.is_err() && before != after {
            Some(Violation::RejectedFrameChangesState)
        } else if accepted && after.closed != (frame.opcode == Opcode::Close) {
            Some(Violation::CloseState)
        } else if accepted && !control && assembled > self.limit {
            Some(Violation::ChargedBeforeGrowth)
        } else if accepted
            && matches!(frame.opcode, Opcode::Ping | Opcode::Pong)
            && before.partial != after.partial
        {
            Some(Violation::ControlPreservesPartial)
        } else if !before.closed && control && atomic && close_body && !accepted {
            Some(Violation::ValidControlAccepted)
        } else if !before.closed && !control && ordered && assembled <= self.limit && !accepted {
            Some(Violation::ValidDataAccepted)
        } else if accepted
            && !matches!(result, Ok(Step::Item(_, n) | Step::Skip(n)) if n == bytes.len())
        {
            Some(Violation::CompleteFrame)
        } else {
            None
        };
        if state.fault.is_some() || !accepted {
            return;
        }
        let expected_opcode = if frame.opcode == Opcode::Continuation {
            partial
                .expect("An accepted continuation has a partial message")
                .opcode
        } else {
            frame.opcode
        };
        let payload_matches = match result {
            Ok(Step::Item(message, _)) => {
                message.opcode() == expected_opcode
                    && frame.fin
                    && (control || after.partial.is_none())
                    && match message {
                        Message::Text(data) => data.as_bytes() == vec![b'x'; assembled],
                        Message::Binary(data) => data == vec![b'x'; assembled],
                        Message::Ping(data) | Message::Pong(data) => data == vec![b'x'; frame.len],
                        Message::Close(close) => {
                            after.closed
                                && after.partial.is_none()
                                && match close {
                                    None => frame.len == 0,
                                    Some(close) => {
                                        close.code == 1000
                                            && close.reason.as_bytes() == vec![b'x'; frame.len - 2]
                                    }
                                }
                        }
                    }
            }
            Ok(Step::Skip(_)) => {
                !frame.fin
                    && after.partial.as_ref().is_some_and(|p| {
                        p.opcode == expected_opcode && p.data == vec![b'x'; assembled]
                    })
            }
            _ => false,
        };
        if !payload_matches {
            state.fault = Some(Violation::Payload);
        }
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

    fn model(caller: Caller, receiver: Side) -> Receive {
        Receive {
            receiver,
            frames: 4,
            limit: 2,
            caller,
        }
    }

    #[test]
    fn receive_rules_hold_for_both_mask_directions() {
        for receiver in [Side::Client, Side::Server] {
            let report = explore(
                &model(Caller::Retain, receiver),
                Bounds {
                    states: 100_000,
                    depth: 4,
                },
            );
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        }
    }

    #[test]
    fn public_callers_break_their_named_receive_rules() {
        for (caller, expected) in [
            (Caller::ExcessiveLimit, Violation::ChargedBeforeGrowth),
            (Caller::RestartAfterClose, Violation::DiscardAfterClose),
            (Caller::RestartForRepeatedClose, Violation::OneReceivedClose),
            (
                Caller::ResetAfterControl,
                Violation::ControlPreservesPartial,
            ),
            (Caller::ChargeControl, Violation::ValidControlAccepted),
            (Caller::RepairFragmentOrder, Violation::FragmentOrder),
            (Caller::AcceptMalformedControl, Violation::ControlAtomic),
            (Caller::AcceptShortClose, Violation::CloseBody),
        ] {
            let model = model(caller, Side::Server);
            let report = explore(
                &model,
                Bounds {
                    states: 100_000,
                    depth: 4,
                },
            );
            let Verdict::Violated { path, violation } = report.verdict else {
                panic!("{report}");
            };
            assert_eq!(violation, expected);
            assert_eq!(model.check(&replay(&model, &path)), Err(expected));
        }
    }

    #[test]
    fn order_adapter_accepts_orphan_and_overlapping_fragments() {
        let model = model(Caller::RepairFragmentOrder, Side::Server);
        let orphan = [Frame {
            opcode: Opcode::Continuation,
            fin: true,
            len: 1,
        }];
        let overlap = [
            Frame {
                opcode: Opcode::Binary,
                fin: false,
                len: 1,
            },
            Frame {
                opcode: Opcode::Text,
                fin: true,
                len: 1,
            },
        ];
        for path in [&orphan[..], &overlap[..]] {
            assert_eq!(
                model.check(&replay(&model, path)),
                Err(Violation::FragmentOrder)
            );
        }
    }

    #[test]
    fn malformed_control_adapter_accepts_both_fragmented_and_oversized_controls() {
        let model = model(Caller::AcceptMalformedControl, Side::Server);
        for frame in [
            Frame {
                opcode: Opcode::Ping,
                fin: false,
                len: 0,
            },
            Frame {
                opcode: Opcode::Ping,
                fin: true,
                len: 126,
            },
        ] {
            assert_eq!(
                model.check(&replay(&model, &[frame])),
                Err(Violation::ControlAtomic)
            );
        }
    }
}
