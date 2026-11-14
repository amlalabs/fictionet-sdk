//! RFC 9113's flow control and SETTINGS ([`crate::http2_flow_rules`]) on
//! the production sans-I/O `Session`, one direction of a connection.
//!
//! The direction carries DATA from a sender A to a receiver B. The
//! explorer is A and B at once: A's frames (HEADERS, DATA, its SETTINGS
//! ACK, a WINDOW_UPDATE with no credit) are encoded and pushed through
//! `Session::push`; B's SETTINGS and WINDOW_UPDATE, read in the other
//! direction, are routed with `peer_settings` and `peer_window_update`,
//! and a stream B opened with `peer_open`. Each step is judged by the same
//! statement of the rules as the server layer. `Session` keeps each
//! stream's window as the most A may send, counted from the largest
//! initial window A may still be under; A's own window counts from the
//! initial window B announced last. The rules see A's window as the
//! sender's and the window here as the receiver's bound.

use crate::http2_flow_rules::{
    Code, FRAME_MIN, Flow, Frame, MAX, Rule, Step, StreamView, Verdict, View,
};
use crate::{Model, StateKey};
use fictionet::stdlib::protocols::http2::{
    self as wire, Credit, ErrorCode, Event, Limits, Session, SessionControl, SessionKey, Setting,
    Settings, WindowUpdate,
};

/// A step of A, of B routed, or of the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// B opened the stream: `peer_open`.
    Open(u32),
    /// A's HEADERS, ending the stream with `end`.
    Headers { stream: u32, end: bool },
    /// A's DATA of `payload` bytes, padded with `pad` bytes after a pad
    /// length byte, or not padded.
    Data {
        stream: u32,
        payload: u16,
        pad: Option<u8>,
        end: bool,
    },
    /// B's SETTINGS, routed: `peer_settings`.
    Settings(&'static [(u16, u32)]),
    /// A's SETTINGS ACK.
    Ack,
    /// B's WINDOW_UPDATE, routed: `peer_window_update`.
    Credit { stream: u32, increment: u32 },
    /// A's WINDOW_UPDATE with an increment of 0.
    Zero(u32),
}

/// 2^31 - 1, as a SETTINGS value or an increment.
const TOP: u32 = MAX as u32;

/// The values of `SessionRfc_base`, at full scale.
pub mod values {
    use super::TOP;

    /// B's SETTINGS frames: an initial window up to 2^31 - 2, down to 1
    /// and to 0, a frame that goes up to 2^31 - 1 and ends at 1 (A's
    /// window is 1 after it while the window here may still be at the
    /// most), one past the most, an ENABLE_PUSH no endpoint may announce,
    /// and an empty frame.
    pub const SETTINGS: [&[(u16, u32)]; 7] = [
        &[(4, TOP - 1)],
        &[(4, 1)],
        &[(4, 0)],
        &[(4, TOP), (4, 1)],
        &[(4, TOP + 1)],
        &[(2, 2)],
        &[],
    ];

    /// B's increments: 1, what takes a window of 65,535 to 2^31 - 1
    /// exactly, what takes one of 1 there, and what takes one of 0 there.
    pub const INCREMENTS: [u32; 4] = [1, TOP - 65_535, TOP - 1, TOP];

    /// DATA payloads: none, one byte, and one that with a pad length byte
    /// is the largest frame a direction reads.
    pub const PAYLOADS: [u16; 3] = [0, 1, 16_383];

    /// Unpadded, or padded with the pad length byte alone.
    pub const PADS: [Option<u8>; 2] = [None, Some(0)];

    /// Streams 1 and 3.
    pub const STREAMS: [u32; 2] = [1, 3];
}

/// `SessionRfc_base`: six steps from a direction whose first SETTINGS
/// was read.
pub struct Direction {
    pub steps: u8,
    pub control: SessionControl,
    pub rules: &'static [Rule],
}

/// The direction, the steps left, and the rules' state.
pub struct State {
    session: Session,
    steps: u8,
    flow: Flow,
    violation: Option<Rule>,
}

/// Every field of [`State`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    session: SessionKey,
    steps: u8,
    flow: Flow,
    violation: Option<Rule>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;
    fn key(&self) -> Key {
        Key {
            session: self.session.exploration_key(),
            steps: self.steps,
            flow: self.flow.clone(),
            violation: self.violation,
        }
    }
    fn clock(&self) -> u8 {
        0
    }
}

fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let n = payload.len();
    let mut bytes = vec![(n >> 16) as u8, (n >> 8) as u8, n as u8, kind, flags];
    bytes.extend_from_slice(&stream.to_be_bytes());
    bytes.extend_from_slice(payload);
    bytes
}

/// Pushes `bytes` whole and reads every event they make.
fn push(session: &mut Session, bytes: &[u8]) -> Vec<Result<Event, wire::Error>> {
    let mut events = Vec::new();
    let mut unread = bytes;
    while !unread.is_empty() {
        let n = session.push(unread);
        while let Some(event) = session.next() {
            events.push(event);
        }
        assert!(n != 0, "a direction takes a whole small frame");
        unread = &unread[n..];
    }
    events
}

/// A wire error code as the rules name it.
fn code(code: ErrorCode) -> Code {
    match code {
        ErrorCode::ProtocolError => Code::Protocol,
        ErrorCode::FlowControlError => Code::Flow,
        ErrorCode::FrameSizeError => Code::FrameSize,
        ErrorCode::StreamClosed => Code::Closed,
        _ => Code::Other,
    }
}

/// What the direction did about a frame A sent on `stream`.
fn verdict(events: &[Result<Event, wire::Error>], stream: u32) -> Verdict {
    events
        .iter()
        .find_map(|event| match event {
            Err(error) => Some(Verdict::Connection(code(error.code))),
            Ok(Event::StreamError { stream: s, error }) if *s == stream => {
                Some(Verdict::Stream(code(error.code)))
            }
            _ => None,
        })
        .unwrap_or(Verdict::Taken)
}

impl Direction {
    /// The direction as the rules see it. A's window counts from the
    /// initial window announced last; the window here is the bound DATA is
    /// judged by.
    fn view(session: &Session) -> View {
        let flow = session.exploration_flow();
        let latest = i64::from(session.peer().initial_window_size);
        let envelope = i64::from(flow.initial_window);
        View {
            conn: session.connection_window(),
            streams: values::STREAMS
                .iter()
                .map(|&id| {
                    let tracked = flow.streams.iter().find(|s| s.0 == id);
                    (
                        id,
                        StreamView {
                            win: tracked.map(|s| s.1 - envelope + latest),
                            bound: tracked.map(|s| s.1),
                            active: tracked.is_some_and(|s| !s.2),
                            known: tracked.is_some(),
                        },
                    )
                })
                .collect(),
            init: latest,
            pending: flow.pending.iter().map(|&w| i64::from(w)).collect(),
            acked: None,
            frame_max: FRAME_MIN,
            settled: true,
        }
    }

    /// The stream's state here: tracked, and ended by A.
    fn stream(session: &Session, id: u32) -> Option<bool> {
        let flow = session.exploration_flow();
        flow.streams.iter().find(|s| s.0 == id).map(|s| s.2)
    }
}

impl Model for Direction {
    type State = State;
    type Choice = Choice;
    type Violation = Rule;

    fn start(&self) -> State {
        let mut session = Session::client_side(Limits::default());
        session.exploration_control(self.control);
        assert!(matches!(
            push(&mut session, wire::PREFACE).as_slice(),
            [Ok(Event::Preface)]
        ));
        assert!(matches!(
            push(&mut session, &frame(4, 0, 0, &[])).as_slice(),
            [Ok(Event::Settings(_))]
        ));
        let flow = Flow::new(&Self::view(&session));
        State {
            session,
            steps: self.steps,
            flow,
            violation: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.steps == 0 || state.session.is_done() || state.violation.is_some() {
            return;
        }
        for stream in values::STREAMS {
            let here = Self::stream(&state.session, stream);
            if here.is_none() {
                out.push(Choice::Open(stream));
            }
            if here == Some(true) {
                continue;
            }
            for end in [false, true] {
                out.push(Choice::Headers { stream, end });
            }
            for payload in values::PAYLOADS {
                for pad in values::PADS {
                    for end in [false, true] {
                        out.push(Choice::Data {
                            stream,
                            payload,
                            pad,
                            end,
                        });
                    }
                }
            }
        }
        out.extend(
            values::SETTINGS
                .iter()
                .map(|values| Choice::Settings(values)),
        );
        out.push(Choice::Ack);
        for stream in [0, 1, 3] {
            for increment in values::INCREMENTS {
                out.push(Choice::Credit { stream, increment });
            }
            out.push(Choice::Zero(stream));
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.steps -= 1;
        let session = &mut state.session;
        let step = |frame, verdict| Step {
            frame,
            verdict,
            ack: false,
            goaway: None,
        };
        let steps: Vec<Step> = match choice {
            Choice::Open(stream) => {
                // A stream B opened has no rule of its own here.
                let _ = session.peer_open(stream);
                Vec::new()
            }
            Choice::Headers { stream, end } => {
                let flags = 4 | u8::from(end);
                let events = push(session, &frame(1, flags, stream, &[0x82]));
                vec![step(Frame::Headers { stream }, verdict(&events, stream))]
            }
            Choice::Data {
                stream,
                payload,
                pad,
                end,
            } => {
                let mut bytes = Vec::new();
                bytes.extend(pad);
                bytes.extend(std::iter::repeat_n(b'a', usize::from(payload)));
                bytes.extend(std::iter::repeat_n(0, usize::from(pad.unwrap_or(0))));
                let flags = u8::from(end) | if pad.is_some() { 8 } else { 0 };
                let events = push(session, &frame(0, flags, stream, &bytes));
                let length = i64::from(payload) + pad.map_or(0, |n| 1 + i64::from(n));
                vec![step(
                    Frame::Data { stream, length },
                    verdict(&events, stream),
                )]
            }
            Choice::Settings(values) => {
                let settings = Settings {
                    flags: 0,
                    entries: values
                        .iter()
                        .map(|&(id, value)| Setting { id, value })
                        .collect(),
                };
                let verdict = match session.peer_settings(&settings) {
                    Ok(()) => Verdict::Taken,
                    Err(error) => Verdict::Connection(code(error.code)),
                };
                vec![step(Frame::Settings(values.to_vec()), verdict)]
            }
            Choice::Ack => {
                let events = push(session, &frame(4, 1, 0, &[]));
                vec![step(Frame::Ack, verdict(&events, 0))]
            }
            Choice::Credit { stream, increment } => {
                let update = WindowUpdate {
                    stream,
                    flags: 0,
                    increment,
                };
                let verdict = match session.peer_window_update(&update) {
                    Ok(Credit::Granted | Credit::Ignored) => Verdict::Taken,
                    Ok(Credit::StreamOverflow) => Verdict::Stream(Code::Flow),
                    Err(error) => Verdict::Connection(code(error.code)),
                };
                let frame = Frame::WindowUpdate {
                    stream,
                    increment: i64::from(increment),
                };
                vec![step(frame, verdict)]
            }
            Choice::Zero(stream) => {
                let events = push(session, &frame(8, 0, stream, &[0; 4]));
                let frame = Frame::WindowUpdate {
                    stream,
                    increment: 0,
                };
                vec![step(frame, verdict(&events, stream))]
            }
        };
        let after = Self::view(&state.session);
        if let Err(rule) = state.flow.check(&steps, &after, self.rules) {
            state.violation.get_or_insert(rule);
        }
    }

    fn check(&self, state: &State) -> Result<(), Rule> {
        state.violation.map_or(Ok(()), Err)
    }

    fn settled(&self, _: &State) -> bool {
        true
    }
}

/// The rules `SessionRfc_base` checks: every rule of a receiver that
/// writes no frames of its own, but its first frame, which was read.
pub const RULES: &[Rule] = &[
    Rule::BoundCovers,
    Rule::DataDebits,
    Rule::ConnExcess,
    Rule::NoFalseFlowError,
    Rule::WindowUpdateZero,
    Rule::ConnWindowUpdate,
    Rule::StreamWindowUpdate,
    Rule::SettingsApplied,
    Rule::AckHandling,
];

/// A model from the state a prefix of choices reaches. The explorations
/// from every prefix [`prefixes`] gives together explore the model: each
/// state is reached in one of them, and a state no prefix passes is a
/// start of one.
pub struct AfterPrefix<'a, M: Model> {
    pub model: &'a M,
    pub prefix: Vec<M::Choice>,
}

impl<M: Model> Model for AfterPrefix<'_, M> {
    type State = M::State;
    type Choice = M::Choice;
    type Violation = M::Violation;

    fn start(&self) -> M::State {
        crate::replay(self.model, &self.prefix)
    }
    fn choices(&self, state: &M::State, out: &mut Vec<M::Choice>) {
        self.model.choices(state, out);
    }
    fn apply(&self, state: &mut M::State, choice: M::Choice) {
        self.model.apply(state, choice);
    }
    fn check(&self, state: &M::State) -> Result<(), M::Violation> {
        self.model.check(state)
    }
    fn settled(&self, state: &M::State) -> bool {
        self.model.settled(state)
    }
}

/// Every path of `depth` choices from the start, and every shorter one
/// that ends where there is no choice: the starts of explorations that
/// together explore `model`.
pub fn prefixes<M: Model>(model: &M, depth: usize) -> Vec<Vec<M::Choice>> {
    let mut done = Vec::new();
    let mut paths = vec![Vec::new()];
    for _ in 0..depth {
        let mut longer = Vec::new();
        for path in paths {
            let mut choices = Vec::new();
            model.choices(&crate::replay(model, &path), &mut choices);
            if choices.is_empty() {
                done.push(path);
                continue;
            }
            for choice in choices {
                let mut next = path.clone();
                next.push(choice);
                longer.push(next);
            }
        }
        paths = longer;
    }
    done.extend(paths);
    done
}
