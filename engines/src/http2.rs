//! HTTP/2 stream admission and lifecycle, RFC 9113 sections 5.1 and 6.
//!
//! Inputs describe sent or received stream frames after frame syntax and
//! connection processing. Payload bytes do not enter this machine. The table
//! contains only live streams; closed identifiers are represented by two high
//! water marks. A world must consume a decision before supplying another input.

use fictionet_core::{SM, Source, Time};
use fictionet_protocols::http2::ErrorCode;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Client,
    Server,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Send,
    Receive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Idle,
    ReservedLocal,
    ReservedRemote,
    Open,
    HalfClosedLocal,
    HalfClosedRemote,
    Closed,
}

/// Only stream lifecycle fields. Flow control and field compression are not
/// represented by these messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    Headers { end_stream: bool },
    Data { end_stream: bool },
    PushPromise { promised: u32 },
    Reset,
    Priority,
    WindowUpdate,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    PeerLimit(u32),
    LocalLimit(u32),
    Frame {
        direction: Direction,
        stream: u32,
        message: Message,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    Accepted,
    Refused,
    StreamError(ErrorCode),
    ConnectionError(ErrorCode),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Output {
    pub input: Input,
    pub decision: Decision,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Stream {
    id: u32,
    state: State,
}

fn active(state: State) -> bool {
    matches!(
        state,
        State::Open | State::HalfClosedLocal | State::HalfClosedRemote
    )
}

fn end(state: State, direction: Direction, end_stream: bool) -> State {
    if end_stream {
        match (state, direction) {
            (State::Open, Direction::Send) => State::HalfClosedLocal,
            (State::Open, Direction::Receive) => State::HalfClosedRemote,
            (State::HalfClosedLocal, Direction::Receive)
            | (State::HalfClosedRemote, Direction::Send) => State::Closed,
            _ => state,
        }
    } else {
        state
    }
}

fn transition(state: State, direction: Direction, message: Message) -> Result<State, ErrorCode> {
    match message {
        Message::Priority => Ok(state),
        Message::Reset => match (state, direction) {
            (State::Idle, _) => Err(ErrorCode::ProtocolError),
            (State::Closed, Direction::Send) => Err(ErrorCode::StreamClosed),
            _ => Ok(State::Closed),
        },
        Message::WindowUpdate => match (state, direction) {
            (State::Idle, _)
            | (State::ReservedLocal, Direction::Send)
            | (State::ReservedRemote, Direction::Receive) => Err(ErrorCode::ProtocolError),
            (State::Closed, Direction::Send) => Err(ErrorCode::StreamClosed),
            _ => Ok(state),
        },
        Message::Headers { end_stream } => {
            let opened = match (state, direction) {
                (State::Idle, _) => Ok(State::Open),
                (State::ReservedLocal, Direction::Send) => Ok(State::HalfClosedRemote),
                (State::ReservedRemote, Direction::Receive) => Ok(State::HalfClosedLocal),
                (State::Open, _)
                | (State::HalfClosedLocal, Direction::Receive)
                | (State::HalfClosedRemote, Direction::Send) => Ok(state),
                (State::Closed, Direction::Receive) => Ok(State::Closed),
                (State::HalfClosedLocal, Direction::Send)
                | (State::HalfClosedRemote, Direction::Receive)
                | (State::Closed, Direction::Send) => Err(ErrorCode::StreamClosed),
                _ => Err(ErrorCode::ProtocolError),
            };
            match opened {
                Ok(next) => Ok(end(next, direction, end_stream)),
                Err(error) => Err(error),
            }
        }
        Message::Data { end_stream } => match (state, direction) {
            (State::Open, _)
            | (State::HalfClosedLocal, Direction::Receive)
            | (State::HalfClosedRemote, Direction::Send) => Ok(end(state, direction, end_stream)),
            (State::Closed, Direction::Receive) => Ok(State::Closed),
            (State::HalfClosedLocal, Direction::Send)
            | (State::HalfClosedRemote, Direction::Receive)
            | (State::Closed, Direction::Send) => Err(ErrorCode::StreamClosed),
            _ => Err(ErrorCode::ProtocolError),
        },
        Message::PushPromise { .. } => match (state, direction) {
            (State::Open, _)
            | (State::HalfClosedLocal, Direction::Receive)
            | (State::HalfClosedRemote, Direction::Send)
            | (State::Closed, Direction::Receive) => Ok(state),
            (State::HalfClosedLocal, Direction::Send)
            | (State::HalfClosedRemote, Direction::Receive)
            | (State::Closed, Direction::Send) => Err(ErrorCode::StreamClosed),
            _ => Err(ErrorCode::ProtocolError),
        },
    }
}

/// One connection's stream table. Neither reservations nor closed streams
/// consume concurrency credit; reservations do consume table capacity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Http2<const N: usize> {
    role: Role,
    streams: [Stream; N],
    local_high: u32,
    remote_high: u32,
    peer_limit: u32,
    local_limit: u32,
    closed: bool,
    output: Option<Output>,
}

impl<const N: usize> Http2<N> {
    pub const fn new(role: Role, local_limit: u32) -> Self {
        Self {
            role,
            streams: [Stream {
                id: 0,
                state: State::Closed,
            }; N],
            local_high: 0,
            remote_high: 0,
            peer_limit: u32::MAX,
            local_limit,
            closed: false,
            output: None,
        }
    }

    fn local(&self, stream: u32) -> bool {
        match self.role {
            Role::Client => stream % 2 == 1,
            Role::Server => stream & 1 == 0,
        }
    }

    pub fn state(&self, stream: u32) -> Result<State, ErrorCode> {
        if stream == 0 || stream > 0x7fff_ffff {
            return Err(ErrorCode::ProtocolError);
        }
        let high = if self.local(stream) {
            self.local_high
        } else {
            self.remote_high
        };
        let mut state = if stream <= high {
            State::Closed
        } else {
            State::Idle
        };
        let mut index = 0usize;
        while index < N {
            if let Some(entry) = self.streams.get(index)
                && entry.id == stream
            {
                state = entry.state;
            }
            index = index.saturating_add(1);
        }
        Ok(state)
    }

    pub fn active_streams(&self, local: bool) -> u32 {
        let mut count = 0u32;
        let mut index = 0usize;
        while index < N {
            if let Some(entry) = self.streams.get(index)
                && entry.id != 0
                && self.local(entry.id) == local
                && active(entry.state)
            {
                count = count.saturating_add(1);
            }
            index = index.saturating_add(1);
        }
        count
    }

    fn store(&mut self, stream: u32, state: State) -> bool {
        let mut index = 0usize;
        let mut slot = N;
        let mut vacant = N;
        while index < N {
            if let Some(entry) = self.streams.get(index) {
                if entry.id == stream {
                    slot = index;
                } else if entry.id == 0 && vacant == N {
                    vacant = index;
                }
            }
            index = index.saturating_add(1);
        }
        if slot == N && state != State::Closed {
            slot = vacant;
        }
        if let Some(entry) = self.streams.get_mut(slot) {
            *entry = if state == State::Closed {
                Stream {
                    id: 0,
                    state: State::Closed,
                }
            } else {
                Stream { id: stream, state }
            };
            true
        } else {
            state == State::Closed
        }
    }

    fn remember(&mut self, stream: u32) {
        if self.local(stream) {
            self.local_high = self.local_high.max(stream);
        } else {
            self.remote_high = self.remote_high.max(stream);
        }
    }

    fn refuse(&mut self, direction: Direction, stream: u32) -> Decision {
        // A received identifier has been used even when admission is refused.
        // A refused local send has not appeared on the wire.
        if direction == Direction::Receive {
            self.remember(stream);
            self.store(stream, State::Closed);
        }
        Decision::Refused
    }

    fn frame(&mut self, direction: Direction, stream: u32, message: Message) -> Decision {
        let state = match self.state(stream) {
            Ok(state) => state,
            Err(error) => return Decision::ConnectionError(error),
        };
        if matches!(message, Message::Priority) {
            return Decision::Accepted;
        }
        if state == State::Idle && matches!(message, Message::Headers { .. }) {
            let client = matches!(
                (self.role, direction),
                (Role::Client, Direction::Send) | (Role::Server, Direction::Receive)
            );
            if !client || stream % 2 != 1 {
                return Decision::ConnectionError(ErrorCode::ProtocolError);
            }
        }
        let next = match transition(state, direction, message) {
            Ok(next) => next,
            Err(ErrorCode::StreamClosed) => {
                if direction == Direction::Receive {
                    self.store(stream, State::Closed);
                }
                return Decision::StreamError(ErrorCode::StreamClosed);
            }
            Err(error) => return Decision::ConnectionError(error),
        };
        if let Message::PushPromise { promised } = message {
            let server = matches!(
                (self.role, direction),
                (Role::Server, Direction::Send) | (Role::Client, Direction::Receive)
            );
            if !server
                || stream % 2 != 1
                || promised % 2 != 0
                || !matches!(self.state(promised), Ok(State::Idle))
            {
                return Decision::ConnectionError(ErrorCode::ProtocolError);
            }
            let reserved = match direction {
                Direction::Send => State::ReservedLocal,
                Direction::Receive => State::ReservedRemote,
            };
            if !self.store(promised, reserved) {
                return Decision::ConnectionError(ErrorCode::EnhanceYourCalm);
            }
            self.remember(promised);
        } else {
            // Opening and END_STREAM are separate transitions. Even an opening
            // HEADERS that immediately closes a reserved stream needs credit.
            let opening = matches!(message, Message::Headers { .. })
                && matches!(
                    state,
                    State::Idle | State::ReservedLocal | State::ReservedRemote
                );
            if opening {
                let local = self.local(stream);
                let limit = if local {
                    self.peer_limit
                } else {
                    self.local_limit
                };
                if self.active_streams(local) >= limit {
                    return self.refuse(direction, stream);
                }
            }
            if !self.store(stream, next) {
                return self.refuse(direction, stream);
            }
            if state == State::Idle && next != State::Idle {
                self.remember(stream);
            }
        }
        Decision::Accepted
    }

    fn apply(&mut self, input: Input) -> Decision {
        if self.closed {
            return Decision::ConnectionError(ErrorCode::ProtocolError);
        }
        let decision = match input {
            Input::PeerLimit(limit) => {
                self.peer_limit = limit;
                Decision::Accepted
            }
            Input::LocalLimit(limit) => {
                self.local_limit = limit;
                Decision::Accepted
            }
            Input::Frame {
                direction,
                stream,
                message,
            } => self.frame(direction, stream, message),
        };
        if matches!(
            input,
            Input::Frame {
                direction: Direction::Receive,
                ..
            }
        ) && matches!(decision, Decision::ConnectionError(_))
        {
            self.closed = true;
        }
        decision
    }
}

impl<const N: usize> SM<Input> for Http2<N> {
    fn step<I: Source<Input>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.output.is_some() {
            return None;
        }
        match inputs.next() {
            Some(input) => {
                let decision = self.apply(input);
                self.output = Some(Output { input, decision });
                Some(now)
            }
            None => None,
        }
    }
}

impl<const N: usize> Source<Output> for Http2<N> {
    fn next(&mut self) -> Option<Output> {
        self.output.take()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::FromIter;

    fn headers(direction: Direction, stream: u32, end_stream: bool) -> Input {
        Input::Frame {
            direction,
            stream,
            message: Message::Headers { end_stream },
        }
    }

    fn reset(direction: Direction, stream: u32) -> Input {
        Input::Frame {
            direction,
            stream,
            message: Message::Reset,
        }
    }

    #[test]
    fn local_refusal_preserves_every_field() {
        for limit in 0..=4 {
            let mut machine = Http2::<4>::new(Role::Client, 4);
            machine.apply(Input::PeerLimit(limit));
            for id in (1..=7).step_by(2).take(limit as usize) {
                assert!(matches!(
                    machine.apply(headers(Direction::Send, id, false)),
                    Decision::Accepted
                ));
            }
            let before = machine.clone();
            let decision = machine.apply(headers(Direction::Send, 9, false));
            assert!(matches!(decision, Decision::Refused));
            assert!(machine == before);
        }
    }

    #[test]
    fn reset_releases_credit_before_the_next_stream() {
        for role in [Role::Client, Role::Server] {
            let direction = match role {
                Role::Client => Direction::Send,
                Role::Server => Direction::Receive,
            };
            let mut machine = Http2::<1>::new(role, 1);
            machine.apply(Input::PeerLimit(1));
            for id in (1..=511).step_by(2) {
                assert!(matches!(
                    machine.apply(headers(direction, id, false)),
                    Decision::Accepted
                ));
                let before = machine.active_streams(role == Role::Client);
                assert!(matches!(
                    machine.apply(reset(direction, id)),
                    Decision::Accepted
                ));
                assert!(machine.active_streams(role == Role::Client) < before);
                assert!(machine.streams.iter().all(|entry| entry.id == 0));
                let closed = machine.clone();
                assert!(matches!(
                    machine.apply(reset(Direction::Receive, id)),
                    Decision::Accepted
                ));
                assert!(machine == closed);
            }
        }
    }

    #[test]
    fn half_closed_streams_consume_credit_until_both_ends_close() {
        let mut machine = Http2::<2>::new(Role::Client, 2);
        machine.apply(Input::PeerLimit(1));
        assert!(matches!(
            machine.apply(headers(Direction::Send, 1, true)),
            Decision::Accepted
        ));
        let before = machine.clone();
        assert!(matches!(
            machine.apply(headers(Direction::Send, 3, false)),
            Decision::Refused
        ));
        assert!(machine == before);
        assert!(matches!(
            machine.apply(headers(Direction::Receive, 1, true)),
            Decision::Accepted
        ));
        assert!(machine.active_streams(true) < before.active_streams(true));
        assert!(matches!(
            machine.apply(headers(Direction::Send, 3, false)),
            Decision::Accepted
        ));
    }

    #[test]
    fn reservations_need_no_credit_but_activation_does() {
        let mut machine = Http2::<3>::new(Role::Server, 3);
        assert!(matches!(
            machine.apply(headers(Direction::Receive, 1, false)),
            Decision::Accepted
        ));
        machine.apply(Input::PeerLimit(0));
        let promise = Input::Frame {
            direction: Direction::Send,
            stream: 1,
            message: Message::PushPromise { promised: 2 },
        };
        let before = machine.active_streams(true);
        assert!(matches!(machine.apply(promise), Decision::Accepted));
        assert!(machine.active_streams(true) == before);
        let reserved = machine.clone();
        assert!(matches!(
            machine.apply(headers(Direction::Send, 2, true)),
            Decision::Refused
        ));
        assert!(machine == reserved);
        machine.apply(Input::PeerLimit(1));
        assert!(matches!(
            machine.apply(headers(Direction::Send, 2, true)),
            Decision::Accepted
        ));
        assert!(machine.streams.iter().all(|entry| entry.id != 2));
    }

    #[test]
    fn refused_received_identifiers_cannot_be_reused() {
        let mut machine = Http2::<2>::new(Role::Server, 0);
        assert!(matches!(
            machine.apply(headers(Direction::Receive, 5, false)),
            Decision::Refused
        ));
        machine.apply(Input::LocalLimit(2));
        for id in [1, 3, 5] {
            assert!(matches!(machine.state(id), Ok(State::Closed)));
            machine.apply(headers(Direction::Receive, id, false));
            assert!(machine.streams.iter().all(|entry| entry.id == 0));
        }
        assert!(matches!(
            machine.apply(headers(Direction::Receive, 7, false)),
            Decision::Accepted
        ));
    }

    #[test]
    fn capacity_is_an_admission_limit_even_without_a_peer_limit() {
        let mut full = Http2::<1>::new(Role::Client, u32::MAX);
        full.apply(headers(Direction::Send, 1, false));
        let before = full.clone();
        assert!(matches!(
            full.apply(headers(Direction::Send, 3, false)),
            Decision::Refused
        ));
        assert!(full == before);
        let mut empty = Http2::<0>::new(Role::Client, u32::MAX);
        let before = empty.clone();
        assert!(matches!(
            empty.apply(headers(Direction::Send, 1, false)),
            Decision::Refused
        ));
        assert!(empty == before);
    }

    #[test]
    fn lowered_limits_preserve_existing_streams() {
        let mut machine = Http2::<3>::new(Role::Client, 3);
        for id in [1, 3, 5] {
            machine.apply(headers(Direction::Send, id, false));
        }
        let streams = machine.streams;
        machine.apply(Input::PeerLimit(0));
        assert!(machine.streams == streams);
        let before = machine.clone();
        assert!(matches!(
            machine.apply(headers(Direction::Send, 7, false)),
            Decision::Refused
        ));
        assert!(machine == before);
        machine.apply(reset(Direction::Receive, 3));
        assert!(machine.active_streams(true) < before.active_streams(true));
    }

    #[test]
    fn idle_resets_and_invalid_identifiers_do_not_allocate() {
        for id in [0, 1, 2, 0x8000_0000, u32::MAX] {
            let mut machine = Http2::<2>::new(Role::Server, 2);
            assert!(matches!(
                machine.apply(reset(Direction::Receive, id)),
                Decision::ConnectionError(_)
            ));
            assert!(machine.streams.iter().all(|entry| entry.id == 0));
            let terminal = machine.clone();
            machine.apply(headers(Direction::Receive, 3, false));
            assert!(machine == terminal);
        }
    }

    #[test]
    fn priority_never_creates_a_stream() {
        let mut machine = Http2::<0>::new(Role::Server, 0);
        let before = machine.clone();
        for id in [1, 2, 0x7fff_ffff] {
            assert!(matches!(
                machine.apply(Input::Frame {
                    direction: Direction::Receive,
                    stream: id,
                    message: Message::Priority
                }),
                Decision::Accepted
            ));
            assert!(machine == before);
        }
    }

    #[test]
    fn output_backpressure_preserves_the_next_input() {
        let mut machine = Http2::<2>::new(Role::Server, 2);
        let mut inputs = FromIter(
            [
                headers(Direction::Receive, 1, false),
                reset(Direction::Receive, 1),
            ]
            .into_iter(),
        );
        assert!(machine.step(Time(10), &mut inputs).is_some());
        let before = machine.clone();
        assert!(machine.step(Time(20), &mut inputs).is_none());
        assert!(machine == before);
        assert!(matches!(
            machine.next(),
            Some(Output {
                decision: Decision::Accepted,
                ..
            })
        ));
        assert!(machine.step(Time(20), &mut inputs).is_some());
        assert!(machine.active_streams(false) < before.active_streams(false));
        assert!(matches!(
            machine.next(),
            Some(Output {
                decision: Decision::Accepted,
                ..
            })
        ));
        assert!(machine.step(Time(30), &mut inputs).is_none());
    }
}
