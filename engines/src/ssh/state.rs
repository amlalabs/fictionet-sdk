//! Transport ordering from RFC 4253, and service ordering from RFC 4252.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Version,
    Algorithms,
    Exchange,
    NewKeys,
    Service,
    Authentication,
    Connection,
    Closed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Message {
    Version,
    Algorithms,
    Exchange,
    NewKeys,
    Service,
    Authentication,
    Authenticated,
    Connection,
    Ignore,
    Disconnect,
}

pub(crate) fn transition(state: State, message: Message, resume: State) -> Option<State> {
    match (state, message) {
        (State::Closed, _) => None,
        (_, Message::Disconnect) => Some(State::Closed),
        (State::Version, Message::Version) => Some(State::Algorithms),
        (State::Algorithms, Message::Algorithms) => Some(State::Exchange),
        (State::Exchange, Message::Exchange) => Some(State::NewKeys),
        (State::NewKeys, Message::NewKeys) => match resume {
            State::Service | State::Authentication | State::Connection => Some(resume),
            _ => None,
        },
        (State::Service, Message::Service) => Some(State::Authentication),
        (State::Authentication, Message::Authentication) => Some(State::Authentication),
        (State::Authentication, Message::Authenticated) => Some(State::Connection),
        (State::Connection, Message::Connection) => Some(State::Connection),
        (State::Service | State::Authentication | State::Connection, Message::Algorithms) => {
            Some(State::Exchange)
        }
        (State::Version, Message::Ignore) => None,
        (_, Message::Ignore) => Some(state),
        _ => None,
    }
}

pub(crate) fn increase(window: u32, bytes: u32) -> Option<u32> {
    window.checked_add(bytes)
}

pub(crate) fn decrease(window: u32, bytes: u32, packet: u32) -> Option<u32> {
    if bytes > packet {
        None
    } else {
        window.checked_sub(bytes)
    }
}

pub(crate) fn name(next: u64) -> Option<(u64, u64)> {
    match next.checked_add(1) {
        Some(after) => Some((next, after)),
        None => None,
    }
}

pub(crate) fn grant(window: u32, buffered: u32, credit: u32, capacity: u32) -> Option<u32> {
    match capacity.checked_sub(buffered) {
        Some(room) => {
            let available = if window < room { window } else { room };
            available.checked_sub(credit)
        }
        None => None,
    }
}
