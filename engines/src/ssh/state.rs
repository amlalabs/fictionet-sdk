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

pub(crate) fn transition(state: State, message: Message) -> Option<State> {
    match (state, message) {
        (State::Closed, _) => None,
        (_, Message::Disconnect) => Some(State::Closed),
        (State::Version, Message::Version) => Some(State::Algorithms),
        (State::Algorithms, Message::Algorithms) => Some(State::Exchange),
        (State::Exchange, Message::Exchange) => Some(State::NewKeys),
        (State::NewKeys, Message::NewKeys) => Some(State::Service),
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
