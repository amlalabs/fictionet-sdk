/// Connection termination and handshake phases from RFC 9000 and RFC 9001.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Handshaking,
    Active,
    Confirmed,
    Closing,
    Draining,
    Closed,
}

#[derive(Clone, Copy)]
pub(crate) enum Signal {
    Complete,
    Confirm,
    Close,
    PeerClose,
    Expire,
}

pub(crate) fn transition(state: State, signal: Signal, server: bool) -> State {
    match (state, signal) {
        (State::Closed, _) => State::Closed,
        (State::Draining, Signal::Expire) => State::Closed,
        (State::Draining, _) => State::Draining,
        (State::Closing, Signal::Expire) => State::Closed,
        (_, Signal::PeerClose) => State::Draining,
        (State::Closing, _) => State::Closing,
        (_, Signal::Close) => State::Closing,
        (State::Handshaking, Signal::Complete) => {
            if server {
                State::Confirmed
            } else {
                State::Active
            }
        }
        (State::Active, Signal::Confirm) if !server => State::Confirmed,
        _ => state,
    }
}

pub(crate) fn sending(state: State) -> bool {
    !matches!(state, State::Draining | State::Closed)
}

pub(crate) fn receiving(state: State) -> bool {
    matches!(state, State::Handshaking | State::Active | State::Confirmed)
}

/// Reserving a number happens before encryption, including failed encryption.
pub(crate) fn reserve(next: u64) -> Option<(u64, u64)> {
    if next < 0x4000_0000_0000_0000 {
        Some((next, next + 1))
    } else {
        None
    }
}

/// Retransmissions and overlapping frames preserve the first accepted byte.
pub(crate) fn accept_byte(present: bool, old: u8, incoming: u8) -> u8 {
    if present { old } else { incoming }
}

pub(crate) fn deliver(cursor: usize, limit: usize, present: bool) -> Option<usize> {
    if present && cursor < limit {
        cursor.checked_add(1)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{Signal, State, transition};

    #[test]
    fn peer_confirmation_preserves_every_server_phase() {
        for state in [
            State::Handshaking,
            State::Active,
            State::Confirmed,
            State::Closing,
            State::Draining,
            State::Closed,
        ] {
            assert!(transition(state, Signal::Confirm, true) == state);
        }
    }
}
