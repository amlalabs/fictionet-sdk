/// The certificate-authenticated server path in RFC 8446 Appendix A.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Start,
    Negotiated,
    ServerHello,
    EncryptedExtensions,
    Certificate,
    CertificateVerify,
    WaitFinished,
    Connected,
    Closed,
    Failed,
}

#[derive(Clone, Copy)]
pub(crate) enum Event {
    ClientHello,
    ServerHello,
    EncryptedExtensions,
    Certificate,
    CertificateVerify,
    Finished,
    KeyUpdate,
    Application,
    ChangeCipherSpec,
    Close,
    Invalid,
}

pub(crate) fn application_allowed(state: State) -> bool {
    matches!(state, State::Connected)
}

pub(crate) fn transition(state: State, event: Event, verified: bool, boundary: bool) -> State {
    match (state, event) {
        (State::Closed, _) => State::Closed,
        (State::Failed, _) => State::Failed,
        (_, Event::Close) => State::Closed,
        (State::Start, Event::ClientHello) if verified && boundary => State::Negotiated,
        (State::Negotiated, Event::ServerHello) if boundary => State::ServerHello,
        (State::ServerHello, Event::EncryptedExtensions) => State::EncryptedExtensions,
        (State::EncryptedExtensions, Event::Certificate) => State::Certificate,
        (State::Certificate, Event::CertificateVerify) => State::CertificateVerify,
        (State::CertificateVerify, Event::Finished) if boundary => State::WaitFinished,
        (State::WaitFinished, Event::Finished) if verified && boundary => State::Connected,
        (State::Connected, Event::Application) => State::Connected,
        (State::Connected, Event::KeyUpdate) if verified && boundary => State::Connected,
        (
            State::Negotiated
            | State::ServerHello
            | State::EncryptedExtensions
            | State::Certificate
            | State::CertificateVerify
            | State::WaitFinished,
            Event::ChangeCipherSpec,
        ) if verified => state,
        _ => State::Failed,
    }
}

pub(crate) fn flight_pending(state: State) -> bool {
    matches!(
        state,
        State::Negotiated
            | State::ServerHello
            | State::EncryptedExtensions
            | State::Certificate
            | State::CertificateVerify
    )
}

pub(crate) fn receiving_allowed(state: State) -> bool {
    matches!(state, State::Start | State::WaitFinished | State::Connected)
}

pub(crate) fn delivery_allowed(state: State, ready: bool) -> bool {
    ready && application_allowed(state)
}
