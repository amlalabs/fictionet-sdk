//! RFC 9113's stream rules on the production sans-I/O `Session`, reading
//! the client's direction.
//!
//! The client sends any frame of an alphabet (DATA, HEADERS, CONTINUATION,
//! PRIORITY, RST_STREAM, WINDOW_UPDATE and PUSH_PROMISE, with END_STREAM
//! and END_HEADERS on or off, and with what may be wrong with each),
//! encoded on the wire and delivered through [`Session::push`]. The caller's
//! moves are choices too: the server resets a stream and tells the
//! direction ([`Session::peer_reset`]), the server's END_STREAM, which only
//! the other direction reads, and [`Session::retire`] on a stream that is
//! over. The reaction is read from the events and errors `Session` gives,
//! with the caller acting on a stream error as the server's connection
//! does, and judged by the same [`Streams::receive`] the server is.
//!
//! `Session` leaves part of the rules to its caller, as its documentation
//! says ("Idle-stream checks and stream ownership belong to the caller",
//! "The caller coordinates request IDs", and GOAWAY), so it is judged on
//! the rules a direction owns, [`Rule::DIRECTION`].

use crate::http2_layer_streams::{Reference, encode, framed};
use crate::http2_stream_rules::{
    Broken, Code, Flaw, Frame, Kind, Reaction, Rule, State as Rfc, Streams,
};
use crate::{Model, StateKey};
use fictionet::stdlib::protocols::http2::{self as h2, Event, Session, SessionControl, SessionKey};

/// The client's streams; PRIORITY also goes on the even stream.
const ODD: [u32; 2] = [1, 3];
const EVEN: u32 = 2;
/// How many frames the client sends.
const FRAMES: u8 = 4;

/// RFC 9113's stream rules on the production `Session`, with one of its
/// rules broken or none.
pub struct SessionStreams {
    /// The rule of the direction broken, if any.
    pub control: SessionControl,
    /// The client sends no block HPACK cannot decode.
    pub decodable_only: bool,
}

/// One thing the client or the caller does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// The client sends a frame.
    Send(Frame),
    /// The server resets stream `id`, and the caller tells the direction.
    PeerReset(u32),
    /// The server ends its half of stream `id`.
    ServerEnd(u32),
    /// The caller retires stream `id`, which is over.
    Retire(u32),
}

/// The production direction, the RFC's streams beside it, and the client.
pub struct State {
    session: Session,
    rules: Streams,
    reference: Reference,
    remaining: u8,
    /// Streams the caller retired.
    retired: Vec<u32>,
    broken: Option<Broken>,
}

/// Everything in [`State`] that changes what may come next.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    session: SessionKey,
    rules: Streams,
    reference: Reference,
    remaining: u8,
    retired: Vec<u32>,
    broken: Option<Broken>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            session: self.session.exploration_key(),
            rules: self.rules.clone(),
            reference: self.reference.clone(),
            remaining: self.remaining,
            retired: self.retired.clone(),
            broken: self.broken.clone(),
        }
    }

    fn clock(&self) -> u8 {
        0
    }
}

/// Pushes `bytes` and drains every event and error they give.
fn feed(session: &mut Session, bytes: &[u8]) -> Vec<Result<Event, h2::Error>> {
    assert_eq!(
        session.push(bytes),
        bytes.len(),
        "the direction takes a frame"
    );
    let mut out = Vec::new();
    while let Some(event) = session.next() {
        out.push(event);
    }
    out
}

impl SessionStreams {
    /// The frames the client may send.
    fn alphabet(&self, out: &mut Vec<Frame>) {
        let frame = |kind, stream, end_stream, end_headers, flaw| Frame {
            kind,
            stream,
            end_stream,
            end_headers,
            flaw,
        };
        let keep = |flaw: &Flaw| !(self.decodable_only && *flaw == Flaw::Undecodable);
        for id in ODD {
            for end in [false, true] {
                out.push(frame(Kind::Data, id, end, false, Flaw::None));
                for done in [false, true] {
                    for flaw in [
                        Flaw::None,
                        Flaw::SelfDependent,
                        Flaw::OverList,
                        Flaw::Undecodable,
                    ]
                    .into_iter()
                    .filter(keep)
                    {
                        out.push(frame(Kind::Headers, id, end, done, flaw));
                    }
                }
            }
            for done in [false, true] {
                for flaw in [Flaw::None, Flaw::Undecodable].into_iter().filter(keep) {
                    out.push(frame(Kind::Continuation, id, false, done, flaw));
                }
                out.push(frame(Kind::PushPromise, id, false, done, Flaw::None));
            }
            out.push(frame(Kind::Reset, id, false, false, Flaw::None));
            out.push(frame(Kind::WindowUpdate, id, false, false, Flaw::None));
        }
        for id in [ODD[0], EVEN, ODD[1]] {
            for flaw in [Flaw::None, Flaw::Length, Flaw::SelfDependent] {
                out.push(frame(Kind::Priority, id, false, false, flaw));
            }
        }
    }

    /// The reaction the direction's events show to frame `f`, with the
    /// caller acting on a stream error as the server's connection does: a
    /// reset on an open or closed stream, which it tells the direction,
    /// nothing on a stream it reset, and a connection error on an idle one.
    /// `None` if what the direction did is no one reaction.
    fn reaction(
        s: &mut State,
        f: &Frame,
        events: Vec<Result<Event, h2::Error>>,
    ) -> Option<Reaction> {
        let mut events = events.into_iter();
        let event = events.next();
        if events.next().is_some() {
            return None;
        }
        Some(match event {
            None if matches!(
                f.kind,
                Kind::Headers | Kind::Continuation | Kind::PushPromise
            ) && !f.end_headers =>
            {
                Reaction::Wait
            }
            None => Reaction::Drop,
            Some(Err(error)) => Reaction::Connection(Code::of(error.code as u32)),
            Some(Ok(Event::StreamError { stream, error })) => {
                let code = Code::of(error.code as u32);
                if s.rules.state(stream) == Rfc::Idle {
                    Reaction::Connection(code)
                } else if s.rules.must_discard(stream) {
                    Reaction::Drop
                } else {
                    s.session.peer_reset(stream);
                    Reaction::Reset(code)
                }
            }
            Some(Ok(Event::Headers { .. } | Event::Trailers { .. } | Event::Data { .. })) => {
                Reaction::Take
            }
            Some(Ok(
                Event::Reset { stream, .. } | Event::WindowUpdate(h2::WindowUpdate { stream, .. }),
            )) => {
                if s.rules.active(stream) {
                    Reaction::Take
                } else {
                    Reaction::Drop
                }
            }
            Some(Ok(Event::Priority(_))) => Reaction::Drop,
            Some(Ok(_)) => return None,
        })
    }

    fn step(&self, s: &mut State, choice: Choice) -> Result<(), Broken> {
        match choice {
            Choice::Send(frame) => {
                s.remaining -= 1;
                let request = s.rules.state(frame.stream) == Rfc::Idle;
                let (bytes, fragment) = encode(&frame, request, [0; 8]);
                let completes = s.reference.send(&s.rules, &frame, fragment.as_deref());
                let events = feed(&mut s.session, &bytes);
                let decoded = completes && s.reference.decoded(s.session.exploration_table());
                let Some(reaction) = Self::reaction(s, &frame, events) else {
                    return Err(Broken {
                        rules: vec![Rule::Refines],
                    });
                };
                s.rules
                    .receive(&frame, reaction, decoded, None, &Rule::DIRECTION)
            }
            Choice::PeerReset(id) => {
                s.session.peer_reset(id);
                s.rules.reset(id)
            }
            Choice::ServerEnd(id) => s.rules.finish(id, false),
            Choice::Retire(id) => {
                s.session.retire(id);
                s.retired.push(id);
                Ok(())
            }
        }
    }
}

impl Model for SessionStreams {
    type State = State;
    type Choice = Choice;
    type Violation = Broken;

    fn start(&self) -> State {
        let mut session = Session::client_side(h2::Limits {
            streams: 1,
            header_list: crate::http2_layer_streams::LIST_LIMIT,
            ..h2::Limits::default()
        });
        session.exploration_control(self.control);
        let mut opening = h2::PREFACE.to_vec();
        opening.extend(framed(4, 0, 0, &[]));
        let events = feed(&mut session, &opening);
        assert!(events.iter().all(Result::is_ok), "the direction opens");
        State {
            session,
            rules: Streams::new(&[ODD[0], EVEN, ODD[1]], usize::MAX, false),
            reference: Reference::default(),
            remaining: FRAMES,
            retired: Vec::new(),
            broken: None,
        }
    }

    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        if s.broken.is_some() || !s.rules.up() || s.session.is_done() {
            return;
        }
        if s.remaining > 0 {
            let mut frames = Vec::new();
            self.alphabet(&mut frames);
            out.extend(frames.into_iter().map(Choice::Send));
        }
        for id in ODD {
            let state = s.rules.state(id);
            if s.rules.active(id) {
                out.push(Choice::PeerReset(id));
            }
            if matches!(state, Rfc::Open | Rfc::HalfClosedRemote) {
                out.push(Choice::ServerEnd(id));
            }
            if state == Rfc::Closed && !s.retired.contains(&id) {
                out.push(Choice::Retire(id));
            }
        }
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        if let Err(broken) = self.step(s, choice) {
            s.broken = Some(broken);
        }
    }

    fn check(&self, s: &State) -> Result<(), Broken> {
        match &s.broken {
            Some(broken) => Err(broken.clone()),
            None => Ok(()),
        }
    }

    fn settled(&self, _: &State) -> bool {
        // The stream rules state no liveness: any state may be the last.
        true
    }
}
