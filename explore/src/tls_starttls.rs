//! STARTTLS schedules drive the mail session shared with the integration tests.
//! The key is the state the code holds: the session's input, output and
//! counts, the TLS session it negotiated (the secure layer's and the TLS
//! layer's snapshots), what the switch holds, and what the harness holds.
//! This finite exploration covers plaintext input and the write fence;
//! the integration tests exercise the subsequent cryptographic handshake.

use crate::{Bounds, Model, Report, StateKey, explore};
use fictionet::Seed;
use fictionet::stdlib::{
    layer::{
        Admit, ByteStream, Env, Handoff, Handover, Harness, Layer, StreamCommand, StreamEvent,
        Successor, Switch, Top,
    },
    network::ConnInfo,
    services::tls::{SecureSnapshot, TlsHeld, TlsSnapshot},
};
use fictionet::time::Instant;
use std::{
    convert::Infallible,
    sync::{Arc, Mutex},
    time::Duration,
};

#[path = "../../tests/support/starttls.rs"]
#[allow(dead_code)]
mod session;
use session::{Careless, Mail, Secured};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Part {
    Careful,
    HandsOver,
    Refuses,
    KeepsParsing,
    SwitchesEarly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Property {
    NoPlainPastBoundary,
    NoPlaintextReplay,
    PlaintextFence,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Receive(usize),
    Write(usize),
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, fictionet_buf::Audit)]
struct Trace {
    plaintext_replies: usize,
    replayed: Vec<Vec<u8>>,
    fence: Option<(u64, u64)>,
}

#[derive(fictionet_buf::Audit)]
struct Plain {
    mail: Mail,
    #[audit(skip)]
    part: Part,
    trace: Arc<Mutex<Trace>>,
}

impl Plain {
    fn receive(&mut self, env: &mut Env<'_, Infallible>, event: StreamEvent) -> Admit<StreamEvent> {
        if self.part == Part::KeepsParsing && self.mail.next.is_some() {
            let next = self.mail.next.take();
            let admit = self.mail.on_event(env, event).unwrap();
            self.mail.next = next;
            return admit;
        }
        self.mail.on_event(env, event).unwrap()
    }
}

impl Layer for Plain {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = <Mail as Layer>::Work;
    type Done = Option<String>;
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        let boundary = self.mail.next.is_some();
        let before = self.mail.out.len();
        let admit = self.receive(env, event);
        let replies = self.mail.out.len().saturating_sub(before);
        if boundary {
            self.trace.lock().unwrap().plaintext_replies += replies;
        } else if self.mail.next.is_some() {
            self.trace.lock().unwrap().plaintext_replies += replies.saturating_sub(1);
        }
        Ok(admit)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }
    fn take_command(&mut self, env: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
        self.mail.take_command(env)
    }
    fn take_event(&mut self) -> Option<Infallible> {
        None
    }
    fn take_work(&mut self) -> Option<Self::Work> {
        self.mail.take_work()
    }
    fn on_done(
        &mut self,
        env: &mut Env<'_, Infallible>,
        done: Option<String>,
    ) -> Result<(), Infallible> {
        self.mail.on_done(env, done)
    }
    fn is_terminal(&self) -> bool {
        self.mail.is_terminal()
    }
}

impl Handoff for Plain {
    type Next = (Secured, Arc<Mutex<Trace>>);
    fn handover(&mut self) -> Option<Handover<Self::Next, ByteStream, Top>> {
        let produced = self.mail.produced;
        let written = self.mail.written;
        let handover = if self.part == Part::SwitchesEarly && self.mail.out.is_empty() {
            Handover {
                next: *self.mail.next.take()?,
                below: std::mem::take(&mut self.mail.below),
                above: Vec::new(),
            }
        } else {
            self.mail.handover()?
        };
        self.trace.lock().unwrap().fence = Some((produced, written));
        Some(Handover {
            next: (handover.next, self.trace.clone()),
            below: handover.below,
            above: handover.above,
        })
    }
}

/// The replacement successor changes only the public inheritance policy.
/// Every delivered event still reaches the real Secure and TLS layers.
#[derive(fictionet_buf::Audit)]
struct Success<const INHERIT: bool> {
    secure: Secured,
    trace: Arc<Mutex<Trace>>,
}

impl<const INHERIT: bool> Successor<(Secured, Arc<Mutex<Trace>>)> for Success<INHERIT> {
    fn succeed((secure, trace): (Secured, Arc<Mutex<Trace>>)) -> Self {
        Self { secure, trace }
    }
    fn inherits(event: &StreamEvent) -> bool {
        INHERIT || <Secured as Successor<Secured>>::inherits(event)
    }
}

impl<const INHERIT: bool> Layer for Success<INHERIT> {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = <Secured as Layer>::Report;
    type Timer = <Secured as Layer>::Timer;
    type Work = <Secured as Layer>::Work;
    type Done = <Secured as Layer>::Done;
    type Error = <Secured as Layer>::Error;
    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        if let StreamEvent::Data(bytes) = &event
            && !bytes.is_empty()
        {
            self.trace.lock().unwrap().replayed.push(bytes.to_vec());
        }
        self.secure.on_event(env, event)
    }
    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Self::Error> {
        self.secure.on_command(env, command)
    }
    fn advance(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Result<bool, Self::Error> {
        self.secure.advance(env)
    }
    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamCommand> {
        self.secure.take_command(env)
    }
    fn take_event(&mut self) -> Option<Infallible> {
        self.secure.take_event()
    }
    fn take_work(&mut self) -> Option<Self::Work> {
        self.secure.take_work()
    }
    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        self.secure.on_done(env, done)
    }
    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        self.secure.on_timer(env, timer)
    }
    fn is_terminal(&self) -> bool {
        self.secure.is_terminal()
    }
    fn depth(&self) -> usize {
        self.secure.depth()
    }
    fn waits_for_memory(&self) -> bool {
        self.secure.waits_for_memory()
    }
    fn take_urgent(&mut self) -> Option<Infallible> {
        self.secure.take_urgent()
    }
    fn report_bytes(report: &Self::Report) -> Option<usize> {
        Secured::report_bytes(report)
    }
}

pub struct Starttls<const INHERIT: bool> {
    config: Arc<rustls::ServerConfig>,
    /// The run state each schedule's TLS starts from, forked for it: the
    /// run's randomness and date, and the config's session store.
    shared: rustls::RunState,
    pub part: Part,
}

impl<const INHERIT: bool> Starttls<INHERIT> {
    pub fn new(part: Part) -> Self {
        let saved = Arc::new(Mutex::new(None));
        let result = saved.clone();
        fictionet::block_on(fictionet::lab(Seed::from_u64(41), move |cx| async move {
            use fictionet::stdlib::{
                protocols::x509::{Time, Validity},
                services::ca::Ca,
            };
            let ca = Ca::new(&cx, "Test CA")?;
            let leaf = ca.issue(
                &cx,
                &["mail.test"],
                Validity {
                    not_before: Time::from_unix(946684800)?,
                    not_after: Time::from_unix(4102444800)?,
                },
            )?;
            let config = leaf.server_config(&fictionet::stdlib::layer::Budget::unlimited())?;
            let mut shared = fictionet::stdlib::services::tls::run_state(
                &cx,
                std::time::SystemTime::UNIX_EPOCH + Duration::from_secs(1_800_000_000),
            );
            if let Some(sessions) = config.sessions {
                shared.server_sessions = Box::new(sessions);
            }
            *result.lock().unwrap() = Some((config.config, shared));
            Ok(())
        }))
        .unwrap();
        let (config, shared) = saved.lock().unwrap().take().unwrap();
        Self {
            config,
            shared,
            part,
        }
    }
}

pub struct State<const INHERIT: bool> {
    harness: Harness<Switch<Plain, Success<INHERIT>>>,
    trace: Arc<Mutex<Trace>>,
    sent: usize,
    /// The last move let the client take one byte of a longer reply.
    split: bool,
    failed: bool,
}

/// What the mail session holds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Session {
    input: Vec<u8>,
    out: Vec<Vec<u8>>,
    produced: u64,
    written: u64,
    next: Option<(SecureSnapshot, TlsSnapshot)>,
    below: Vec<TlsHeld>,
    input_over: bool,
    end_sent: bool,
    waiting: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    session: Option<Session>,
    /// Whether the switch owes a drop, and how many events it holds.
    switch: (bool, Vec<TlsHeld>),
    trace: Trace,
    output: Vec<u8>,
    unread: usize,
    room: Option<usize>,
    sent: usize,
    split: bool,
    failed: bool,
}

impl<const INHERIT: bool> StateKey for State<INHERIT> {
    type Key = Key;
    type Clock = u8;
    fn key(&self) -> Key {
        let switch = self.harness.layer();
        // No time passes in this exploration: every time is from zero.
        let session = switch.first().map(|plain| {
            let mail = &plain.mail;
            Session {
                input: mail.input.clone(),
                out: mail.out.iter().cloned().collect(),
                produced: mail.produced,
                written: mail.written,
                next: mail
                    .next
                    .as_ref()
                    .map(|secure| (secure.snapshot(), secure.tls().snapshot(Instant::ZERO))),
                below: mail.below.iter().map(TlsHeld::event).collect(),
                input_over: mail.input_over,
                end_sent: mail.end_sent,
                waiting: mail.waiting,
            }
        });
        let (owed, below, _) = switch.held();
        Key {
            session,
            switch: (owed, below.iter().map(TlsHeld::event).collect()),
            trace: self.trace.lock().unwrap().clone(),
            output: self.harness.output().to_vec(),
            unread: self.harness.unread(),
            room: self.harness.room(),
            sent: self.sent,
            split: self.split,
            failed: self.failed,
        }
    }
    fn clock(&self) -> u8 {
        0
    }
}

// The five input pieces make every coalescing and splitting of these boundaries
// available, including the middle of STARTTLS and the pipelined command.
const INPUT: [&[u8]; 5] = [b"START", b"TLS\r\n", b"E", b"HLO", b"\r\n"];

impl<const INHERIT: bool> Model for Starttls<INHERIT> {
    type State = State<INHERIT>;
    type Choice = Choice;
    type Violation = Property;
    fn start(&self) -> Self::State {
        let trace = Arc::new(Mutex::new(Trace::default()));
        let mut mail = Mail::plain(
            ConnInfo::default(),
            self.config.clone(),
            fictionet_buf::Fork::fork(&self.shared),
            Duration::from_secs(10),
        );
        mail.careless = match self.part {
            Part::HandsOver => Some(Careless::HandsOver),
            Part::Refuses => Some(Careless::Refuses),
            _ => None,
        };
        let plain = Plain {
            mail,
            part: self.part,
            trace: trace.clone(),
        };
        let mut harness = Harness::new(Seed::from_u64(9), Switch::new(plain));
        harness.settle().unwrap();
        harness.take_output();
        harness.withhold();
        State {
            harness,
            trace,
            sent: 0,
            split: false,
            failed: false,
        }
    }
    fn choices(&self, state: &Self::State, out: &mut Vec<Choice>) {
        if state.failed || state.harness.layer().then().is_some() {
            return;
        }
        if state.harness.unread() == 0 {
            out.extend((state.sent + 1..=INPUT.len()).map(Choice::Receive));
        }
        if let Some(plain) = state.harness.layer().first() {
            let pending = plain.mail.produced - plain.mail.written;
            if pending > 0 {
                out.push(Choice::Write(pending as usize));
                if pending > 1 && !state.split {
                    out.push(Choice::Write(1));
                }
            }
        }
    }
    fn apply(&self, state: &mut Self::State, choice: Choice) {
        state.split = choice == Choice::Write(1);
        let result = match choice {
            Choice::Receive(end) => {
                let bytes = INPUT[state.sent..end].concat();
                state.sent = end;
                state.harness.push(&bytes)
            }
            Choice::Write(n) => state.harness.allow(n),
        };
        state.failed |= result.is_err();
    }
    fn check(&self, state: &Self::State) -> Result<(), Property> {
        let trace = state.trace.lock().unwrap();
        if trace.plaintext_replies > 0 {
            return Err(Property::NoPlainPastBoundary);
        }
        if !trace.replayed.is_empty() {
            return Err(Property::NoPlaintextReplay);
        }
        if trace
            .fence
            .is_some_and(|(produced, written)| produced != written)
        {
            return Err(Property::PlaintextFence);
        }
        Ok(())
    }
    fn settled(&self, state: &Self::State) -> bool {
        state.harness.layer().then().is_some()
    }
}

pub fn run() -> Vec<(Part, Report<Choice, Property>)> {
    [Part::Careful, Part::HandsOver, Part::Refuses]
        .into_iter()
        .map(|part| {
            let model = Starttls::<false>::new(part);
            (
                part,
                explore(
                    &model,
                    Bounds {
                        states: 100_000,
                        depth: 30,
                    },
                ),
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Verdict, replay};
    #[test]
    fn plaintext_stops_and_the_switch_enforces_the_boundary() {
        for (part, report) in run() {
            assert!(
                matches!(report.verdict, Verdict::Holds),
                "{part:?}: {report}"
            );
        }
    }
    fn wrong<const INHERIT: bool>(part: Part, expected: Property) {
        let model = Starttls::<INHERIT>::new(part);
        let report = explore(
            &model,
            Bounds {
                states: 100_000,
                depth: 30,
            },
        );
        let Verdict::Violated { path, violation } = &report.verdict else {
            panic!("{report}")
        };
        assert_eq!(*violation, expected);
        assert_eq!(model.check(&replay(&model, path)), Err(expected));
    }
    #[test]
    fn wrong_public_parts_break_the_named_properties() {
        wrong::<false>(Part::KeepsParsing, Property::NoPlainPastBoundary);
        wrong::<false>(Part::SwitchesEarly, Property::PlaintextFence);
        wrong::<true>(Part::HandsOver, Property::NoPlaintextReplay);
        wrong::<true>(Part::Refuses, Property::NoPlaintextReplay);
    }
}
