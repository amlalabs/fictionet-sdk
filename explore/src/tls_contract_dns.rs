//! Encrypted DNS fronts with a replaceable negotiation layer and query service.
//!
//! Each episode sends two real requests and chooses their service completion
//! order. TCP, DNS framing and both HTTP versions are production components.
//! The peer independently decodes response identities and HTTP stream routing.

use crate::{Model, StateKey};
use fictionet::stdlib::layer::{Admit, ByteStream, Env, Layer, StreamCommand, StreamEvent};
use fictionet::stdlib::network::{ConnectionExt, ip, tcp};
use fictionet::stdlib::protocols::dns::op::{Message, MessageType};
use fictionet::stdlib::services::tls::{self, Handshake};
use fictionet::stdlib::world::net::dns::encrypted::{DnsMutation, Fronts};
use fictionet::stdlib::world::net::{Host, Net, Pools};
use fictionet::{AsyncState, RunProc, Seed};
use fictionet_buf::Audit;
use std::collections::{BTreeMap, VecDeque};
use std::convert::Infallible;
use std::future::{Future, poll_fn};
use std::net::Ipv4Addr;
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};
use std::time::Duration;

const IDS: [u16; 2] = [0x1234, 0x5678];

pub mod lifecycle;

/// The front's application framing and concurrency contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Audit)]
pub enum Mode {
    Dot,
    HttpOne,
    HttpTwo,
}

/// Public replacement service controls and a deliberately stronger claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adapter {
    Correct,
    WrongIdentity,
    ReverseAnswer,
    RequestOrder,
    PrematureEstablished,
}

/// Completion order, input split, and negotiation outcome of one connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Case {
    pub reverse: bool,
    pub split: bool,
    pub failed: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Seen {
    established: bool,
    admitted: Vec<u16>,
    completed: Vec<u16>,
    received: Vec<(u32, u16)>,
    timing: bool,
    malformed: bool,
    /// The server ended the connection within a second of its last
    /// answer, the client having ended its side.
    ended: bool,
    finished: bool,
}

#[derive(Default)]
struct Pending {
    waiters: Vec<Waker>,
}

/// The replacement service's answer: a step that polls its function with
/// the waker of the run's task it is stepped in, which the other query
/// wakes once this one may be answered.
struct Polled<F>(F);

impl<F> fictionet::world::Step<AsyncState, RunProc> for Polled<F>
where
    F: FnMut(&Waker) -> Poll<Option<Vec<u8>>>,
{
    type Output = Option<Vec<u8>>;

    fn step(
        &mut self,
        env: &mut fictionet::world::Env<'_, AsyncState, RunProc>,
    ) -> Poll<Option<Vec<u8>>> {
        let waker = env.task_waker();
        (self.0)(&waker)
    }
}

#[derive(Audit)]
struct Transport {
    events: VecDeque<StreamEvent>,
    commands: VecDeque<StreamCommand>,
    mode: Mode,
    fail: bool,
    decided: bool,
    reset: bool,
    premature: bool,
    #[audit(skip)]
    seen: Arc<Mutex<Seen>>,
}
impl tls::Negotiation for Transport {
    fn handshake(&self) -> Handshake<'_> {
        if !self.decided && !self.premature {
            Handshake::Pending
        } else if self.fail {
            Handshake::Failed
        } else {
            Handshake::Established {
                server_name: None,
                alpn: Some(match self.mode {
                    Mode::Dot => b"dot",
                    Mode::HttpOne => b"http/1.1",
                    Mode::HttpTwo => b"h2",
                }),
            }
        }
    }
}
impl Layer for Transport {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = ();
    type Timer = Infallible;
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;
    fn on_event(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        self.events.push_back(event);
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, Infallible> {
        self.commands.push_back(command);
        Ok(Admit::Taken)
    }
    fn advance(&mut self, _: &mut Env<'_, (), Infallible>) -> Result<bool, Infallible> {
        if !self.decided
            && !self.premature
            && self
                .events
                .iter()
                .any(|e| matches!(e, StreamEvent::Data(_)))
        {
            self.decided = true;
            self.seen.lock().unwrap().established = !self.fail;
            return Ok(true);
        }
        Ok(false)
    }
    fn take_command(&mut self, _: &mut Env<'_, (), Infallible>) -> Option<StreamCommand> {
        if matches!(tls::Negotiation::handshake(self), Handshake::Failed) && !self.reset {
            self.reset = true;
            Some(StreamCommand::Reset)
        } else {
            self.commands.pop_front()
        }
    }
    fn take_event(&mut self, _env: &mut Env<'_, Self::Report, Self::Timer>) -> Option<StreamEvent> {
        self.events.pop_front()
    }
}

/// Observations retain semantic response identities, not producer output bytes.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct State {
    case: Option<Case>,
    seen: Seen,
}
impl StateKey for State {
    type Key = Self;
    type Clock = u8;
    fn key(&self) -> Self {
        self.clone()
    }
    fn clock(&self) -> u8 {
        0
    }
}

/// An application or transport contract was broken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    EstablishedOnly,
    CompletedOnce,
    ResponseIdentity,
    ByteOrder,
    ResponseOrder,
    RequestOrder,
    Progress,
}

/// Real front episodes, parameterized by the application protocol and service.
pub struct Contract {
    pub mode: Mode,
    pub adapter: Adapter,
    /// The DNS over TLS rule broken in the fronts, if any.
    pub mutation: DnsMutation,
}

fn frame(out: &mut Vec<u8>, kind: u8, flags: u8, stream: u32, payload: &[u8]) {
    out.extend_from_slice(&(payload.len() as u32).to_be_bytes()[1..]);
    out.extend([kind, flags]);
    out.extend_from_slice(&stream.to_be_bytes());
    out.extend_from_slice(payload);
}

fn requests(mode: Mode) -> Vec<u8> {
    let mut out = Vec::new();
    if mode == Mode::HttpTwo {
        out.extend_from_slice(b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n");
        frame(&mut out, 4, 0, 0, &[]);
    }
    for (index, id) in IDS.into_iter().enumerate() {
        let mut query = Message::query();
        query.metadata.id = id;
        let bytes = query.to_vec().unwrap();
        match mode {
            Mode::Dot => {
                out.extend_from_slice(&(bytes.len() as u16).to_be_bytes());
                out.extend(bytes);
            }
            Mode::HttpOne => {
                out.extend_from_slice(format!("POST /dns-query HTTP/1.1\r\nHost: 192.0.2.10\r\nContent-Type: application/dns-message\r\nContent-Length: {}\r\n\r\n", bytes.len()).as_bytes());
                out.extend(bytes);
            }
            Mode::HttpTwo => {
                let mut fields = vec![0x83, 0x87, 0x04, 10];
                fields.extend_from_slice(b"/dns-query");
                fields.extend([0x01, 10]);
                fields.extend_from_slice(b"192.0.2.10");
                fields.extend([0x0f, 0x10, 23]);
                fields.extend_from_slice(b"application/dns-message");
                let length = bytes.len().to_string();
                fields.extend([0x0f, 0x0d, length.len() as u8]);
                fields.extend_from_slice(length.as_bytes());
                let stream = index as u32 * 2 + 1;
                frame(&mut out, 1, 4, stream, &fields);
                frame(&mut out, 0, 1, stream, &bytes);
            }
        }
    }
    out
}

fn message(bytes: &[u8], target: u32, seen: &mut Seen) {
    match Message::from_vec(bytes) {
        Ok(answer) if answer.metadata.message_type == MessageType::Response => {
            seen.received.push((target, answer.metadata.id))
        }
        _ => seen.malformed = true,
    }
}

fn parse(mode: Mode, bytes: &[u8]) -> Seen {
    let mut seen = Seen::default();
    let mut offset = 0;
    let mut streams: BTreeMap<u32, Vec<u8>> = BTreeMap::new();
    while offset < bytes.len() {
        let rest = &bytes[offset..];
        match mode {
            Mode::Dot => {
                if rest.len() < 2 {
                    break;
                }
                let length = u16::from_be_bytes([rest[0], rest[1]]) as usize;
                if rest.len() < length + 2 {
                    break;
                }
                message(&rest[2..2 + length], 0, &mut seen);
                offset += length + 2;
            }
            Mode::HttpOne => {
                let Some(end) = rest.windows(4).position(|w| w == b"\r\n\r\n") else {
                    break;
                };
                let Ok(headers) = std::str::from_utf8(&rest[..end]) else {
                    seen.malformed = true;
                    break;
                };
                let length = headers.lines().find_map(|line| {
                    let (name, value) = line.split_once(':')?;
                    name.eq_ignore_ascii_case("content-length")
                        .then(|| value.trim().parse::<usize>().ok())
                        .flatten()
                });
                let Some(length) = length else {
                    seen.malformed = true;
                    break;
                };
                if !headers.starts_with("HTTP/1.1 200 ") {
                    seen.malformed = true;
                    break;
                }
                if rest.len() < end + 4 + length {
                    break;
                }
                let target = seen.received.len() as u32;
                message(&rest[end + 4..end + 4 + length], target, &mut seen);
                offset += end + 4 + length;
            }
            Mode::HttpTwo => {
                if rest.len() < 9 {
                    break;
                }
                let length = u32::from_be_bytes([0, rest[0], rest[1], rest[2]]) as usize;
                if rest.len() < 9 + length {
                    break;
                }
                let stream = u32::from_be_bytes(rest[5..9].try_into().unwrap()) & 0x7fff_ffff;
                if rest[3] == 0 {
                    streams
                        .entry(stream)
                        .or_default()
                        .extend_from_slice(&rest[9..9 + length]);
                    if rest[4] & 1 != 0 {
                        message(&streams.remove(&stream).unwrap(), stream, &mut seen);
                    }
                }
                if rest[3] == 3 || rest[3] == 7 {
                    seen.malformed = true;
                }
                offset += 9 + length;
            }
        }
    }
    seen
}

fn episode(
    mode: Mode,
    adapter: Adapter,
    mutation: DnsMutation,
    case: Case,
    request: Vec<u8>,
) -> Seen {
    let seen = Arc::new(Mutex::new(Seen::default()));
    let result = seen.clone();
    fictionet::block_on(fictionet::lab(Seed::from_u64(84), move |cx| async move {
        let service_seen = seen.clone();
        let pending = Arc::new(Mutex::new(Pending::default()));
        let service = move |_: fictionet::stdlib::services::dns::Client, query: Vec<u8>| {
            let seen = service_seen.clone();
            let pending = pending.clone();
            let id = Message::from_vec(&query).unwrap().metadata.id;
            {
                let mut seen = seen.lock().unwrap();
                seen.timing |= !seen.established;
                seen.admitted.push(id);
            }
            for wake in pending.lock().unwrap().waiters.drain(..) {
                wake.wake();
            }
            Polled(move |task: &Waker| {
                let mut seen = seen.lock().unwrap();
                let order = if case.reverse && mode != Mode::HttpOne {
                    [IDS[1], IDS[0]]
                } else {
                    IDS
                };
                if mode != Mode::HttpOne
                    && (seen.admitted.len() != 2 || order[seen.completed.len()] != id)
                {
                    pending.lock().unwrap().waiters.push(task.clone());
                    return Poll::Pending;
                }
                seen.completed.push(id);
                drop(seen);
                for wake in pending.lock().unwrap().waiters.drain(..) {
                    wake.wake();
                }
                let mut answer = Message::from_vec(&query).unwrap();
                answer.metadata.message_type = MessageType::Response;
                if adapter == Adapter::WrongIdentity {
                    answer.metadata.id = if id == IDS[0] { IDS[1] } else { IDS[0] };
                }
                let mut bytes = answer.to_vec().unwrap();
                if adapter == Adapter::ReverseAnswer {
                    bytes.reverse();
                }
                Poll::Ready(Some(bytes))
            })
        };
        let factory_seen = seen.clone();
        let factory = fictionet::run::TlsFactory::new(move |_| Transport {
            events: VecDeque::new(),
            commands: VecDeque::new(),
            mode,
            fail: case.failed,
            decided: false,
            reset: false,
            premature: adapter == Adapter::PrematureEstablished,
            seen: factory_seen.clone(),
        });
        let fronts = Fronts::new(service, |_| {
            panic!("the replacement negotiator does not request a certificate")
        })
        .tls_layer(factory)
        .mutate(mutation);
        let host = Host::new("dns")
            .ipv4_only()
            .at(Ipv4Addr::new(192, 0, 2, 10));
        let host = match mode {
            Mode::Dot => fronts.dot(host),
            _ => fronts.doh(host),
        };
        let (attacher, attachments) = fictionet::attachments();
        Net::new(Pools::NONE)
            .ipv4_only()
            .host("dns", |_| host)
            .start(&cx, attachments)?;
        let (tcp, _, _, _) = ip::split_protocols(&cx, attacher.attach("client")?);
        let client = tcp::endpoint(&cx, tcp, Ipv4Addr::new(10, 0, 0, 2).into());
        let port = if mode == Mode::Dot { 853 } else { 443 };
        let mut conn = cx
            .run(client.connect(&cx, (Ipv4Addr::new(192, 0, 2, 10), port).into()))
            .await?;
        let cut = if case.split { 1 } else { request.len() };
        let _ = cx.until_cancelled(conn.write_all(&request[..cut])).await;
        if cut < request.len() {
            let _ = cx.until_cancelled(conn.write_all(&request[cut..])).await;
        }
        // Over DNS over TLS the client sends nothing more, and the server
        // ends the connection once it has answered.
        if mode == Mode::Dot {
            let _ = cx.until_cancelled(conn.shutdown()).await;
        }
        let mut wire = Vec::new();
        let mut decoded = Seen::default();
        loop {
            let mut bytes = [0; 37];
            match cx.until_cancelled(conn.read(&mut bytes)).await {
                Ok(0) | Err(_) => break,
                Ok(n) => wire.extend_from_slice(&bytes[..n]),
            }
            decoded = parse(mode, &wire);
            if decoded.received.len() == 2 || decoded.malformed {
                break;
            }
        }
        // The server's end, within a second of its last answer: a connection
        // whose queries are all answered and whose client is done ends.
        let ended = mode != Mode::Dot
            || loop {
                let mut bytes = [0; 37];
                let mut read = std::pin::pin!(cx.until_cancelled(conn.read(&mut bytes)));
                let mut wait = std::pin::pin!(cx.sleep(Duration::from_secs(1)));
                let read = poll_fn(|task| match read.as_mut().poll(task) {
                    Poll::Ready(read) => Poll::Ready(Some(read)),
                    Poll::Pending => wait.as_mut().poll(task).map(|_| None),
                })
                .await;
                match read {
                    Some(Ok(0)) => break true,
                    Some(Ok(_)) => {}
                    Some(Err(_)) | None => break false,
                }
            };
        let mut seen = seen.lock().unwrap();
        seen.received = decoded.received;
        seen.malformed = decoded.malformed;
        seen.ended = ended;
        seen.finished = true;
        drop(seen);
        cx.cancel();
        Ok(())
    }))
    // A lab that stops with work left (a deadlock) leaves the episode
    // unfinished, which the check reads as no progress.
    .unwrap_or(());
    result.lock().unwrap().clone()
}

impl Model for Contract {
    type State = State;
    type Choice = Case;
    type Violation = Violation;
    fn start(&self) -> State {
        State::default()
    }
    fn choices(&self, state: &State, out: &mut Vec<Case>) {
        if state.case.is_some() {
            return;
        }
        for reverse in [false, true] {
            for split in [false, true] {
                for failed in [false, true] {
                    out.push(Case {
                        reverse,
                        split,
                        failed,
                    });
                }
            }
        }
    }
    fn apply(&self, state: &mut State, case: Case) {
        state.seen = episode(
            self.mode,
            self.adapter,
            self.mutation,
            case,
            requests(self.mode),
        );
        state.case = Some(case);
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        let Some(case) = state.case else {
            return Ok(());
        };
        let seen = &state.seen;
        if seen.timing || case.failed && (!seen.admitted.is_empty() || !seen.received.is_empty()) {
            return Err(Violation::EstablishedOnly);
        }
        if seen
            .completed
            .iter()
            .enumerate()
            .any(|(i, id)| seen.completed[..i].contains(id))
        {
            return Err(Violation::CompletedOnce);
        }
        if seen.malformed {
            return Err(Violation::ByteOrder);
        }
        if case.failed {
            return Ok(());
        }
        if !seen.finished || !seen.ended || seen.received.len() != 2 || seen.completed.len() != 2 {
            return Err(Violation::Progress);
        }
        let ids: Vec<_> = seen.received.iter().map(|(_, id)| *id).collect();
        if self.mode == Mode::HttpTwo {
            if seen.received.iter().any(|(stream, id)| match stream {
                1 => *id != IDS[0],
                3 => *id != IDS[1],
                _ => true,
            }) {
                return Err(Violation::ResponseIdentity);
            }
        } else if self.mode == Mode::HttpOne && ids != IDS {
            return Err(Violation::ResponseIdentity);
        }
        if !IDS
            .iter()
            .all(|id| ids.iter().filter(|actual| *actual == id).count() == 1)
        {
            return Err(Violation::ResponseIdentity);
        }
        if self.mode != Mode::HttpTwo && ids != seen.completed {
            return Err(Violation::ResponseOrder);
        }
        if self.adapter == Adapter::RequestOrder && ids != IDS {
            return Err(Violation::RequestOrder);
        }
        Ok(())
    }
    fn settled(&self, state: &State) -> bool {
        state.case.is_some()
    }
}

/// The two independent queries in a DNS over TLS request stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Query {
    First,
    Second,
}
impl Query {
    fn index(self) -> usize {
        match self {
            Self::First => 0,
            Self::Second => 1,
        }
    }
}

/// Request construction precedes execution of the real connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DotChoice {
    Choose(Case),
    Encode(Query),
    Run,
}

/// Pending encoded messages and observations are all part of state identity.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct DotState {
    case: Option<Case>,
    requests: [Option<Vec<u8>>; 2],
    seen: Option<Seen>,
}
impl StateKey for DotState {
    type Key = Self;
    type Clock = u8;
    fn key(&self) -> Self {
        self.clone()
    }
    fn clock(&self) -> u8 {
        0
    }
}

/// Independent query encodings converge before the DNS over TLS episode.
pub struct StagedDot {
    pub adapter: Adapter,
    pub mutation: DnsMutation,
}
impl StagedDot {
    fn contract(&self) -> Contract {
        Contract {
            mode: Mode::Dot,
            adapter: self.adapter,
            mutation: self.mutation,
        }
    }
}
impl Model for StagedDot {
    type State = DotState;
    type Choice = DotChoice;
    type Violation = Violation;
    fn start(&self) -> DotState {
        DotState::default()
    }
    fn choices(&self, state: &DotState, out: &mut Vec<DotChoice>) {
        if state.seen.is_some() {
            return;
        }
        if state.case.is_none() {
            let mut cases = Vec::new();
            self.contract().choices(&State::default(), &mut cases);
            out.extend(cases.into_iter().map(DotChoice::Choose));
        } else if state.requests.iter().all(Option::is_some) {
            out.push(DotChoice::Run);
        } else {
            for query in [Query::First, Query::Second] {
                if state.requests[query.index()].is_none() {
                    out.push(DotChoice::Encode(query));
                }
            }
        }
    }
    fn apply(&self, state: &mut DotState, choice: DotChoice) {
        match choice {
            DotChoice::Choose(case) => state.case = Some(case),
            DotChoice::Encode(query) => {
                let mut message = Message::query();
                message.metadata.id = IDS[query.index()];
                state.requests[query.index()] = Some(message.to_vec().unwrap());
            }
            DotChoice::Run => {
                let mut request = Vec::new();
                for pending in &mut state.requests {
                    let bytes = pending.take().unwrap();
                    request.extend_from_slice(&(bytes.len() as u16).to_be_bytes());
                    request.extend(bytes);
                }
                state.seen = Some(episode(
                    Mode::Dot,
                    self.adapter,
                    self.mutation,
                    state.case.unwrap(),
                    request,
                ));
            }
        }
    }
    fn check(&self, state: &DotState) -> Result<(), Violation> {
        let Some(seen) = &state.seen else {
            return Ok(());
        };
        self.contract().check(&State {
            case: state.case,
            seen: seen.clone(),
        })
    }
    fn settled(&self, state: &DotState) -> bool {
        state.seen.is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn resolver_cancellation_and_shutdown_release_the_callers() {
        use lifecycle::{Lifecycle, Violation};
        for (model, expected) in [
            (Lifecycle::Holds, None),
            (Lifecycle::KeepCancelled, Some(Violation::Release)),
        ] {
            let report = explore(
                &model,
                Bounds {
                    states: 20,
                    depth: 2,
                },
            );
            match expected {
                None => assert!(matches!(report.verdict, Verdict::Holds), "{report}"),
                Some(expected) => assert!(
                    matches!(&report.verdict, Verdict::Violated { violation, .. } if *violation == expected),
                    "{report}"
                ),
            }
        }
    }

    #[test]
    fn prematurely_failed_negotiation_resets_once() {
        let transport = Transport {
            events: VecDeque::new(),
            commands: VecDeque::new(),
            mode: Mode::Dot,
            fail: true,
            decided: false,
            reset: false,
            premature: true,
            seen: Arc::new(Mutex::new(Seen::default())),
        };
        assert_eq!(tls::Negotiation::handshake(&transport), Handshake::Failed);
        let mut harness = fictionet::stdlib::layer::Harness::new(Seed::from_u64(84), transport);
        harness
            .driver(|driver, room| {
                driver.with_layer(room, |transport, env| {
                    assert!(matches!(
                        transport.take_command(env),
                        Some(StreamCommand::Reset)
                    ));
                    assert!(transport.take_command(env).is_none());
                })
            })
            .unwrap();
    }

    #[test]
    fn independent_query_encodings_merge_and_preserve_episode_verdicts() {
        for (adapter, mutation) in [
            (Adapter::Correct, DnsMutation::None),
            (Adapter::WrongIdentity, DnsMutation::None),
            (Adapter::ReverseAnswer, DnsMutation::None),
            (Adapter::RequestOrder, DnsMutation::None),
            (Adapter::PrematureEstablished, DnsMutation::None),
            (Adapter::Correct, DnsMutation::KeepAsked),
            (Adapter::Correct, DnsMutation::NewestFirst),
        ] {
            let staged = StagedDot { adapter, mutation };
            let original = staged.contract();
            let mut cases = Vec::new();
            original.choices(&original.start(), &mut cases);
            for case in cases {
                let mut forward = staged.start();
                staged.apply(&mut forward, DotChoice::Choose(case));
                let mut backward = forward.clone();
                staged.apply(&mut forward, DotChoice::Encode(Query::First));
                staged.apply(&mut backward, DotChoice::Encode(Query::Second));
                assert_ne!(forward.key(), backward.key());
                staged.apply(&mut forward, DotChoice::Encode(Query::Second));
                staged.apply(&mut backward, DotChoice::Encode(Query::First));
                assert_eq!(forward.key(), backward.key());
                for (pending, id) in forward.requests.iter().zip(IDS) {
                    let query = Message::from_vec(pending.as_ref().unwrap()).unwrap();
                    assert_eq!(query.metadata.message_type, MessageType::Query);
                    assert_eq!(query.metadata.id, id);
                }
                let mut other_case = forward.clone();
                other_case.case.as_mut().unwrap().split = !case.split;
                assert_ne!(forward.key(), other_case.key());
                let mut direct = original.start();
                original.apply(&mut direct, case);
                staged.apply(&mut forward, DotChoice::Run);
                staged.apply(&mut backward, DotChoice::Run);
                assert_eq!(forward.key(), backward.key());
                assert_eq!(forward.seen.as_ref(), Some(&direct.seen));
                assert_eq!(staged.check(&forward), original.check(&direct));
                assert_eq!(staged.check(&backward), original.check(&direct));
                assert!(staged.settled(&forward));
            }
        }
    }

    #[test]
    fn staged_episode_consumes_the_pending_queries() {
        let staged = StagedDot {
            adapter: Adapter::Correct,
            mutation: DnsMutation::None,
        };
        let mut state = staged.start();
        staged.apply(
            &mut state,
            DotChoice::Choose(Case {
                reverse: false,
                split: false,
                failed: false,
            }),
        );
        staged.apply(&mut state, DotChoice::Encode(Query::First));
        staged.apply(&mut state, DotChoice::Encode(Query::Second));
        let ready = state.key();
        state.requests.swap(0, 1);
        assert_ne!(state.key(), ready);
        staged.apply(&mut state, DotChoice::Run);
        assert_eq!(state.seen.as_ref().unwrap().admitted, [IDS[1], IDS[0]]);
        assert!(state.requests.iter().all(Option::is_none));
        assert_eq!(staged.check(&state), Ok(()));
    }

    #[test]
    fn encrypted_fronts_preserve_query_and_exchange_identity() {
        for mode in [Mode::Dot, Mode::HttpOne, Mode::HttpTwo] {
            let report = explore(
                &Contract {
                    mode,
                    adapter: Adapter::Correct,
                    mutation: DnsMutation::None,
                },
                Bounds {
                    states: 20,
                    depth: 2,
                },
            );
            assert!(
                matches!(report.verdict, Verdict::Holds),
                "{mode:?}: {report}"
            );
        }
    }
    #[test]
    fn wrong_service_answers_and_request_order_claims_are_detected() {
        for (mode, adapter, expected) in [
            (
                Mode::Dot,
                Adapter::PrematureEstablished,
                Violation::EstablishedOnly,
            ),
            (
                Mode::HttpTwo,
                Adapter::WrongIdentity,
                Violation::ResponseIdentity,
            ),
            (Mode::HttpTwo, Adapter::ReverseAnswer, Violation::ByteOrder),
            (Mode::Dot, Adapter::RequestOrder, Violation::RequestOrder),
            (
                Mode::HttpTwo,
                Adapter::RequestOrder,
                Violation::RequestOrder,
            ),
        ] {
            let report = explore(
                &Contract {
                    mode,
                    adapter,
                    mutation: DnsMutation::None,
                },
                Bounds {
                    states: 20,
                    depth: 2,
                },
            );
            assert!(
                matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                "{mode:?}: {report}"
            );
        }
    }
}
