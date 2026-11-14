//! The production server connection `Http2` under the production
//! `Children`, as the server composes them (`Chain<Http2, Children<..>>`),
//! with child layers that stand for the application on each stream, and a
//! client that sends real frames.
//!
//! Two explorations run on this one harness. [`Flow`] is flow control
//! across the connection and its children: the request bodies, the body an
//! `Upgrade: h2c` request brought, the credit the children grant as they
//! read and the credit the connection gives back by WINDOW_UPDATE, the
//! responses within the children's body credit, and the client's send
//! windows. [`Lifecycle`] is the lives of the streams and of their
//! children: HEADERS, the request's end, RST_STREAM either way, GOAWAY
//! either way and graceful shutdown, `Children` dropping a child with its
//! work and timers, and the children's answers, body deadlines and work,
//! which the runtime finishes or not.
//!
//! The children are scripted layers ([`Kid`]), each the application on its
//! stream the way `Respond` is: it reads its request as it comes, or only
//! when the explorer lets it, or never; it answers once the request ended,
//! through work or at its body deadline, with a head, a body in pieces and
//! an end. A scripted child stands in for `Respond` for two reasons. What
//! these explorations vary is the child's own pace, a child that reads
//! late or never, which `Respond` never is, and the outcome of its work,
//! which `Respond` takes from a handler's future. And `Respond`'s key
//! refuses a pending answer and a streamed body, since a future and a body
//! stream cannot be read. The rules checked here are the connection's and
//! `Children`'s; `Respond` runs whole in `http2_switch`.
//!
//! What the explorer drives: the client's frames, encoded on the wire and
//! delivered through [`Layer::on_event`]; the children's pace and failure,
//! through the scripts they share with the explorer; graceful shutdown;
//! time, moved to the composition's next deadline; the children's work,
//! finished with either outcome; and, in [`Lifecycle`], the transport,
//! which takes and completes what the connection wrote (in [`Flow`] it
//! does so at once). After each move the composition runs until nothing
//! moves, as its runner runs it, and the runtime takes the work it hands
//! over and drops work whose child closed.
//!
//! The key is the composition's whole state (the connection, the router
//! with every child's place, inbox, credit, deadline and work lifetime, and
//! what waits between them, in one storage graph, times relative to now),
//! the scripts the children share with the explorer, the work the runtime
//! holds, what the client knows, and what the transport did.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::Waker;
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, Chain, ChainKey, ChildId, ChildReport, ChildWork, Children, ChildrenControl,
    Chunk, Env, Layer, ScopeSource, Side, StreamCommand, StreamEvent, Timetable, Top,
};
use fictionet::stdlib::protocols::http2::{self as wire};
use fictionet::stdlib::web::httpd::{
    Ending, ExchangeCommand, ExchangeEvent, Http2, Http2Control, Http2DownKey, Http2Flow, Http2Key,
    Http2LayersKey, Http2Report, Http2Timer, Http2UpKey, HttpExchange, Limits, Opening,
    ResponseHead, http2_layers_key,
};
use fictionet::time::Instant;
use fictionet::{Seed, SeededEntropy};
use fictionet_buf::{Exploration, StorageKey};

use crate::http2_refusal::frame;
use crate::{Model, StateKey};

/// 2^31 - 1, the largest window (RFC 9113 section 6.9.1).
pub const MAX: i64 = (1 << 31) - 1;
/// Each receive window of the connection, and the initial window before
/// SETTINGS.
pub const WINDOW: i64 = 65_535;
/// The body credit the connection gives each child (`SEND_CREDIT`).
pub const SEND_CREDIT: u64 = 16_384;
/// The largest frame the client sends.
const FRAME: usize = 16_384;
/// FLOW_CONTROL_ERROR.
const FLOW_CONTROL_ERROR: u32 = 0x3;
/// CANCEL.
const CANCEL: u32 = 0x8;

// ---------------------------------------------------------------------------
// The children

/// How a child reads its request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Pace {
    /// It takes each event as it comes.
    Eager,
    /// It takes what it holds only when the explorer lets it.
    Late,
    /// It never takes anything.
    Stalled,
}

/// What a child does with its request, and how it answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Part {
    /// How it reads.
    pub pace: Pace,
    /// The response's body, in bytes.
    pub response: u64,
    /// The pieces it sends the body in.
    pub piece: u64,
    /// It answers through work the runtime finishes.
    pub work: bool,
    /// Its body deadline, after its opening, while the request is open.
    pub deadline: Option<Duration>,
}

/// Where a child's answer stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Stage {
    /// Collecting the request.
    Collecting,
    /// Its work is making the answer.
    Making {
        /// The work was handed to the runtime.
        out: bool,
    },
    /// The answer is made: its head, body and end go down.
    Answering {
        /// The head went down.
        head: bool,
    },
    /// The answer is to reset the stream.
    Resetting,
    /// Nothing more to send.
    Done,
}

/// A child's waker, which the explorer wakes it with. Held, not read: two
/// are always equal, so only whether one is held is in the key.
#[derive(Clone, Debug)]
struct Wake(Waker);

impl PartialEq for Wake {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for Wake {}

impl std::hash::Hash for Wake {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

/// What a child and the explorer share: the child's whole state, which the
/// explorer reads and keys, and changes where the child's environment
/// would (its pace, its failure).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Script {
    part: Part,
    /// The explorer lets it read now.
    reading: bool,
    /// It refused an event since it last read.
    blocked: bool,
    /// Body bytes that reached it.
    got: u64,
    /// The request's end reached it.
    ended: bool,
    stage: Stage,
    /// Response body bytes still to send.
    left: u64,
    /// When its body deadline is.
    deadline: Option<Instant>,
    /// The deadline is armed.
    armed: bool,
    /// The explorer made it fail.
    fail: bool,
    /// Why its stream ended, once it heard.
    closed: Option<Ending>,
    /// Its layer was dropped.
    gone: bool,
    wake: Option<Wake>,
}

/// The scripts, keyed: deadlines relative to now.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ScriptKey {
    script: Script,
    deadline: Option<i128>,
    /// It holds a waker. The key holds none: a waker keeps its child's
    /// wake state alive, which the router's key counts.
    wake: bool,
}

impl Script {
    fn new(part: Part, opened: Instant, ended: bool) -> Script {
        Script {
            part,
            reading: false,
            blocked: false,
            got: 0,
            // A request that ended with its head is answered at once, as
            // `Respond` answers it.
            ended,
            stage: match (ended, part.work) {
                (false, _) => Stage::Collecting,
                (true, true) => Stage::Making { out: false },
                (true, false) => Stage::Answering { head: false },
            },
            left: part.response,
            deadline: part.deadline.filter(|_| !ended).map(|after| opened + after),
            armed: false,
            fail: false,
            closed: None,
            gone: false,
            wake: None,
        }
    }

    fn key(&self, now: Instant) -> ScriptKey {
        let mut script = self.clone();
        script.deadline = None;
        script.wake = None;
        ScriptKey {
            script,
            deadline: self.deadline.map(|at| relative(at, now)),
            wake: self.wake.is_some(),
        }
    }

    /// Whether it takes events now.
    fn reads(&self) -> bool {
        match self.part.pace {
            Pace::Eager => true,
            Pace::Late => self.reading,
            Pace::Stalled => false,
        }
    }
}

fn relative(at: Instant, now: Instant) -> i128 {
    at.since_start().as_nanos() as i128 - now.since_start().as_nanos() as i128
}

/// What the explorer and the children share, by stream.
#[derive(Default)]
struct Shared {
    scripts: BTreeMap<u32, Script>,
    /// Streams whose child opened since the explorer last looked.
    opened: Vec<u32>,
}

fn lock(shared: &Mutex<Shared>) -> MutexGuard<'_, Shared> {
    shared
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// What a child reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KidReport {
    /// Its stream ended, for this reason.
    Closed(Ending),
}

/// A child failed, as the explorer made it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KidFailed;

/// A child's work: making its answer.
#[derive(Debug)]
pub struct KidWork;

/// How a child's work ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KidDone {
    /// The answer is made.
    Made,
    /// The answer is to reset the stream.
    Reset,
}

/// The application on one stream.
pub struct Kid {
    stream: u32,
    shared: Arc<Mutex<Shared>>,
}

impl Kid {
    fn with<R>(&self, f: impl FnOnce(&mut Script) -> R) -> R {
        let mut shared = lock(&self.shared);
        f(shared
            .scripts
            .get_mut(&self.stream)
            .expect("a child's script is made with it"))
    }
}

impl Kid {
    /// Arms its body deadline in its first call, as `Respond` does; one
    /// that has come already answers at once.
    fn arm(&self, env: &mut Env<'_, KidReport>) {
        let now = env.now();
        let due = self.with(|script| {
            let due = script.deadline.filter(|_| !script.armed)?;
            if due > now {
                script.armed = true;
                return Some(due);
            }
            script.deadline = None;
            if script.stage == Stage::Collecting {
                script.stage = Stage::Answering { head: false };
            }
            None
        });
        if let Some(at) = due {
            let _ = env.arm((), at);
        }
    }

    /// Disarms its body deadline once its request ended or its stream
    /// is gone.
    fn disarm_when_answered(&self, env: &mut Env<'_, KidReport>) {
        let disarm = self.with(|script| {
            let over = script.ended || script.closed.is_some();
            if over && script.deadline.is_some() {
                script.deadline = None;
                script.armed = false;
                return true;
            }
            false
        });
        if disarm {
            env.disarm(&());
        }
    }
}

impl Drop for Kid {
    fn drop(&mut self) {
        self.with(|script| script.gone = true);
    }
}

/// What a child does with an event.
enum Taken {
    Refused,
    Read,
    Closed(Ending),
}

impl Layer for Kid {
    type Lower = HttpExchange;
    type Upper = Top;
    type Report = KidReport;
    type Timer = ();
    type Work = KidWork;
    type Done = KidDone;
    type Error = KidFailed;

    fn on_event(
        &mut self,
        env: &mut Env<'_, KidReport>,
        event: ExchangeEvent,
    ) -> Result<Admit<ExchangeEvent>, KidFailed> {
        self.arm(env);
        let waker = env.waker();
        let taken = self.with(|script| {
            if let ExchangeEvent::Closed { why, .. } = event {
                script.closed = Some(why);
                script.stage = Stage::Done;
                return Taken::Closed(why);
            }
            // Its pace is how it reads its request; what was written of its
            // response it takes as it comes, as `Respond` does.
            let request = !matches!(event, ExchangeEvent::Written(_));
            if request && !script.reads() {
                script.blocked = true;
                script.wake = Some(Wake(waker));
                return Taken::Refused;
            }
            match &event {
                ExchangeEvent::Data(chunk) => script.got += chunk.len() as u64,
                ExchangeEvent::End | ExchangeEvent::Trailers(_) => {
                    script.ended = true;
                    if script.stage == Stage::Collecting {
                        script.stage = if script.part.work {
                            Stage::Making { out: false }
                        } else {
                            Stage::Answering { head: false }
                        };
                    }
                }
                ExchangeEvent::Overflow(_)
                | ExchangeEvent::Written(_)
                | ExchangeEvent::Closed { .. } => {}
            }
            Taken::Read
        });
        // An answer under way, or a stream gone, needs no body deadline.
        self.disarm_when_answered(env);
        match taken {
            Taken::Refused => Ok(Admit::Blocked(event)),
            Taken::Read => Ok(Admit::Taken),
            Taken::Closed(why) => {
                env.report(KidReport::Closed(why));
                Ok(Admit::Taken)
            }
        }
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, KidReport>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, KidFailed> {
        match command {}
    }

    fn advance(&mut self, env: &mut Env<'_, KidReport>) -> Result<bool, KidFailed> {
        self.arm(env);
        let waker = env.waker();
        self.with(|script| {
            if script.wake.is_none() {
                script.wake = Some(Wake(waker));
            }
            if script.fail {
                return Err(KidFailed);
            }
            Ok(false)
        })
    }

    fn on_timer(&mut self, _: &mut Env<'_, KidReport>, (): ()) -> Result<(), KidFailed> {
        self.with(|script| {
            script.deadline = None;
            script.armed = false;
            // As `Respond` answers a body that took too long: without its
            // work.
            if script.stage == Stage::Collecting {
                script.stage = Stage::Answering { head: false };
            }
        });
        Ok(())
    }

    fn on_done(&mut self, env: &mut Env<'_, KidReport>, done: KidDone) -> Result<(), KidFailed> {
        self.arm(env);
        self.with(|script| {
            if matches!(script.stage, Stage::Making { .. }) {
                script.stage = match done {
                    KidDone::Made => Stage::Answering { head: false },
                    KidDone::Reset => Stage::Resetting,
                };
            }
        });
        Ok(())
    }

    fn take_command(&mut self, _: &mut Env<'_, KidReport>) -> Option<ExchangeCommand> {
        self.with(|script| match script.stage {
            Stage::Answering { head: false } => {
                script.stage = Stage::Answering { head: true };
                Some(ExchangeCommand::Head(Box::new(ResponseHead {
                    status: http::StatusCode::OK,
                    headers: http::HeaderMap::new(),
                    end: false,
                })))
            }
            Stage::Answering { head: true } if script.left > 0 => {
                let n = script.left.min(script.part.piece);
                script.left -= n;
                Some(ExchangeCommand::Data(Chunk::unpaid(vec![0x62; n as usize])))
            }
            Stage::Answering { head: true } => {
                script.stage = Stage::Done;
                Some(ExchangeCommand::End)
            }
            Stage::Resetting => {
                script.stage = Stage::Done;
                Some(ExchangeCommand::Reset(wire::ErrorCode::InternalError))
            }
            Stage::Collecting | Stage::Making { .. } | Stage::Done => None,
        })
    }

    fn take_event(&mut self) -> Option<Infallible> {
        None
    }

    fn take_work(&mut self) -> Option<KidWork> {
        self.with(|script| {
            (script.stage == Stage::Making { out: false }).then(|| {
                script.stage = Stage::Making { out: true };
                KidWork
            })
        })
    }
}

// ---------------------------------------------------------------------------
// The composition and the client

/// The composition: the connection under the router of its children.
pub type Server = Chain<Http2, Children<Kid, Top, Opening>>;

/// A request's header block, in HPACK's static table and literals without
/// indexing: POST, http, `/<stream>`, authority `x`.
fn request(stream: u32) -> Vec<u8> {
    let path = format!("/{stream}");
    let mut block = vec![0x83, 0x86, 0x04, path.len() as u8];
    block.extend(path.as_bytes());
    block.extend([0x01, 0x01, b'x']);
    block
}

/// The stream a child is for, from its request's path.
fn stream_of(opening: &Opening) -> u32 {
    let path = opening.head.path().expect("every request here has a path");
    std::str::from_utf8(&path[1..])
        .ok()
        .and_then(|digits| digits.parse().ok())
        .expect("the path names the stream")
}

/// A frame the client read, as it reads it (RFC 9113 section 4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Read {
    kind: u8,
    flags: u8,
    stream: u32,
    len: usize,
    /// The first eight bytes of its payload, enough for every field read.
    head: [u8; 8],
}

/// Reads whole frames off the front of `bytes`.
fn frames(bytes: &mut Vec<u8>) -> Vec<Read> {
    let mut out = Vec::new();
    loop {
        if bytes.len() < 9 {
            return out;
        }
        let len = usize::from(bytes[0]) << 16 | usize::from(bytes[1]) << 8 | usize::from(bytes[2]);
        if bytes.len() < 9 + len {
            return out;
        }
        let mut head = [0; 8];
        let shown = len.min(8);
        head[..shown].copy_from_slice(&bytes[9..9 + shown]);
        out.push(Read {
            kind: bytes[3],
            flags: bytes[4],
            stream: u32::from_be_bytes([bytes[5], bytes[6], bytes[7], bytes[8]]) & 0x7fff_ffff,
            len,
            head,
        });
        bytes.drain(..9 + len);
    }
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

/// What the client knows: what it sent and what it read.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Client {
    /// Bytes read that are not a whole frame yet.
    partial: Vec<u8>,
    /// What it may still send, on the connection and on each stream.
    conn_allow: i64,
    allow: BTreeMap<u32, i64>,
    /// Request body bytes it sent on each stream.
    sent: BTreeMap<u32, u64>,
    /// The windows it gave the server, on the connection and on each
    /// stream, and the initial window it announced last.
    conn_send: i64,
    send: BTreeMap<u32, i64>,
    initial: i64,
    /// Response body bytes, heads and ends it read, by stream.
    received: BTreeMap<u32, u64>,
    heads: BTreeSet<u32>,
    finished: BTreeSet<u32>,
    /// The server's resets and their codes, by stream.
    server_resets: BTreeMap<u32, u32>,
    /// Streams the client reset, with how many frames the server had
    /// queued then that the client has not read yet.
    client_resets: BTreeMap<u32, usize>,
    /// The last stream of the server's latest GOAWAY.
    server_goaway: Option<u32>,
    /// The codes of its GOAWAYs.
    goaway_codes: BTreeSet<u32>,
    /// The server's PING it has not answered.
    ping: Option<[u8; 8]>,
    /// It answered the server's PING.
    pinged: bool,
    /// It sent GOAWAY.
    goaway: bool,
    /// It took a window past 2^31 - 1: the connection's (0) or a
    /// stream's, which the server must refuse.
    overflowed: Option<u32>,
    /// What went wrong in what it read.
    broken: BTreeSet<Property>,
}

impl Client {
    /// Reads `bytes`, the next the server wrote.
    fn read(&mut self, bytes: &[u8]) {
        self.partial.extend_from_slice(bytes);
        let mut partial = std::mem::take(&mut self.partial);
        for read in frames(&mut partial) {
            self.take(read);
        }
        self.partial = partial;
    }

    /// What frame `read`, the next the server wrote, tells the client.
    fn take(&mut self, read: Read) {
        let stream = read.stream;
        let reset_before =
            self.client_resets.get(&stream) == Some(&0) || self.server_resets.contains_key(&stream);
        // Frames queued before a reset of the client's come before it.
        for before in self.client_resets.values_mut() {
            *before = before.saturating_sub(1);
        }
        if stream != 0 && read.kind != 3 && reset_before {
            self.broke(Property::NoFrameAfterReset);
        }
        match read.kind {
            // DATA, within both windows the client gave.
            0 => {
                let len = read.len as i64;
                let window = self.send.get(&stream).copied().unwrap_or(self.initial);
                if len > self.conn_send.max(0) || len > window.max(0) {
                    self.broke(Property::ServerSpendsWithinWindows);
                }
                self.conn_send -= len;
                *self.send.entry(stream).or_insert(self.initial) -= len;
                *self.received.entry(stream).or_default() += read.len as u64;
                if read.flags & 1 != 0 {
                    self.finished.insert(stream);
                }
            }
            1 => {
                self.heads.insert(stream);
                if read.flags & 1 != 0 {
                    self.finished.insert(stream);
                }
            }
            3 => {
                let code = word(&read.head);
                self.server_resets.insert(stream, code);
            }
            6 if read.flags & 1 == 0 => self.ping = Some(read.head),
            7 => {
                let last = word(&read.head) & 0x7fff_ffff;
                let code = word(&read.head[4..]);
                if self.server_goaway.is_some_and(|before| last > before) {
                    self.broke(Property::GoawayNeverGrows);
                }
                self.server_goaway = Some(last);
                self.goaway_codes.insert(code);
            }
            8 => {
                let increment = i64::from(word(&read.head) & 0x7fff_ffff);
                if stream == 0 {
                    self.conn_allow += increment;
                } else {
                    *self.allow.entry(stream).or_insert(WINDOW) += increment;
                }
            }
            _ => {}
        }
    }

    fn broke(&mut self, property: Property) {
        self.broken.insert(property);
    }

    /// The server ended the connection for an error.
    fn failed(&self) -> bool {
        self.goaway_codes.iter().any(|&code| code != 0)
    }

    /// The stream ended in a reset, either side's.
    fn reset(&self, stream: u32) -> bool {
        self.server_resets.contains_key(&stream) || self.client_resets.contains_key(&stream)
    }

    /// The lowest last stream of the GOAWAYs read, if any.
    fn goaway_last(&self) -> Option<u32> {
        self.server_goaway
    }
}

/// A property of the composition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Property {
    // Flow.tla
    /// The client never holds credit for a byte the connection still
    /// holds, on the connection or on a stream, and the connection's
    /// count of held bytes matches what its streams hold.
    ReleasedOnlyFreed,
    /// With each child's credit a whole window, the connection never holds
    /// a request byte for a child.
    NothingHeld,
    /// No send window passes 2^31 - 1: credit past it is refused.
    SendWindowsBounded,
    /// No DATA frame goes past either send window.
    ServerSpendsWithinWindows,
    /// The connection holds at most `SEND_CREDIT` of a response it has not
    /// framed.
    ChildWithinGrant,
    /// The connection and `Children` agree on a child's body credit, so a
    /// child within its credit is never reset.
    CreditAgrees,
    // Lifecycle.tla
    /// Each stream moves only along RFC 9113 section 5.1, never back.
    LegalTransitions,
    /// No stream opens above the last stream of a GOAWAY the server sent.
    NoStreamPastGoaway,
    /// Each GOAWAY's last stream is at most the one before.
    GoawayNeverGrows,
    /// Nothing but RST_STREAM is queued for a stream once either side reset
    /// it.
    NoFrameAfterReset,
    /// A child lives only while its stream does.
    ChildRetiresWithStream,
    /// A child that closed has no work running.
    NoWorkAfterRetire,
    /// A child that closed has no deadline armed.
    NoTimerAfterRetire,
    /// The connection's slots hold exactly its open streams.
    SlotsMatchStreams,
    /// A drain lets the streams in flight finish; it never closes the
    /// connection under one.
    InFlightFinish,
}

impl Property {
    /// Whether [`Flow`] checks it; [`Lifecycle`] checks the others.
    fn of_flow(self) -> bool {
        use Property::*;
        matches!(
            self,
            ReleasedOnlyFreed
                | NothingHeld
                | SendWindowsBounded
                | ServerSpendsWithinWindows
                | ChildWithinGrant
                | CreditAgrees
        )
    }
}

/// What the composition owes, as liveness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Liveness {
    // Flow.tla
    /// Every request body byte, the h2c body included, reaches a child
    /// that reads.
    BodyReachesChild,
    /// The client gets to send every body whose child reads, whatever
    /// other children do.
    RequestsEnd,
    /// Every response goes out whole, to a client that grants credit when
    /// a response waits for it.
    ResponsesEnd,
    // Lifecycle.tla
    /// Every stream ends, or the connection does.
    StreamsEnd,
    /// A draining connection closes.
    DrainingCloses,
}

/// The composition, the scripts, the runtime, the transport and the client.
pub struct State {
    server: Server,
    shared: Arc<Mutex<Shared>>,
    now: Instant,
    /// Work the runtime holds, for the child it names.
    work: Vec<ChildWork<KidWork>>,
    client: Client,
    /// The transport took the connection's end.
    ended: bool,
    /// The connection reported a failure or a refusal.
    failed: bool,
    /// A child heard its stream was gone while the connection had not
    /// failed.
    cut_off: bool,
    /// Each stream's state by RFC 9113 section 5.1, at the last step.
    states: BTreeMap<u32, Rfc>,
    /// Streams that left the idle state.
    known: BTreeSet<u32>,
    /// What broke, outside what the client read.
    broken: Option<Property>,
    /// The timers the composition armed.
    timers: Timetable<Timer>,
}

/// A stream's state (RFC 9113 section 5.1), as the server's state shows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rfc {
    /// Not used yet.
    Idle,
    /// Both sides may send.
    Open,
    /// The server sent its END_STREAM.
    HalfClosedLocal,
    /// The client sent its END_STREAM.
    HalfClosedRemote,
    /// Over.
    Closed,
}

impl Rfc {
    /// Whether a stream may move from `self` to `next` (section 5.1).
    fn may_become(self, next: Rfc) -> bool {
        use Rfc::*;
        self == next
            || matches!(
                (self, next),
                (Idle, Open | HalfClosedRemote | Closed)
                    | (Open, HalfClosedLocal | HalfClosedRemote | Closed)
                    | (HalfClosedLocal | HalfClosedRemote, Closed)
            )
    }
}

/// The state's key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    server: ChainKey<Http2Key, Http2LayersKey<u32, ()>, Http2UpKey, Http2DownKey>,
    storage: StorageKey,
    scripts: BTreeMap<u32, ScriptKey>,
    work: Vec<(ChildId, bool)>,
    client: Client,
    ended: bool,
    failed: bool,
    cut_off: bool,
    states: BTreeMap<u32, Rfc>,
    known: BTreeSet<u32>,
    broken: Option<Property>,
    timers: TimersKey,
}

impl StateKey for State {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let mut storage = Exploration::default();
        let server = http2_layers_key(
            &self.server,
            &mut storage,
            self.now,
            |kid, _| kid.stream,
            |()| (),
        );
        let shared = lock(&self.shared);
        Key {
            server,
            storage: storage.finish(),
            scripts: shared
                .scripts
                .iter()
                .map(|(&stream, script)| (stream, script.key(self.now)))
                .collect(),
            work: self
                .work
                .iter()
                .map(|work| (work.id(), work.cancelled()))
                .collect(),
            client: self.client.clone(),
            ended: self.ended,
            failed: self.failed,
            cut_off: self.cut_off,
            states: self.states.clone(),
            known: self.known.clone(),
            broken: self.broken,
            timers: self.timers.exploration_key(self.now),
        }
    }

    fn clock(&self) -> Instant {
        self.now
    }
}

type Report = Side<Http2Report, ChildReport<KidReport, KidFailed>>;
/// A timer of the composition: the connection's, or a child's.
type Timer = Side<Http2Timer, (ChildId, ())>;

/// The armed timers as a key holds them: in the order they fire, times
/// relative to now, and a refusal not yet taken.
type TimersKey = (Vec<(i128, Timer)>, Option<(&'static str, i128, i128)>);

/// What the composition is made of, for one exploration.
#[derive(Clone, Copy, Debug)]
struct Build {
    limits: Limits,
    /// The credit `Children` gives each child.
    child_window: u64,
    control: Http2Control,
    children: ChildrenControl,
}

impl State {
    fn new(build: Build, parts: BTreeMap<u32, Part>, connection: Http2) -> State {
        let shared = Arc::new(Mutex::new(Shared::default()));
        let mut connection = connection;
        connection.exploration_control(build.control);
        let made = shared.clone();
        let mut children = Children::new(
            build.limits.streams as usize,
            build.child_window,
            move |_, opening: Opening, _| {
                let stream = stream_of(&opening);
                let part = parts[&stream];
                let mut shared = lock(&made);
                shared
                    .scripts
                    .insert(stream, Script::new(part, opening.at, opening.ended));
                shared.opened.push(stream);
                drop(shared);
                Some(Kid {
                    stream,
                    shared: made.clone(),
                })
            },
        );
        children.exploration_control(build.children);
        State {
            server: Chain::new(connection, children),
            shared,
            now: Instant::ZERO,
            work: Vec::new(),
            client: Client {
                conn_allow: WINDOW,
                conn_send: WINDOW,
                initial: WINDOW,
                ..Client::default()
            },
            ended: false,
            failed: false,
            cut_off: false,
            states: BTreeMap::new(),
            known: BTreeSet::new(),
            broken: None,
            timers: Timetable::new(),
        }
    }

    fn http2(&self) -> &Http2 {
        self.server.lower()
    }

    fn flow(&self) -> Http2Flow {
        self.http2().exploration_flow()
    }

    /// Runs `step` with an environment at the state's time, then the
    /// composition until nothing moves; the transport, with `flush`, takes
    /// and completes what is written as it is written.
    fn step(&mut self, flush: bool, step: impl FnOnce(&mut State, &mut Env<'_, Report, Timer>)) {
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let budget = Budget::unlimited();
        let mut reports: Vec<Report> = Vec::new();
        let mut observe = |report| reports.push(report);
        let mut timers = std::mem::take(&mut self.timers);
        let mut env = Env::new(self.now, &entropy, &budget, &mut observe, &mut timers);
        step(self, &mut env);
        loop {
            let mut moved = self.server.advance(&mut env).expect("the composition runs");
            while let Some(work) = self.server.take_work() {
                match work {
                    Side::Upper(work) => self.work.push(work),
                    Side::Lower(never) => match never {},
                }
                moved = true;
            }
            if flush {
                moved |= self.flush(&mut env);
            }
            if !moved {
                break;
            }
        }
        drop(env);
        // A timer armed for a time that has come ends the stack.
        assert!(
            timers.take_refused().is_none(),
            "a timer was armed for now or before"
        );
        self.timers = timers;
        // The runtime never polls work whose child closed: it drops it.
        self.work.retain(|work| !work.cancelled());
        for report in reports {
            match report {
                Side::Lower(Http2Report::Failed(_) | Http2Report::Budget) => self.failed = true,
                Side::Upper(ChildReport::Event(_, KidReport::Closed(Ending::Gone))) => {
                    if !self.failed {
                        self.cut_off = true;
                    }
                }
                Side::Upper(_) => {}
            }
        }
    }

    /// The transport takes every write and the end, and completes the
    /// writes. Returns whether it took anything.
    fn flush(&mut self, env: &mut Env<'_, Report, Timer>) -> bool {
        let mut written = 0;
        let mut took = false;
        while let Some(command) = self.server.take_command(env) {
            took = true;
            match command {
                StreamCommand::Write(chunk) => {
                    written += chunk.len() as u64;
                    self.client.read(&chunk);
                }
                StreamCommand::End | StreamCommand::Reset => self.ended = true,
                StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => {
                    match never {}
                }
            }
        }
        if written > 0 {
            let admit = self
                .server
                .on_event(env, StreamEvent::Written(written))
                .expect("the composition runs");
            assert!(matches!(admit, Admit::Taken | Admit::Closed(_)));
        }
        took
    }

    /// Delivers the client's `bytes`; the connection takes a delivery
    /// whole once it read the last.
    fn deliver(&mut self, env: &mut Env<'_, Report, Timer>, bytes: Vec<u8>) {
        let admit = self
            .server
            .on_event(env, StreamEvent::Data(Chunk::unpaid(bytes)))
            .expect("the composition runs");
        assert!(
            matches!(admit, Admit::Taken | Admit::Closed(_)),
            "the connection read what came before"
        );
    }

    /// What the connection queued and the transport has not taken, read
    /// as frames after what the client read.
    fn queued(&self) -> Vec<Read> {
        let mut bytes = self.client.partial.clone();
        for chunk in self.http2().exploration_output() {
            bytes.extend_from_slice(chunk);
        }
        frames(&mut bytes)
    }

    /// The scripts.
    fn scripts(&self) -> MutexGuard<'_, Shared> {
        lock(&self.shared)
    }

    /// Wakes stream `stream`'s child, as what it waits on would.
    fn wake(&self, stream: u32) {
        if let Some(Wake(waker)) = self
            .scripts()
            .scripts
            .get(&stream)
            .and_then(|s| s.wake.clone())
        {
            waker.wake();
        }
    }
}

// ---------------------------------------------------------------------------
// Flow

/// One base configuration of the flow control (Flow.tla), or a control.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlowSetup {
    /// Streams 1 (h2c, a body of 3 units over a child credit of 2) and 3 (a
    /// body of 5 units), both children reading when they like.
    Base,
    /// As `Base`, with the h2c child never reading a body of 4 units, and
    /// a body of 3 units on stream 3.
    Stalled,
    /// Streams 1 and 3, bodies of 4 units, without h2c; stream 1's child
    /// never reads.
    Sibling,
    /// Streams 1, 3 and 5, bodies of 2 units, children's credit half a
    /// window; the children of 1 and 3 never read, and the client may
    /// reset both.
    Reset,
}

/// A configuration's constants, the units of Flow.tla in bytes.
#[derive(Clone, Debug)]
struct Constants {
    ids: Vec<u32>,
    /// The bytes of a unit the client sends: half a window, rounded down.
    unit: u64,
    /// Body units on a stream that is not h2c's.
    body: u64,
    /// Body units of the h2c request; 0: no h2c stream.
    h2c: u64,
    /// The children's credit, in units.
    child_window: u64,
    stalled: Vec<u32>,
    resettable: Vec<u32>,
    /// Bytes of a unit of response: `SEND_CREDIT` over the config's.
    send_unit: u64,
    /// Response units on each stream.
    response: u64,
    /// The client's initial window, in send units.
    initial: u64,
    /// The initial windows the client may move to, in send units.
    initials: Vec<u64>,
}

impl FlowSetup {
    fn constants(self) -> Constants {
        // Half of WINDOW, rounded down: two units fit a window, with a
        // byte to spare, as two units of Flow.tla make one.
        let unit = WINDOW as u64 / 2;
        match self {
            FlowSetup::Base => Constants {
                ids: vec![1, 3],
                unit,
                body: 5,
                h2c: 3,
                child_window: 2,
                stalled: vec![],
                resettable: vec![],
                send_unit: SEND_CREDIT / 2,
                response: 3,
                initial: 1,
                initials: vec![0, 2],
            },
            FlowSetup::Stalled => Constants {
                ids: vec![1, 3],
                unit,
                body: 3,
                h2c: 4,
                child_window: 2,
                stalled: vec![1],
                resettable: vec![],
                send_unit: SEND_CREDIT / 2,
                response: 3,
                initial: 1,
                initials: vec![0, 2],
            },
            FlowSetup::Sibling => Constants {
                ids: vec![1, 3],
                unit,
                body: 4,
                h2c: 0,
                child_window: 2,
                stalled: vec![1],
                resettable: vec![],
                send_unit: SEND_CREDIT / 2,
                response: 3,
                initial: 1,
                initials: vec![0, 2],
            },
            FlowSetup::Reset => Constants {
                ids: vec![1, 3, 5],
                unit,
                body: 2,
                h2c: 0,
                child_window: 1,
                stalled: vec![1, 3],
                resettable: vec![1, 3],
                send_unit: SEND_CREDIT,
                response: 1,
                initial: 1,
                initials: vec![1],
            },
        }
    }
}

impl Constants {
    fn up(&self) -> Option<u32> {
        (self.h2c > 0).then(|| self.ids[0])
    }

    /// The body the client sends on `stream`, in bytes.
    fn body(&self, stream: u32) -> u64 {
        if self.up() == Some(stream) {
            self.h2c * self.unit
        } else {
            self.body * self.unit
        }
    }

    /// The next unit of `stream`'s body, after `sent` bytes.
    fn next(&self, stream: u32, sent: u64) -> u64 {
        self.unit.min(self.body(stream) - sent)
    }

    /// The children's credit in bytes: two units are a whole window, as
    /// `Responder` gives its children (`Http2::WINDOW`).
    fn child_window(&self) -> u64 {
        if self.child_window >= 2 {
            Http2::WINDOW
        } else {
            self.child_window * self.unit
        }
    }
}

/// The flow-control exploration.
#[derive(Clone, Debug)]
pub struct Flow {
    /// The configuration.
    pub setup: FlowSetup,
    /// WINDOW_UPDATE and SETTINGS frames the client may send beyond
    /// giving credit to a response that waits for it.
    pub extra: u8,
    /// The rule of the connection broken, if any.
    pub control: Http2Control,
    /// The properties checked: all of them, or a control's one.
    pub only: Option<Check>,
    /// The first moves, when the exploration is split by them. What a
    /// move breaks stays broken in the state, so the states the moves pass
    /// are judged too.
    pub prefix: Vec<FlowChoice>,
}

/// A property or a liveness property, for a control that checks one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Check {
    /// A safety property.
    Safety(Property),
    /// A liveness property.
    Liveness(Liveness),
}

/// What the client, a child or the transport does next in [`Flow`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlowChoice {
    /// The client sends the next unit of a body, once both windows take it.
    Data(u32),
    /// A child reads what it holds.
    Read(u32),
    /// The client resets a stream.
    Reset(u32),
    /// The client gives a response that waits a unit of credit, on the
    /// connection (0) or its stream.
    Replenish(u32),
    /// The client gives credit on the connection (0) or a stream: a unit,
    /// up to 2^31 - 1 exactly, or one past it.
    Update(u32, Increment),
    /// The client moves its initial window to this many send units.
    Settings(u64),
}

/// A WINDOW_UPDATE's increment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Increment {
    /// One unit of response.
    Unit,
    /// What takes the window to 2^31 - 1.
    ToMax,
    /// One past that.
    PastMax,
}

/// [`Flow`]'s state: the harness's, and the client frames left.
pub struct FlowState {
    state: State,
    extra: u8,
}

/// [`FlowState`]'s key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FlowKey {
    state: Key,
    extra: u8,
}

impl StateKey for FlowState {
    type Key = FlowKey;
    type Clock = Instant;

    fn key(&self) -> FlowKey {
        FlowKey {
            state: self.state.key(),
            extra: self.extra,
        }
    }

    fn clock(&self) -> Instant {
        self.state.now
    }
}

impl Flow {
    fn wants(&self, check: Check) -> bool {
        self.only.is_none_or(|only| only == check)
    }

    fn checked(&self, property: Property) -> bool {
        property.of_flow() && self.wants(Check::Safety(property))
    }

    /// Whether the client may still act on `stream`.
    fn live(state: &State, stream: u32) -> bool {
        !state.client.failed() && !state.ended && !state.client.reset(stream)
    }

    /// What is owed, if anything.
    pub fn owed(&self, s: &FlowState) -> Option<Liveness> {
        let c = self.setup.constants();
        let state = &s.state;
        let scripts = state.scripts();
        for &stream in c.ids.iter().filter(|id| !c.stalled.contains(id)) {
            if !Self::live(state, stream) {
                continue;
            }
            let got = scripts.scripts.get(&stream).map_or(0, |script| script.got);
            if self.wants(Check::Liveness(Liveness::BodyReachesChild)) && got < c.body(stream) {
                return Some(Liveness::BodyReachesChild);
            }
            let sent = state.client.sent.get(&stream).copied().unwrap_or(0);
            if self.wants(Check::Liveness(Liveness::RequestsEnd))
                && c.up() != Some(stream)
                && sent < c.body(stream)
            {
                return Some(Liveness::RequestsEnd);
            }
            let received = state.client.received.get(&stream).copied().unwrap_or(0);
            if self.wants(Check::Liveness(Liveness::ResponsesEnd))
                && received < c.response * c.send_unit
            {
                return Some(Liveness::ResponsesEnd);
            }
        }
        None
    }
}

impl Model for Flow {
    type State = FlowState;
    type Choice = FlowChoice;
    type Violation = Property;

    fn start(&self) -> FlowState {
        let c = self.setup.constants();
        let limits = Limits::default();
        let initial = (c.initial * c.send_unit) as u32;
        let scopes = ScopeSource::default();
        let connection = match c.up() {
            Some(up) => {
                let request = http::Request::builder()
                    .method("POST")
                    .uri(format!("http://x/{up}"))
                    .body(())
                    .expect("a request");
                let body = Chunk::unpaid(vec![0x61; c.body(up) as usize]);
                let settings = [wire::Setting {
                    id: 4,
                    value: initial,
                }];
                Http2::upgraded(&scopes, limits, &settings, request, Some(body))
                    .expect("valid settings")
            }
            None => Http2::new(&scopes, limits),
        };
        let parts = c
            .ids
            .iter()
            .map(|&stream| {
                let part = Part {
                    pace: if c.stalled.contains(&stream) {
                        Pace::Stalled
                    } else {
                        Pace::Late
                    },
                    response: c.response * c.send_unit,
                    piece: c.send_unit,
                    work: false,
                    deadline: None,
                };
                (stream, part)
            })
            .collect();
        let build = Build {
            limits,
            child_window: c.child_window(),
            control: self.control,
            children: ChildrenControl::Correct,
        };
        let mut state = State::new(build, parts, connection);
        state.client.initial = i64::from(initial);
        // The preface, SETTINGS with the initial window, the
        // acknowledgment of the server's, and each other stream's HEADERS.
        let mut input = wire::PREFACE.to_vec();
        let mut settings = vec![0, 4];
        settings.extend(initial.to_be_bytes());
        input.extend(frame(4, 0, 0, &settings));
        input.extend(frame(4, 1, 0, &[]));
        for &stream in c.ids.iter().filter(|&&id| c.up() != Some(id)) {
            input.extend(frame(1, 4, stream, &request(stream)));
            state.client.allow.insert(stream, WINDOW);
        }
        if let Some(up) = c.up() {
            state.client.allow.insert(up, WINDOW);
        }
        state.step(true, |state, env| state.deliver(env, input));
        let mut s = FlowState {
            state,
            extra: self.extra,
        };
        for &choice in &self.prefix {
            self.apply(&mut s, choice);
        }
        s
    }

    fn choices(&self, s: &FlowState, out: &mut Vec<FlowChoice>) {
        let c = self.setup.constants();
        let state = &s.state;
        let client = &state.client;
        if client.failed() || state.ended || state.broken.is_some() {
            return;
        }
        let scripts = state.scripts();
        let mut conn_waits = false;
        for &stream in &c.ids {
            if !Self::live(state, stream) {
                continue;
            }
            let allow = client.allow.get(&stream).copied().unwrap_or(0);
            let sent = client.sent.get(&stream).copied().unwrap_or(0);
            // As in Flow.tla, the client sends a unit once both windows
            // take it whole.
            if c.up() != Some(stream)
                && sent < c.body(stream)
                && allow >= c.next(stream, sent) as i64
                && client.conn_allow >= c.next(stream, sent) as i64
            {
                out.push(FlowChoice::Data(stream));
            }
            if scripts.scripts.get(&stream).is_some_and(|script| {
                script.part.pace == Pace::Late && script.blocked && script.closed.is_none()
            }) {
                out.push(FlowChoice::Read(stream));
            }
            if c.resettable.contains(&stream) {
                out.push(FlowChoice::Reset(stream));
            }
            // A response waits: its head came and its end did not.
            if client.heads.contains(&stream) && !client.finished.contains(&stream) {
                conn_waits |= client.conn_send <= 0;
                if client.send.get(&stream).copied().unwrap_or(client.initial) <= 0 {
                    out.push(FlowChoice::Replenish(stream));
                }
            }
        }
        if conn_waits {
            out.push(FlowChoice::Replenish(0));
        }
        drop(scripts);
        if s.extra > 0 {
            for target in std::iter::once(0).chain(c.ids.iter().copied()) {
                if target != 0 && !Self::live(state, target) {
                    continue;
                }
                for increment in [Increment::Unit, Increment::ToMax, Increment::PastMax] {
                    if self.increment(client, target, increment).is_some() {
                        out.push(FlowChoice::Update(target, increment));
                    }
                }
            }
            for &units in &c.initials {
                if (units * c.send_unit) as i64 != client.initial {
                    out.push(FlowChoice::Settings(units));
                }
            }
        }
    }

    fn apply(&self, s: &mut FlowState, choice: FlowChoice) {
        let c = self.setup.constants();
        let state = &mut s.state;
        match choice {
            FlowChoice::Data(stream) => {
                let client = &state.client;
                let sent = client.sent.get(&stream).copied().unwrap_or(0);
                let n = c.next(stream, sent);
                let end = sent + n == c.body(stream);
                // In frames no larger than the client may send, the last
                // with END_STREAM when it ends the body.
                let mut bytes = Vec::new();
                let mut left = n as usize;
                while left > 0 {
                    let len = left.min(FRAME);
                    left -= len;
                    let flags = u8::from(end && left == 0);
                    bytes.extend(frame(0, flags, stream, &vec![0x61; len]));
                }
                let client = &mut state.client;
                client.conn_allow -= n as i64;
                *client.allow.get_mut(&stream).expect("allowed") -= n as i64;
                *client.sent.entry(stream).or_default() += n;
                state.step(true, |state, env| state.deliver(env, bytes));
            }
            FlowChoice::Read(stream) => {
                let mut shared = state.scripts();
                let script = shared.scripts.get_mut(&stream).expect("a child");
                script.reading = true;
                script.blocked = false;
                drop(shared);
                state.wake(stream);
                state.step(true, |_, _| {});
                let mut shared = state.scripts();
                if let Some(script) = shared.scripts.get_mut(&stream) {
                    script.reading = false;
                }
            }
            FlowChoice::Reset(stream) => {
                let at = state.queued().len();
                state.client.client_resets.insert(stream, at);
                let bytes = frame(3, 0, stream, &CANCEL.to_be_bytes());
                state.step(true, |state, env| state.deliver(env, bytes));
            }
            FlowChoice::Replenish(target) => {
                self.update(state, target, c.send_unit as i64);
            }
            FlowChoice::Update(target, increment) => {
                s.extra -= 1;
                let state = &mut s.state;
                let n = self
                    .increment(&state.client, target, increment)
                    .expect("offered only when a frame can carry it");
                self.update(state, target, n);
            }
            FlowChoice::Settings(units) => {
                s.extra -= 1;
                let state = &mut s.state;
                let value = units * c.send_unit;
                let change = value as i64 - state.client.initial;
                state.client.initial = value as i64;
                // Every stream that may still send moves by the change
                // (RFC 9113 section 6.9.2).
                for &stream in &c.ids {
                    if state.client.finished.contains(&stream) || state.client.reset(stream) {
                        continue;
                    }
                    let window = state
                        .client
                        .send
                        .entry(stream)
                        .or_insert(value as i64 - change);
                    *window += change;
                    if *window > MAX {
                        state.client.overflowed.get_or_insert(0);
                    }
                }
                let mut payload = vec![0, 4];
                payload.extend((value as u32).to_be_bytes());
                let bytes = frame(4, 0, 0, &payload);
                state.step(true, |state, env| state.deliver(env, bytes));
            }
        }
        self.judge(&mut s.state);
    }

    fn check(&self, s: &FlowState) -> Result<(), Property> {
        let state = &s.state;
        if let Some(property) = state.broken
            && self.checked(property)
        {
            return Err(property);
        }
        Ok(())
    }

    fn settled(&self, s: &FlowState) -> bool {
        self.owed(s).is_none()
    }
}

impl Flow {
    /// The client gives `increment` of credit on `target`.
    fn update(&self, state: &mut State, target: u32, increment: i64) {
        let client = &mut state.client;
        // Only a window the server may still send in must stay within
        // 2^31 - 1: a stream whose response ended sends no more, and
        // credit on it is no error (RFC 9113 section 6.9).
        let sends = target == 0 || !(client.finished.contains(&target) || client.reset(target));
        let window = if target == 0 {
            &mut client.conn_send
        } else {
            client.send.entry(target).or_insert(client.initial)
        };
        *window += increment;
        if *window > MAX && sends {
            client.overflowed.get_or_insert(target);
        }
        let bytes = frame(8, 0, target, &(increment as u32).to_be_bytes());
        state.step(true, |state, env| state.deliver(env, bytes));
    }

    /// Judges the state after a step, against every safety property.
    fn judge(&self, state: &mut State) {
        let c = self.setup.constants();
        let flow = state.flow();
        let mut found = Vec::new();
        let mut broke = |property| found.push(property);
        // Released only freed: what the client may send and what the
        // connection holds within the windows never pass a window.
        let held: u64 = flow.streams.iter().map(|stream| stream.held).sum();
        if state.client.conn_allow + flow.held as i64 > WINDOW || held != flow.held {
            broke(Property::ReleasedOnlyFreed);
        }
        for stream in &flow.streams {
            let allow = state
                .client
                .allow
                .get(&stream.id)
                .copied()
                .unwrap_or(WINDOW);
            if allow + stream.held as i64 > WINDOW || stream.pending != stream.held + stream.outside
            {
                broke(Property::ReleasedOnlyFreed);
            }
            if c.child_window() >= WINDOW as u64 && stream.held > 0 {
                broke(Property::NothingHeld);
            }
            if stream.send_credit + stream.queued > SEND_CREDIT {
                broke(Property::ChildWithinGrant);
            }
            let children = state.server.upper();
            if let Some(credit) = children.exploration_command_credit(stream.child)
                && credit != stream.send_credit
            {
                broke(Property::CreditAgrees);
            }
        }
        // A child that sent within its credit is never reset for it: these
        // children send nothing else wrong, so a reset the connection made
        // for a wrong command (INTERNAL_ERROR, heard by the child) is one.
        // A child `Children` closed is reset with INTERNAL_ERROR too, but
        // never hears it.
        let internal = Some(Ending::Reset(wire::ErrorCode::InternalError));
        if state
            .scripts()
            .scripts
            .values()
            .any(|script| script.closed == internal)
        {
            broke(Property::CreditAgrees);
        }
        // Credit past 2^31 - 1 is refused: the connection fails, or the
        // stream is reset, with FLOW_CONTROL_ERROR.
        if let Some(target) = state.client.overflowed {
            let refused = if target == 0 {
                state.client.goaway_codes.contains(&FLOW_CONTROL_ERROR)
            } else {
                state.client.server_resets.get(&target) == Some(&FLOW_CONTROL_ERROR)
                    || state.client.goaway_codes.contains(&FLOW_CONTROL_ERROR)
            };
            if !refused {
                broke(Property::SendWindowsBounded);
            }
        }
        found.extend(state.client.broken.iter().copied());
        if let Some(property) = found.into_iter().find(|&p| self.checked(p)) {
            state.broken.get_or_insert(property);
        }
    }

    /// The increment that takes `target`'s window as `increment` says,
    /// if a WINDOW_UPDATE can carry it (1 to 2^31 - 1).
    fn increment(&self, client: &Client, target: u32, increment: Increment) -> Option<i64> {
        let c = self.setup.constants();
        let window = if target == 0 {
            client.conn_send
        } else {
            client.send.get(&target).copied().unwrap_or(client.initial)
        };
        let n = match increment {
            Increment::Unit => c.send_unit as i64,
            Increment::ToMax => MAX - window,
            Increment::PastMax => MAX - window + 1,
        };
        (1..=MAX).contains(&n).then_some(n)
    }
}

// ---------------------------------------------------------------------------
// Lifecycle

/// The lifecycle exploration (Lifecycle.tla).
#[derive(Clone, Debug)]
pub struct Lifecycle {
    /// The client's streams.
    pub ids: Vec<u32>,
    /// The most streams open at once.
    pub streams: u32,
    /// The frames the client sends.
    pub frames: u8,
    /// Streams whose child `Children` may close for failing.
    pub refusable: Vec<u32>,
    /// The rule of the connection broken, if any.
    pub control: Http2Control,
    /// The rule of the router broken, if any.
    pub children: ChildrenControl,
    /// The properties checked: all of them, or a control's one.
    pub only: Option<Check>,
    /// The first moves, when the exploration is split by them. What a
    /// move breaks stays broken in the state, so the states the moves pass
    /// are judged too.
    pub prefix: Vec<LifeChoice>,
}

/// What the client, the server, a child, the runtime, time or the
/// transport does next in [`Lifecycle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LifeChoice {
    /// HEADERS on a stream, with END_STREAM or not.
    Headers(u32, bool),
    /// An empty DATA with END_STREAM on a stream.
    DataEnd(u32),
    /// RST_STREAM on a stream.
    Reset(u32),
    /// The client's GOAWAY.
    Goaway,
    /// The client answers the server's PING.
    PingAck,
    /// The server begins graceful shutdown.
    Shutdown,
    /// A stream's child fails, and `Children` closes it.
    Fail(u32),
    /// The runtime finishes a child's work with this outcome.
    Done(ChildId, KidDone),
    /// Time moves to the composition's next deadline.
    Tick,
    /// The transport takes and completes what the connection wrote, and
    /// its end.
    Flush,
}

/// [`Lifecycle`]'s state: the harness's, and the client frames left.
pub struct LifeState {
    state: State,
    frames: u8,
    /// The server began graceful shutdown.
    shutdown: bool,
}

/// [`LifeState`]'s key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LifeKey {
    state: Key,
    frames: u8,
    shutdown: bool,
}

impl StateKey for LifeState {
    type Key = LifeKey;
    type Clock = Instant;

    fn key(&self) -> LifeKey {
        LifeKey {
            state: self.state.key(),
            frames: self.frames,
            shutdown: self.shutdown,
        }
    }

    fn clock(&self) -> Instant {
        self.state.now
    }
}

impl Lifecycle {
    fn checked(&self, property: Property) -> bool {
        !property.of_flow() && self.only.is_none_or(|only| only == Check::Safety(property))
    }

    fn wants(&self, liveness: Liveness) -> bool {
        self.only
            .is_none_or(|only| only == Check::Liveness(liveness))
    }

    /// What is owed, if anything.
    pub fn owed(&self, s: &LifeState) -> Option<Liveness> {
        let state = &s.state;
        let open = !state.http2().exploration_closing();
        if self.wants(Liveness::StreamsEnd)
            && open
            && state.http2().exploration_streams().next().is_some()
        {
            return Some(Liveness::StreamsEnd);
        }
        if self.wants(Liveness::DrainingCloses) && state.flow().draining && !state.ended {
            return Some(Liveness::DrainingCloses);
        }
        None
    }

    /// Judges the state after a step: what the client read was judged as
    /// it read it; here, everything else, the queued frames included.
    fn judge(&self, state: &mut State, opened: Vec<u32>, goaway_before: Option<u32>) {
        let flow = state.flow();
        let mut broken = Vec::new();
        // Frames still queued: nothing but RST_STREAM after a reset, and
        // GOAWAYs that never grow.
        let mut reader = state.client.clone();
        for read in state.queued() {
            reader.take(read);
        }
        for &property in &reader.broken {
            broken.push(property);
        }
        // No stream opens past a GOAWAY the server sent before.
        if opened
            .iter()
            .any(|&stream| goaway_before.is_some_and(|last| stream > last))
        {
            broken.push(Property::NoStreamPastGoaway);
        }
        // Each stream's state moves along section 5.1.
        for &stream in &self.ids {
            let now = match flow.streams.iter().find(|s| s.id == stream) {
                Some(s) => {
                    state.known.insert(stream);
                    match (s.receive_closed, s.ended) {
                        (false, false) => Rfc::Open,
                        (false, true) => Rfc::HalfClosedLocal,
                        (true, false) => Rfc::HalfClosedRemote,
                        (true, true) => Rfc::Closed,
                    }
                }
                None if state.known.contains(&stream) || stream <= flow.last_stream => {
                    state.known.insert(stream);
                    Rfc::Closed
                }
                None => Rfc::Idle,
            };
            let before = state.states.get(&stream).copied().unwrap_or(Rfc::Idle);
            if !before.may_become(now) {
                broken.push(Property::LegalTransitions);
            }
            state.states.insert(stream, now);
        }
        // A child lives only while its stream does.
        let children = state.server.upper();
        let streams: BTreeSet<ChildId> = flow.streams.iter().map(|s| s.child).collect();
        if children.ids().any(|id| !streams.contains(&id)) {
            broken.push(Property::ChildRetiresWithStream);
        }
        // Work the runtime holds is for an open child, or cancelled.
        if state
            .work
            .iter()
            .any(|work| !work.cancelled() && children.child(work.id()).is_none())
        {
            broken.push(Property::NoWorkAfterRetire);
        }
        // Every timer of a child is an open child's.
        if state.timers.exploration_key(state.now).0.iter().any(
            |(_, timer)| matches!(timer, Side::Upper((id, ())) if children.child(*id).is_none()),
        ) {
            broken.push(Property::NoTimerAfterRetire);
        }
        // The slots hold exactly the open streams.
        if state.http2().streams() != flow.streams.len() {
            broken.push(Property::SlotsMatchStreams);
        }
        if state.cut_off {
            broken.push(Property::InFlightFinish);
        }
        if let Some(property) = broken.into_iter().find(|&p| self.checked(p)) {
            state.broken.get_or_insert(property);
        }
        // What decides nothing from here on is let go, so states that
        // differ only in it are one: the scripts of children gone (a
        // stream opened again makes a new one), and what the client read
        // of responses, which these properties do not read.
        lock(&state.shared).scripts.retain(|_, script| !script.gone);
        let client = &mut state.client;
        client.received.clear();
        client.heads.clear();
        client.finished.clear();
        for code in client.server_resets.values_mut() {
            *code = 0;
        }
    }
}

impl Model for Lifecycle {
    type State = LifeState;
    type Choice = LifeChoice;
    type Violation = Property;

    fn start(&self) -> LifeState {
        let limits = Limits {
            streams: self.streams,
            ..Limits::default()
        };
        let connection = Http2::new(&ScopeSource::default(), limits);
        let body_timeout = limits.body_timeout;
        let parts = self
            .ids
            .iter()
            .map(|&stream| {
                let part = Part {
                    pace: Pace::Eager,
                    response: 1,
                    piece: 1,
                    work: true,
                    deadline: Some(body_timeout),
                };
                (stream, part)
            })
            .collect();
        let build = Build {
            limits,
            child_window: Http2::WINDOW,
            control: self.control,
            children: self.children,
        };
        let mut state = State::new(build, parts, connection);
        let mut input = wire::PREFACE.to_vec();
        input.extend(frame(4, 0, 0, &[]));
        input.extend(frame(4, 1, 0, &[]));
        state.step(true, |state, env| state.deliver(env, input));
        let mut s = LifeState {
            state,
            frames: self.frames,
            shutdown: false,
        };
        self.judge(&mut s.state, Vec::new(), None);
        for &choice in &self.prefix {
            self.apply(&mut s, choice);
        }
        s
    }

    fn choices(&self, s: &LifeState, out: &mut Vec<LifeChoice>) {
        let state = &s.state;
        if state.broken.is_some() {
            return;
        }
        let http2 = state.http2();
        let open = !http2.exploration_closing();
        if open && s.frames > 0 {
            for &stream in &self.ids {
                out.push(LifeChoice::Headers(stream, false));
                out.push(LifeChoice::Headers(stream, true));
                out.push(LifeChoice::DataEnd(stream));
                out.push(LifeChoice::Reset(stream));
            }
            if !state.client.goaway {
                out.push(LifeChoice::Goaway);
            }
            if state.client.ping.is_some() && !state.client.pinged {
                out.push(LifeChoice::PingAck);
            }
        }
        if open && !s.shutdown {
            out.push(LifeChoice::Shutdown);
        }
        let scripts = state.scripts();
        for &stream in &self.refusable {
            if scripts
                .scripts
                .get(&stream)
                .is_some_and(|script| !script.gone && !script.fail)
            {
                out.push(LifeChoice::Fail(stream));
            }
        }
        drop(scripts);
        for work in &state.work {
            out.push(LifeChoice::Done(work.id(), KidDone::Made));
            out.push(LifeChoice::Done(work.id(), KidDone::Reset));
        }
        if state.timers.next().is_some() {
            out.push(LifeChoice::Tick);
        }
        if http2.exploration_output().next().is_some() || (!open && !state.ended) {
            out.push(LifeChoice::Flush);
        }
    }

    fn apply(&self, s: &mut LifeState, choice: LifeChoice) {
        let state = &mut s.state;
        let goaway_before = {
            let mut reader = state.client.clone();
            for read in state.queued() {
                reader.take(read);
            }
            reader.goaway_last()
        };
        lock(&state.shared).opened.clear();
        let client = |s: &mut LifeState, bytes: Vec<u8>| {
            s.frames -= 1;
            s.state.step(false, |state, env| state.deliver(env, bytes));
        };
        match choice {
            LifeChoice::Headers(stream, end) => {
                let flags = 4 | u8::from(end);
                client(s, frame(1, flags, stream, &request(stream)));
            }
            LifeChoice::DataEnd(stream) => client(s, frame(0, 1, stream, &[])),
            LifeChoice::Reset(stream) => {
                let at = s.state.queued().len();
                s.state.client.client_resets.entry(stream).or_insert(at);
                client(s, frame(3, 0, stream, &CANCEL.to_be_bytes()));
            }
            LifeChoice::Goaway => {
                s.state.client.goaway = true;
                client(s, frame(7, 0, 0, &[0; 8]));
            }
            LifeChoice::PingAck => {
                let opaque = s.state.client.ping.expect("a PING to answer");
                s.state.client.pinged = true;
                client(s, frame(6, 1, 0, &opaque));
            }
            LifeChoice::Shutdown => {
                s.shutdown = true;
                s.state.step(false, |state, _| {
                    state.server.lower_mut().graceful_shutdown()
                });
            }
            LifeChoice::Fail(stream) => {
                if let Some(script) = s.state.scripts().scripts.get_mut(&stream) {
                    script.fail = true;
                }
                s.state.wake(stream);
                s.state.step(false, |_, _| {});
            }
            LifeChoice::Done(id, done) => {
                let at = s
                    .state
                    .work
                    .iter()
                    .position(|work| work.id() == id)
                    .expect("held work");
                let work = s.state.work.remove(at);
                drop(work);
                s.state.step(false, |state, env| {
                    state
                        .server
                        .on_done(env, Side::Upper((id, done)))
                        .expect("the composition runs");
                });
            }
            LifeChoice::Tick => {
                let at = s.state.timers.next().expect("a timer armed");
                s.state.now = s.state.now.max(at);
                let timer = s.state.timers.take_due(s.state.now).expect("a timer due");
                s.state.step(false, |state, env| {
                    state
                        .server
                        .on_timer(env, timer)
                        .expect("the composition runs");
                });
            }
            LifeChoice::Flush => {
                s.state.step(false, |state, env| {
                    state.flush(env);
                });
            }
        }
        let opened = std::mem::take(&mut lock(&s.state.shared).opened);
        self.judge(&mut s.state, opened, goaway_before);
    }

    fn check(&self, s: &LifeState) -> Result<(), Property> {
        let state = &s.state;
        match state.broken {
            Some(property) if self.checked(property) => Err(property),
            _ => Ok(()),
        }
    }

    fn settled(&self, s: &LifeState) -> bool {
        self.owed(s).is_none()
    }
}

// ---------------------------------------------------------------------------
// Splits

/// An exploration that can start from the state some first moves reach.
pub trait Prefixed: Model + Clone {
    /// The first moves.
    fn prefix(&self) -> &[Self::Choice];
    /// This exploration from `prefix`.
    fn with_prefix(&self, prefix: Vec<Self::Choice>) -> Self;

    /// Every sequence of `depth` moves after this exploration's own
    /// prefix, or fewer where nothing can move: explorations from each
    /// together cover this one.
    fn splits(&self, depth: usize) -> Vec<Self> {
        let mut splits = vec![self.clone()];
        for _ in 0..depth {
            let mut longer = Vec::new();
            for split in splits {
                let mut out = Vec::new();
                split.choices(&split.start(), &mut out);
                if out.is_empty() {
                    longer.push(split);
                    continue;
                }
                for choice in out {
                    let mut prefix = split.prefix().to_vec();
                    prefix.push(choice);
                    longer.push(split.with_prefix(prefix));
                }
            }
            splits = longer;
        }
        splits
    }
}

impl Prefixed for Flow {
    fn prefix(&self) -> &[FlowChoice] {
        &self.prefix
    }

    fn with_prefix(&self, prefix: Vec<FlowChoice>) -> Flow {
        Flow {
            prefix,
            ..self.clone()
        }
    }
}

impl Prefixed for Lifecycle {
    fn prefix(&self) -> &[LifeChoice] {
        &self.prefix
    }

    fn with_prefix(&self, prefix: Vec<LifeChoice>) -> Lifecycle {
        Lifecycle {
            prefix,
            ..self.clone()
        }
    }
}
