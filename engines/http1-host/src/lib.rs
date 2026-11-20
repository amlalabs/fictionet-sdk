#![no_std]
#![forbid(unsafe_code)]
// The code keeps the shapes Aeneas translates: a `match` for each `Option`
// step, no closures or `?`, loops written out.
#![allow(
    // Aeneas leaves Option::map_or and Option::map_or_else opaque.
    clippy::option_if_let_else,
    // Option's Try and residual conversions are opaque to Aeneas.
    clippy::question_mark,
    // Option::map and closures are opaque to Aeneas: each step is a match.
    clippy::manual_map,
    clippy::manual_let_else,
    clippy::single_match_else,
    clippy::collapsible_if,
    // `&` on booleans keeps one block; `&&` is a branch for each operand.
    clippy::needless_bitwise_bool,
    // A derived clone calls `Option`'s clone, which Aeneas's library does
    // not define; these clones are written out as copies.
    clippy::expl_impl_clone_on_copy,
    // An `Http1` is large and an item that carries one's input owns it.
    clippy::large_enum_variant,
    // The row table's type names the engine with its sizes.
    clippy::type_complexity
)]
//! HTTP/1.1 above one TCP host (RFC 9112 over RFC 9293), with no I/O.
//!
//! The TCP host (`fictionet_engine_tcp::host::Tcp`) carries many
//! connections; one `Http1` is one connection. This host holds an `Http1`
//! for each TCP connection that carries HTTP, as a row of a table keyed by
//! the connection's socket pair, as the TCP host holds a `TcpConnection` for each.
//! Which row's output goes on next, up or down, is decided here (round
//! robin, one item each), the place for priorities.
//!
//! Below, it takes what the TCP host gives up (`HostUp`: an answer to a
//! command, or a notice with its pair) and gives the TCP host its
//! commands. A notice on a row's pair is that row's byte-stream event
//! (`event_of`), and a row's byte-stream command is a call on its pair
//! (`call_of`). Above, it takes HTTP commands with the connection they are
//! for and gives HTTP events with theirs. A connection a 101 or a CONNECT
//! hands over stays a row and carries the stream's own events and commands
//! (`Event::Stream`, `Command::Stream`).
//!
//! Connections come from the configuration and from `Command::Connect`.
//! A configured listener is bound on the TCP host before anything else; a
//! connection the TCP host establishes on it becomes a server row. An
//! active open becomes a client row once the TCP host names its pair.
//!
//! One item waits at each side at most. A stream event a row has no room
//! for waits with the host, and no other item is taken from below until
//! the row takes it; a command a row has no room for waits likewise, and
//! no other command is taken until it is carried out. A row is removed
//! once its HTTP connection is closed and it holds nothing, or, for a
//! handed-over connection, once TCP has closed it.

#[cfg(test)]
extern crate std;
#[cfg(test)]
mod tests;

use fictionet_core::byte_stream::service::{Failure, ReceiveEnd};
use fictionet_core::endpoints::{BindError, Binding, One};
use fictionet_core::net::Address;
use fictionet_core::{Down, Holds, Matches, Room, SM, Source, Table, Time, Up, Wake};
use fictionet_engine_http1::{self as http1, Clock, Head, Http1};
use fictionet_engine_tcp::host::{Answer, CallError, Command as TcpCommand, ConnectError};
use fictionet_engine_tcp::{Command as Call, Error as TcpError, Notice};
use fictionet_proto_http1::http1::Knowledge;

pub use fictionet_engine_http1::{StreamCommand, StreamEvent};
pub use fictionet_engine_tcp::host::{Socket, SocketPair};

/// What the TCP host gives up: the answer to the last command, or a
/// notice of one connection with its pair.
pub enum HostUp<B> {
    /// The answer to a command.
    Answer(Answer),
    /// A notice of the connection on `pair`.
    Notice {
        /// The connection.
        pair: SocketPair,
        /// The notice.
        notice: Notice<B>,
    },
}

/// RFC 9293 section 3.9.1.1: a passive OPEN the host makes at start.
#[derive(Copy)]
pub struct Listen {
    /// Local address, or none for every local address.
    pub address: Option<Address>,
    /// Local port.
    pub port: u16,
    /// Connections still in SYN-RECEIVED.
    pub backlog: u16,
}

// Written as a copy: a derived clone would call `Option`'s clone, which
// Aeneas's library does not define.
impl Clone for Listen {
    fn clone(&self) -> Self {
        *self
    }
}

/// The host's settings.
#[derive(Copy)]
pub struct Config {
    /// Every connection's settings. TCP gives received octets in buffers of
    /// their own; `stream_backing` must be at least the largest the TCP
    /// connection delivers. A delivery longer than `stream_segment` is
    /// given to the row in parts.
    pub connection: http1::Config,
    /// A listener to bind at start: this host is then a server on it.
    pub listen: Option<Listen>,
}

impl Clone for Config {
    fn clone(&self) -> Self {
        *self
    }
}

/// What the application asks.
pub enum Command<B, H> {
    /// RFC 9293 section 3.9.1.1, active OPEN to `remote` from IP's source
    /// and an ephemeral port. Answered by `Event::Connected`.
    Connect(Socket),
    /// An HTTP command on one connection.
    Http {
        /// The connection.
        connection: SocketPair,
        /// The command.
        command: http1::Command<B, H>,
    },
    /// A byte-stream command on a connection handed over by a 101 or a
    /// CONNECT.
    Stream {
        /// The connection.
        connection: SocketPair,
        /// The command.
        command: StreamCommand<B>,
    },
}

/// What the application is told.
pub enum Event<B> {
    /// The configured listener is bound, or why not.
    Listening(Result<Binding, BindError>),
    /// The answer to `Command::Connect`: the connection, or why not.
    Connected {
        /// The peer asked for.
        remote: Socket,
        /// The connection's pair, or why there is none.
        result: Result<SocketPair, ConnectError>,
    },
    /// A connection on the listener is established and speaks HTTP.
    Accepted(SocketPair),
    /// An HTTP event of one connection. A head is read through
    /// `Http1Host::connection` before the next step.
    Http {
        /// The connection.
        connection: SocketPair,
        /// The event.
        event: http1::Event<B>,
    },
    /// A byte-stream event of a handed-over connection.
    Stream {
        /// The connection.
        connection: SocketPair,
        /// The event.
        event: StreamEvent<B>,
    },
    /// A command named a connection this host does not have.
    Unknown(SocketPair),
    /// A stream command named a connection that still speaks HTTP.
    NotHandedOver(SocketPair),
}

/// Why the host discarded what the TCP host gave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    /// A notice for a pair with no row: a connection whose HTTP is closed.
    NoConnection,
    /// A connection established with no row free for it; it is aborted.
    NoRow,
    /// An answer to a command this host does not give.
    Unasked,
}

impl DropReason {
    const fn index(self) -> usize {
        match self {
            Self::NoConnection => 0,
            Self::NoRow => 1,
            Self::Unasked => 2,
        }
    }
}

/// What a row speaks. Handed comes first: the translation orders a match
/// by the variants, and the first arm's plain boolean in `finished` fixes
/// the match's type, where `!` alone would read as a proposition.
#[derive(Clone, Copy)]
enum Phase {
    /// Handed over: stream events go to the application.
    Handed,
    /// HTTP/1.1: stream events go to the engine.
    Http,
}

/// Whether TCP still has the row's connection.
#[derive(Clone, Copy)]
enum Link {
    /// No reset or close yet.
    Open,
    /// TCP said the connection is closed or reset.
    Gone,
}

/// One connection: its engine and what the host keeps of it.
struct Row<E> {
    engine: E,
    phase: Phase,
    link: Link,
    /// The cause of the last TCP error notice: the failure code a reset
    /// carries up.
    cause: u64,
    /// The engine's wake, as last read.
    wake: Option<Time>,
}

/// The item that waits below.
enum Parked<B> {
    /// A stream event for row `at`, which had no room for it.
    Row {
        /// The row.
        at: usize,
        /// The event.
        event: StreamEvent<B>,
    },
    /// An event for the application.
    Up(Event<B>),
}

/// The listener's progress.
#[derive(Clone, Copy)]
enum Listening {
    /// None configured, or it was refused.
    None,
    /// The bind is asked.
    Asked,
    /// Bound on this endpoint.
    Bound(Binding),
}

/// A row key test: this pair.
struct Is(SocketPair);

impl Matches<SocketPair> for Is {
    fn matches(&self, key: &SocketPair) -> bool {
        key.same(&self.0)
    }
}

/// The earlier of two wakes.
const fn sooner(a: Option<Time>, b: Option<Time>) -> Option<Time> {
    match (a, b) {
        (Some(x), Some(y)) => {
            if x.0 <= y.0 {
                Some(x)
            } else {
                Some(y)
            }
        }
        (Some(x), None) => Some(x),
        (None, y) => y,
    }
}

/// Whether a wake has come at `now`.
const fn due(wake: Option<Time>, now: Time) -> bool {
    match wake {
        Some(t) => t.0 <= now.0,
        None => false,
    }
}

/// The failure code of a TCP error: its place in `TcpError`, from one. A
/// reset with no error before it carries zero.
const fn failure_code(error: TcpError) -> u64 {
    match error {
        TcpError::Nonexistent => 1,
        TcpError::Exists => 2,
        TcpError::Closing => 3,
        TcpError::Resources => 4,
        TcpError::Refused => 5,
        TcpError::Reset => 6,
        TcpError::Timeout => 7,
        TcpError::Invalid => 8,
        TcpError::Unspecified => 9,
        TcpError::BadRemote => 10,
    }
}

/// A connection's notice as the byte-stream event it is (RFC 9293 3.9.1).
///
/// `cause` is the code of the last error notice. Delivered text is
/// `Data`, the peer's FIN `Ended`, a reset `Failed`, and the end of the
/// connection `Closed`. TCP follows every error that ends a connection
/// with `Reset`; an error notice alone refuses one call and leaves the
/// connection as it was, so it is no stream event. The rest are TCP's own
/// reports and are none either.
pub fn event_of<B>(notice: Notice<B>, cause: u64) -> Option<StreamEvent<B>> {
    match notice {
        Notice::Data(span) => Some(StreamEvent::Data { span }),
        Notice::EndOfStream => Some(StreamEvent::Ended(ReceiveEnd::Normal)),
        Notice::Reset => Some(StreamEvent::Failed(Failure { code: cause })),
        Notice::Closed => Some(StreamEvent::Closed),
        Notice::Request
        | Notice::Established
        | Notice::Urgent(_)
        | Notice::Error(_)
        | Notice::Ok
        | Notice::DeliveryProblem
        | Notice::IcmpReport(_)
        | Notice::Status { .. }
        | Notice::ScaleClamped(_) => None,
    }
}

/// A byte-stream command as the TCP call it is (RFC 9293 3.9.1).
///
/// A write is SEND without urgent data; finishing the write and closing
/// are CLOSE, which ends only the sending direction; an abort is ABORT.
pub fn call_of<B>(command: StreamCommand<B>) -> Call<B> {
    match command {
        StreamCommand::Write { span } => Call::Write {
            data: span,
            urgent: false,
        },
        StreamCommand::FinishWrite | StreamCommand::Close => Call::Close,
        StreamCommand::Abort => Call::Abort,
    }
}

/// HTTP/1.1 above one TCP host, with at most `ROWS` connections.
///
/// Each connection is an `Http1` with the engine's sizes; `B` is the
/// world's buffers, `H` the application's head parts, `K` what the
/// application knows of fields and `C` its clock.
pub struct Http1Host<
    B,
    H,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge,
    C: Clock,
> {
    config: Config,
    knowledge: K,
    clock: C,
    rows: Table<SocketPair, Row<Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>>, ROWS>,
    listening: Listening,
    /// The active OPEN given down and not yet answered.
    opening: Option<Socket>,
    /// A command for the TCP host made here (bind, connect, a handed-over
    /// connection's call, an abort).
    order: Option<TcpCommand<B>>,
    /// A connection to abort: one this host has no row for. It goes down
    /// before anything else, and nothing is taken from below meanwhile.
    abort: Option<SocketPair>,
    /// What waits below.
    parked: Option<Parked<B>>,
    /// A command that could not be carried out yet.
    held: Option<Command<B, H>>,
    /// The answer to a command, for the application.
    told: Option<Event<B>>,
    /// The row whose turn it is upward.
    up_turn: usize,
    /// The row whose turn it is downward.
    down_turn: usize,
    /// The latest time a step brought the host to.
    now: Time,
    drops: [u64; 3],
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    /// A host with no connections, or `None` when a connection could not
    /// be made with `config.connection` or there are no rows. The
    /// configured listener is the first command given down.
    pub fn new(config: Config, knowledge: K, clock: C) -> Option<Self> {
        if ROWS == 0 {
            return None;
        }
        let probe = Http1::<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>::new(
            config.connection,
            true,
            knowledge.clone(),
            clock.clone(),
        );
        if probe.is_none() {
            return None;
        }
        let (listening, order) = match config.listen {
            Some(listen) => (
                Listening::Asked,
                Some(TcpCommand::Bind {
                    address: listen.address,
                    port: listen.port,
                    backlog: listen.backlog,
                }),
            ),
            None => (Listening::None, None),
        };
        Some(Self {
            config,
            knowledge,
            clock,
            rows: Table::new(),
            listening,
            opening: None,
            order,
            abort: None,
            parked: None,
            held: None,
            told: None,
            up_turn: 0,
            down_turn: 0,
            now: Time(0),
            drops: [0; 3],
        })
    }

    /// How many discards were counted under `reason`, modulo 2^64.
    pub const fn drops(&self, reason: DropReason) -> u64 {
        self.drops[reason.index()]
    }

    const fn drop(&mut self, reason: DropReason) {
        let at = reason.index();
        self.drops[at] = self.drops[at].wrapping_add(1);
    }

    /// The engine of the connection on `pair`: its current head, fields
    /// and octets are read here after an `Event::Http` is pulled.
    pub fn connection(
        &self,
        pair: &SocketPair,
    ) -> Option<&Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>> {
        match self.rows.find(&Is(*pair)) {
            Some(at) => match self.rows.get(at) {
                Some(row) => Some(&row.engine),
                None => None,
            },
            None => None,
        }
    }

    /// After a handover: the octets of the connection on `pair` already
    /// received for the next protocol, once.
    pub fn rest(&mut self, pair: &SocketPair) -> Option<http1::Octets<B>> {
        match self.rows.find(&Is(*pair)) {
            Some(at) => match self.rows.get_mut(at) {
                Some(row) => row.engine.rest(),
                None => None,
            },
            None => None,
        }
    }

    /// How many connections are held.
    pub const fn connections(&self) -> usize {
        let mut count = 0;
        let mut at = 0;
        while at < ROWS {
            if self.rows.key(at).is_some() {
                count += 1;
            }
            at += 1;
        }
        count
    }

    /// Rows free for a new connection, less the one an active OPEN in
    /// progress keeps.
    const fn free(&self) -> usize {
        let held = self.connections();
        let used = match self.opening {
            Some(_) => held + 1,
            None => held,
        };
        ROWS.saturating_sub(used)
    }

    /// A new row for `pair`, server or client; its index, or `None` when
    /// the table is full or the engine is refused.
    fn make(&mut self, pair: SocketPair, server: bool) -> Option<usize> {
        let engine = match Http1::new(
            self.config.connection,
            server,
            self.knowledge.clone(),
            self.clock.clone(),
        ) {
            Some(engine) => engine,
            None => return None,
        };
        let row = Row {
            engine,
            phase: Phase::Http,
            link: Link::Open,
            cause: 0,
            wake: None,
        };
        match self.rows.insert(pair, row) {
            Ok(at) => {
                self.after(at);
                Some(at)
            }
            Err(_) => None,
        }
    }

    /// Whether row `at` holds nothing for either side and is done: its
    /// HTTP is closed, or, handed over, TCP has closed it.
    fn finished(&self, at: usize) -> bool {
        match self.rows.get(at) {
            Some(row) => {
                let up = Holds::<Up<http1::Event<B>>>::holds(&row.engine);
                let down = Holds::<Down<StreamCommand<B>>>::holds(&row.engine);
                let done = match row.phase {
                    Phase::Handed => matches!(row.link, Link::Gone),
                    Phase::Http => !row.engine.live(),
                };
                done & !up & !down
            }
            None => false,
        }
    }

    /// Whether the item waiting below is for row `at`.
    const fn parked_for(&self, at: usize) -> bool {
        match &self.parked {
            Some(Parked::Row { at: row, .. }) => *row == at,
            _ => false,
        }
    }

    /// Reads row `at` after it moved: keeps its wake, and removes it once
    /// it is finished.
    fn after(&mut self, at: usize) {
        match self.rows.get_mut(at) {
            Some(row) => row.wake = Wake::wake(&row.engine),
            None => return,
        }
        if self.finished(at) & !self.parked_for(at) {
            let _ = self.rows.remove(at);
        }
    }

    /// Steps row `at` from below with `event`, or with nothing; answers
    /// whether the event was taken.
    fn below(&mut self, at: usize, now: Time, event: Option<StreamEvent<B>>) -> bool {
        let mut one = match event {
            Some(event) => One(Some(Up(event))),
            None => One(None),
        };
        let taken = match self.rows.get_mut(at) {
            Some(row) => {
                let _ = SM::<Up<StreamEvent<B>>>::step(&mut row.engine, now, &mut one);
                one.0.is_none()
            }
            None => false,
        };
        self.after(at);
        taken
    }

    /// RFC 9112 9.5 and RFC 9110 10.1.1: every row whose wake has come does
    /// its own work. One row cannot postpone another's.
    fn service(&mut self, now: Time) -> bool {
        let mut did = false;
        let mut at = 0;
        while at < ROWS {
            if due(self.wake_of(at), now) {
                let _ = self.below(at, now, None);
                did = true;
            }
            at += 1;
        }
        did
    }

    /// The earliest wake of any row.
    const fn rows_wake(&self) -> Option<Time> {
        let mut earliest = None;
        let mut at = 0;
        while at < ROWS {
            earliest = sooner(earliest, self.wake_of(at));
            at += 1;
        }
        earliest
    }

    /// The wake of row `at`, as last read.
    const fn wake_of(&self, at: usize) -> Option<Time> {
        match self.rows.get(at) {
            Some(row) => row.wake,
            None => None,
        }
    }

    /// The pair of row `at`.
    const fn pair_at(&self, at: usize) -> Option<SocketPair> {
        match self.rows.key(at) {
            Some(pair) => Some(*pair),
            None => None,
        }
    }

    /// Whether row `at` takes an HTTP command now.
    fn takes_command(&self, at: usize) -> bool {
        match self.rows.get(at) {
            Some(row) => Room::<Down<http1::Command<B, H>>>::room(&row.engine),
            None => false,
        }
    }

    /// The next HTTP event of row `at`, with its pair. A hand-over makes
    /// the row carry the stream's own events from then on.
    fn pull_up(&mut self, at: usize) -> Option<Event<B>> {
        let Some(pair) = self.pair_at(at) else {
            return None;
        };
        match self.rows.get_mut(at) {
            Some(row) => match Source::<Up<http1::Event<B>>>::next(&mut row.engine) {
                Some(Up(event)) => {
                    if matches!(event, http1::Event::HandedOff { .. }) {
                        row.phase = Phase::Handed;
                    }
                    Some(Event::Http {
                        connection: pair,
                        event,
                    })
                }
                None => None,
            },
            None => None,
        }
    }

    /// The next stream command of row `at`, as a call on its pair.
    fn pull_down(&mut self, at: usize) -> Option<TcpCommand<B>> {
        let Some(pair) = self.pair_at(at) else {
            return None;
        };
        match self.rows.get_mut(at) {
            Some(row) => match Source::<Down<StreamCommand<B>>>::next(&mut row.engine) {
                Some(Down(command)) => Some(TcpCommand::Call {
                    pair,
                    call: call_of(command),
                }),
                None => None,
            },
            None => None,
        }
    }

    /// Whether row `at` is handed over.
    const fn handed(&self, at: usize) -> bool {
        match self.rows.get(at) {
            Some(row) => matches!(row.phase, Phase::Handed),
            None => false,
        }
    }

    // ---- From the TCP host.

    /// Whether the item waiting below can move on now.
    fn movable(&self) -> bool {
        match &self.parked {
            Some(Parked::Row { at, .. }) => match self.rows.get(*at) {
                Some(row) => match row.phase {
                    Phase::Http => Room::<Up<StreamEvent<B>>>::room(&row.engine),
                    Phase::Handed => true,
                },
                None => true,
            },
            Some(Parked::Up(_)) | None => false,
        }
    }

    /// Moves the item waiting below on when it can: a stream event into
    /// its row (in parts of at most `stream_segment` octets) or, for a
    /// handed-over row, up to the application. Answers whether it moved.
    fn deliver(&mut self, now: Time) -> bool {
        if !self.movable() {
            return false;
        }
        match self.parked.take() {
            Some(Parked::Row { at, event }) => {
                let (pair, phase) = match (self.rows.key(at), self.rows.get(at)) {
                    (Some(pair), Some(row)) => (*pair, row.phase),
                    _ => return true,
                };
                match phase {
                    Phase::Handed => {
                        self.parked = Some(Parked::Up(Event::Stream {
                            connection: pair,
                            event,
                        }));
                        self.after(at);
                    }
                    Phase::Http => {
                        let (first, rest) = self.split(event);
                        let _ = self.below(at, now, Some(first));
                        if let Some(event) = rest {
                            self.parked = Some(Parked::Row { at, event });
                        }
                    }
                }
                true
            }
            other => {
                self.parked = other;
                false
            }
        }
    }

    /// Received octets as at most `stream_segment` of them and the rest.
    fn split(&self, event: StreamEvent<B>) -> (StreamEvent<B>, Option<StreamEvent<B>>) {
        match event {
            StreamEvent::Data { span } => {
                let limit = self.config.connection.stream_segment;
                let length = span.len();
                if length > limit {
                    (
                        StreamEvent::Data {
                            span: span.part(0, limit),
                        },
                        Some(StreamEvent::Data {
                            span: span.part(limit, length),
                        }),
                    )
                } else {
                    (StreamEvent::Data { span }, None)
                }
            }
            other => (other, None),
        }
    }

    /// The answer to a command this host gave.
    fn answer(&mut self, answer: Answer) {
        match answer {
            Answer::Bound { result, .. } => {
                self.listening = match result {
                    Ok(binding) => Listening::Bound(binding),
                    Err(_) => Listening::None,
                };
                self.parked = Some(Parked::Up(Event::Listening(result)));
            }
            Answer::Connected(result) => self.connected(result),
            Answer::Called { pair, result } => match result {
                // Not a call is never answered here: this host gives only
                // WRITE, CLOSE and ABORT (`call_of`), calls on a connection.
                Ok(()) | Err(CallError::NotACall) => {}
                Err(CallError::Nonexistent) => {
                    if let Some(at) = self.rows.find(&Is(pair)) {
                        if let Some(row) = self.rows.get_mut(at) {
                            row.link = Link::Gone;
                        }
                        self.parked = Some(Parked::Row {
                            at,
                            event: StreamEvent::Failed(Failure {
                                code: failure_code(TcpError::Nonexistent),
                            }),
                        });
                    }
                }
                // The TCP host still holds the row's last call and refused
                // this one, so the stream lost it: the row fails with
                // "insufficient resources" (RFC 9293 3.10.2, SEND), and the
                // connection stays as it is.
                Err(CallError::Busy) => {
                    if let Some(at) = self.rows.find(&Is(pair)) {
                        self.parked = Some(Parked::Row {
                            at,
                            event: StreamEvent::Failed(Failure {
                                code: failure_code(TcpError::Resources),
                            }),
                        });
                    }
                }
            },
            Answer::Source { .. } | Answer::MaxSizes { .. } | Answer::Advised(_) => {
                self.drop(DropReason::Unasked);
            }
        }
    }

    /// The answer to the active OPEN: the client row, made here unless
    /// the connection's establishment came first.
    fn connected(&mut self, result: Result<SocketPair, ConnectError>) {
        let Some(remote) = self.opening.take() else {
            return self.drop(DropReason::Unasked);
        };
        let result = match result {
            Ok(pair) => {
                if self.rows.find(&Is(pair)).is_some() {
                    Ok(pair)
                } else {
                    match self.make(pair, false) {
                        Some(_) => Ok(pair),
                        None => {
                            self.abort = Some(pair);
                            Err(ConnectError::Bind(BindError::NoRoom))
                        }
                    }
                }
            }
            Err(e) => Err(e),
        };
        self.parked = Some(Parked::Up(Event::Connected { remote, result }));
    }

    /// Whether the listener's endpoint is the local socket of `pair`.
    const fn on_listener(&self, pair: &SocketPair) -> bool {
        match self.listening {
            Listening::Bound(binding) => {
                let address = match binding.address {
                    Some(a) => a.same(&pair.local.address),
                    None => true,
                };
                address & (binding.port == pair.local.port)
            }
            Listening::None | Listening::Asked => false,
        }
    }

    /// A notice for a pair with no row. An establishment makes a row: the
    /// client's, when it is the active OPEN in progress, else a server's
    /// on the listener, which is aborted when no row is free.
    fn unknown(&mut self, pair: SocketPair, notice: &Notice<B>) {
        if !matches!(notice, Notice::Established) {
            return self.drop(DropReason::NoConnection);
        }
        let client = match &self.opening {
            Some(remote) => {
                (remote.port == pair.remote.port) & remote.address.same(&pair.remote.address)
            }
            None => false,
        };
        if client {
            // The active OPEN in progress keeps a row free for this.
            if self.make(pair, false).is_none() {
                self.drop(DropReason::NoRow);
                self.abort = Some(pair);
            }
            return;
        }
        if !self.on_listener(&pair) {
            return self.drop(DropReason::NoConnection);
        }
        if self.free() == 0 {
            self.drop(DropReason::NoRow);
            self.abort = Some(pair);
            return;
        }
        match self.make(pair, true) {
            Some(_) => self.parked = Some(Parked::Up(Event::Accepted(pair))),
            None => {
                self.drop(DropReason::NoRow);
                self.abort = Some(pair);
            }
        }
    }

    /// A notice of the connection on `pair`.
    fn notice(&mut self, pair: SocketPair, notice: Notice<B>) {
        let Some(at) = self.rows.find(&Is(pair)) else {
            return self.unknown(pair, &notice);
        };
        let cause = match self.rows.get_mut(at) {
            Some(row) => {
                match &notice {
                    Notice::Error(error) => row.cause = failure_code(*error),
                    Notice::Reset | Notice::Closed => row.link = Link::Gone,
                    _ => {}
                }
                row.cause
            }
            None => 0,
        };
        if let Some(event) = event_of(notice, cause) {
            self.parked = Some(Parked::Row { at, event });
        }
    }

    fn take(&mut self, item: HostUp<B>) {
        match item {
            HostUp::Answer(answer) => self.answer(answer),
            HostUp::Notice { pair, notice } => self.notice(pair, notice),
        }
    }

    // ---- From the application.

    /// Carries out `command`, or keeps it when its row or the command slot
    /// has no room for it now.
    fn command(&mut self, now: Time, command: Command<B, H>) {
        match command {
            Command::Connect(remote) => self.connect(remote),
            Command::Http {
                connection,
                command,
            } => {
                let Some(at) = self.rows.find(&Is(connection)) else {
                    self.told = Some(Event::Unknown(connection));
                    return;
                };
                if !self.takes_command(at) {
                    self.held = Some(Command::Http {
                        connection,
                        command,
                    });
                    return;
                }
                if let Some(row) = self.rows.get_mut(at) {
                    let mut one = One(Some(Down(command)));
                    let _ = SM::<Down<http1::Command<B, H>>>::step(&mut row.engine, now, &mut one);
                }
                self.after(at);
            }
            Command::Stream {
                connection,
                command,
            } => {
                let Some(at) = self.rows.find(&Is(connection)) else {
                    self.told = Some(Event::Unknown(connection));
                    return;
                };
                if !self.handed(at) {
                    self.told = Some(Event::NotHandedOver(connection));
                    return;
                }
                if self.order.is_some() {
                    self.held = Some(Command::Stream {
                        connection,
                        command,
                    });
                    return;
                }
                self.order = Some(TcpCommand::Call {
                    pair: connection,
                    call: call_of(command),
                });
            }
        }
    }

    /// An active OPEN: given down when no other is in progress and the
    /// command slot is free; refused at once when no row is free.
    fn connect(&mut self, remote: Socket) {
        if self.opening.is_some() | self.order.is_some() {
            self.held = Some(Command::Connect(remote));
            return;
        }
        if self.free() == 0 {
            self.told = Some(Event::Connected {
                remote,
                result: Err(ConnectError::Bind(BindError::NoRoom)),
            });
            return;
        }
        self.opening = Some(remote);
        self.order = Some(TcpCommand::Connect {
            address: None,
            port: 0,
            remote,
        });
    }

    /// Moves what waits below on while it can: every part of a delivery a
    /// row has room for. Answers whether anything moved.
    fn drain(&mut self, now: Time) -> bool {
        let mut moved = false;
        while self.deliver(now) {
            moved = true;
        }
        moved
    }

    /// Offers the held command again; answers whether it was carried out.
    fn retry(&mut self, now: Time) -> bool {
        match self.held.take() {
            Some(command) => {
                self.command(now, command);
                self.held.is_none()
            }
            None => false,
        }
    }

    /// Brings the host to `now`: rows whose wake has come, then what waits.
    fn advance(&mut self, now: Time) -> bool {
        if now.0 > self.now.0 {
            self.now = now;
        }
        let now = self.now;
        let serviced = self.service(now);
        let delivered = self.drain(now);
        let retried = self.retry(now);
        serviced | delivered | retried
    }

    /// Whether a step takes a command now.
    const fn room_above(&self) -> bool {
        self.held.is_none() & self.told.is_none()
    }
}

/// From below: what the TCP host gives up, one item at a time while
/// nothing waits.
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> SM<Up<HostUp<B>>> for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn step<I: Source<Up<HostUp<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.advance(now);
        let now = self.now;
        while self.parked.is_none() & self.abort.is_none() {
            let Some(Up(item)) = inputs.next() else {
                break;
            };
            self.take(item);
            let _ = self.drain(now);
            did = true;
        }
        if did { Some(now) } else { Wake::wake(self) }
    }
}

/// From above: the application's commands, one at a time while nothing
/// waits.
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> SM<Down<Command<B, H>>> for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn step<I: Source<Down<Command<B, H>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.advance(now);
        let now = self.now;
        while self.room_above() {
            let Some(Down(command)) = inputs.next() else {
                break;
            };
            self.command(now, command);
            did = true;
        }
        if did { Some(now) } else { Wake::wake(self) }
    }
}

/// Upward: what waits below, then an answer, then the rows' events, one
/// row at a time in turn.
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Source<Up<Event<B>>> for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn next(&mut self) -> Option<Up<Event<B>>> {
        if matches!(self.parked, Some(Parked::Up(_))) {
            if let Some(Parked::Up(event)) = self.parked.take() {
                return Some(Up(event));
            }
        }
        if let Some(event) = self.told.take() {
            return Some(Up(event));
        }
        let mut left = ROWS;
        let mut at = self.up_turn;
        while left > 0 {
            left -= 1;
            if at >= ROWS {
                at = 0;
            }
            if let Some(event) = self.pull_up(at) {
                self.after(at);
                self.up_turn = at + 1;
                return Some(Up(event));
            }
            at += 1;
        }
        None
    }
}

/// Downward: the host's own command, then the rows' stream commands as
/// calls on their pairs, one row at a time in turn.
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Source<Down<TcpCommand<B>>> for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn next(&mut self) -> Option<Down<TcpCommand<B>>> {
        if let Some(pair) = self.abort.take() {
            return Some(Down(TcpCommand::Call {
                pair,
                call: Call::Abort,
            }));
        }
        if let Some(order) = self.order.take() {
            return Some(Down(order));
        }
        let mut left = ROWS;
        let mut at = self.down_turn;
        while left > 0 {
            left -= 1;
            if at >= ROWS {
                at = 0;
            }
            if let Some(command) = self.pull_down(at) {
                self.after(at);
                self.down_turn = at + 1;
                return Some(Down(command));
            }
            at += 1;
        }
        None
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Holds<Up<Event<B>>> for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn holds(&self) -> bool {
        if matches!(self.parked, Some(Parked::Up(_))) | self.told.is_some() {
            return true;
        }
        let mut at = 0;
        while at < ROWS {
            if let Some(row) = self.rows.get(at) {
                if Holds::<Up<http1::Event<B>>>::holds(&row.engine) {
                    return true;
                }
            }
            at += 1;
        }
        false
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Holds<Down<TcpCommand<B>>> for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn holds(&self) -> bool {
        if self.abort.is_some() | self.order.is_some() {
            return true;
        }
        let mut at = 0;
        while at < ROWS {
            if let Some(row) = self.rows.get(at) {
                if Holds::<Down<StreamCommand<B>>>::holds(&row.engine) {
                    return true;
                }
            }
            at += 1;
        }
        false
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Room<Up<HostUp<B>>> for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn room(&self) -> bool {
        self.parked.is_none() & self.abort.is_none()
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Room<Down<Command<B, H>>> for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn room(&self) -> bool {
        self.room_above()
    }
}

/// The earliest row's wake; at once when what waits below, or the held
/// command, can move on.
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Wake for Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn wake(&self) -> Option<Time> {
        if self.movable() | self.held_movable() {
            return Some(self.now);
        }
        self.rows_wake()
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const ROWS: usize,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: Knowledge + Clone,
    C: Clock + Clone,
> Http1Host<B, H, ROWS, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    /// Whether the held command would be carried out by a step now.
    fn held_movable(&self) -> bool {
        match &self.held {
            Some(Command::Connect(_)) => self.opening.is_none() & self.order.is_none(),
            Some(Command::Http { connection, .. }) => match self.rows.find(&Is(*connection)) {
                Some(at) => self.takes_command(at),
                None => true,
            },
            Some(Command::Stream { connection, .. }) => match self.rows.find(&Is(*connection)) {
                Some(at) => !self.handed(at) | self.order.is_none(),
                None => true,
            },
            None => false,
        }
    }
}
