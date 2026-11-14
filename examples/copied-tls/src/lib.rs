//! An independently owned TLS layer with small outgoing records.
//! Copied from the stdlib layer and built using only public SDK contracts.

use std::io::{self, BufRead, Write};
use std::sync::Arc;
use std::task::Poll;

use rustls::ServerConfig;
use rustls::server::{Accepted, AcceptedAlert, Acceptor, IntoConnectionError, ServerConnection};

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Charge, ChargedBytes, Chunk, Env, Layer, LayerWork, StreamCommand,
    StreamEvent,
};
use fictionet::stdlib::services::tls::{
    Handshake, HandshakeError, Lent, Negotiation, Pick, RunClock, SelectedConfig, SessionStore,
    TlsBudget,
};
use fictionet::time::Instant;
use fictionet::world::{Env as WorldEnv, Step};
use fictionet::{AsyncState, RunPickStep, RunProc};
use fictionet_buf::Audit;

const CHUNK: usize = 16 * 1024;
const UNRECOGNIZED_NAME: [u8; 7] = [21, 3, 3, 0, 2, 2, 112];

/// The client's requested name and application protocols, before selection.
#[derive(Audit)]
pub struct Hello {
    server_name: Option<String>,
    alpn: Vec<Vec<u8>>,
    _charge: Charge,
}

impl Hello {
    /// The server name from the client's hello.
    pub fn server_name(&self) -> Option<&str> {
        self.server_name.as_deref()
    }

    /// Offered application protocols, in the client's order.
    pub fn alpn(&self) -> Vec<&[u8]> {
        self.alpn.iter().map(Vec::as_slice).collect()
    }
}
/// What picks the config for a client's hello: the config, or `None` to
/// refuse the name the client asked for.
type Selector = dyn Fn(&Hello) -> Picked + Send + Sync;

/// The config a selection picks for a hello, at once or after a step of
/// the run's world.
pub type Picked = Pick<Option<SelectedConfig>, RunPickStep<Option<SelectedConfig>>>;

/// How a [`TlsLayer`] gets its config once it has read the client's hello.
#[derive(Audit, Clone)]
enum Select {
    /// Always this one.
    Config(#[audit(skip)] Arc<ServerConfig>),
    /// What this picks for the hello.
    With(#[audit(skip)] Arc<Selector>),
}

/// The work of a [`TlsLayer`]: choosing the config for the client's
/// [`Hello`]. Its result is the config, or `None` to refuse the name the
/// client asked for with `unrecognized_name`.
///
/// A layer with one config has it at once, and so does one whose
/// selection picks at once ([`Pick::Now`]). One whose selection gives a
/// step ([`Pick::Step`]) waits for it. In a
/// [`Harness`](fictionet::stdlib::layer::Harness) with no worker, the test
/// reads the hello here and completes the work itself.
#[derive(Audit)]
pub struct Choosing {
    hello: Arc<Hello>,
    /// What gives the config, until it is given.
    pick: Option<Picked>,
}

impl Choosing {
    /// What the client asked for.
    pub fn hello(&self) -> &Hello {
        &self.hello
    }
}

impl Step<AsyncState, RunProc> for Choosing {
    type Output = Option<SelectedConfig>;

    fn step(
        &mut self,
        env: &mut WorldEnv<'_, AsyncState, RunProc>,
    ) -> Poll<Option<SelectedConfig>> {
        match self.pick.take() {
            Some(Pick::Now(config)) => Poll::Ready(config),
            Some(Pick::Step(mut later)) => {
                let picked = later.step(env);
                if picked.is_pending() {
                    self.pick = Some(Pick::Step(later));
                }
                picked
            }
            None => panic!("a choice is not stepped after its config"),
        }
    }

    fn cancel(self, env: &mut WorldEnv<'_, AsyncState, RunProc>) {
        if let Some(Pick::Step(later)) = self.pick {
            later.cancel(env);
        }
    }
}

impl LayerWork<AsyncState, RunProc> for Choosing {}

/// Server TLS over an ordered stream, exposing a decrypted ordered stream.
///
/// Once it has read the client's [`Hello`] it asks for its config as work
/// ([`Choosing`]): always the same one ([`new`](Self::new)), or one the world
/// picks for the hello ([`selecting`](Self::selecting)). No config refuses
/// the name with `unrecognized_name`. A handshake that has not finished by
/// its deadline ([`handshake_by`](Self::handshake_by)) fails with
/// [`HandshakeError::TimedOut`] and the connection ends. The layer holds
/// the connection's [`rustls::RunState`], which supplies its randomness,
/// time and session storage; its time moves on with the world's clock. A
/// session store the pick carries goes into the run state before the
/// connection is made.
/// A failure remains available while its alert drains, allowing the carrier to
/// report the original TLS failure even if sending the alert also fails.
///
/// The connection's budget pays for every buffer it holds: rustls's own,
/// charged by the vendored rustls before they grow (`rustls::budget`), the
/// hello snapshot, and the byte buffers it hands on, which are copies. A
/// buffer the budget has no room for waits until memory frees.
#[derive(Audit)]
pub struct TlsLayer {
    /// The time, randomness and session storage rustls reads and changes,
    /// handed to it on every call.
    #[audit(skip)]
    shared: rustls::RunState,
    /// Pays for the place a picked session store takes in `shared`, for
    /// as long as it is there. Declared after `shared`, so the place is
    /// freed before its charge is given back.
    sessions_paid: Option<Charge>,
    #[audit(skip)]
    clock: RunClock,
    #[audit(skip)]
    acceptor: Option<Acceptor>,
    #[audit(skip)]
    accepted: Option<Accepted>,
    /// The config picked for `accepted`, kept while the budget has no room
    /// for the server's flight.
    #[audit(skip)]
    unpaid_config: Option<Arc<ServerConfig>>,
    /// The session store picked with `unpaid_config`, kept while the
    /// budget has no room for its place in the run state.
    #[audit(skip)]
    unpaid_sessions: Option<SessionStore>,
    #[audit(skip)]
    tls: Option<ServerConnection>,
    /// What rustls holds of the budget, from the first byte.
    lent: Option<Lent>,
    hello: Option<Arc<Hello>>,
    select: Select,
    work: bool,
    /// The handshake's deadline, and whether its timer is armed.
    #[audit(skip)]
    deadline: Deadline,
    initialized: bool,
    #[audit(skip)]
    alert: Option<AcceptedAlert>,
    reject: bool,
    first_byte: Option<u8>,
    #[audit(skip)]
    failure: Option<HandshakeError>,
    failed: bool,
    input_ended: bool,
    ended: bool,
    closing: bool,
    end_sent: bool,
    reset: bool,
    reset_sent: bool,
    below: Option<StreamCommand>,
    above: Option<StreamEvent>,
    produced: u64,
    delivered: u64,
    pending_plaintext: usize,
    fence: Option<u64>,
    credit: u64,
}

/// Where the handshake's deadline ([`TlsLayer::handshake_by`]) stands.
/// It holds a time and nothing on the heap.
#[derive(Clone, Copy, Debug)]
enum Deadline {
    /// There is none, or none any more: the handshake finished, failed or
    /// was reset, or its timer went off.
    None,
    /// Set, and armed in the layer's first call, which has an
    /// environment to arm it with.
    Set(Instant),
    /// Armed: the layer's one timer goes off when the handshake is due.
    Armed,
}

impl TlsLayer {
    /// Serves `config` to every client, with the run state `shared`. Waits
    /// for a ClientHello without allocating rustls state yet.
    pub fn new(config: Arc<ServerConfig>, shared: rustls::RunState) -> Self {
        Self::with(Select::Config(config), shared)
    }

    /// Serves the config `select` picks for the client's hello, at once or
    /// after a step: only this handshake waits for the step. `None`
    /// refuses the name the client asked for.
    pub fn selecting(
        select: impl Fn(&Hello) -> Picked + Send + Sync + 'static,
        shared: rustls::RunState,
    ) -> Self {
        Self::with(Select::With(Arc::new(select)), shared)
    }

    /// Fails the handshake if it has not finished at `at`, picking
    /// included.
    pub fn handshake_by(mut self, at: Instant) -> Self {
        self.deadline = Deadline::Set(at);
        self
    }

    fn with(select: Select, shared: rustls::RunState) -> Self {
        Self {
            shared,
            clock: RunClock::default(),
            acceptor: None,
            accepted: None,
            unpaid_config: None,
            unpaid_sessions: None,
            sessions_paid: None,
            tls: None,
            hello: None,
            select,
            work: false,
            deadline: Deadline::None,
            initialized: false,
            lent: None,
            alert: None,
            reject: false,
            first_byte: None,
            failure: None,
            failed: false,
            input_ended: false,
            ended: false,
            closing: false,
            end_sent: false,
            reset: false,
            reset_sent: false,
            below: None,
            above: None,
            produced: 0,
            delivered: 0,
            pending_plaintext: 0,
            fence: None,
            credit: 0,
        }
    }

    /// What the client asked for, once its hello is complete.
    pub fn hello(&self) -> Option<&Hello> {
        self.hello.as_deref()
    }

    /// Whether a successful handshake is still outstanding.
    pub fn is_handshaking(&self) -> bool {
        self.tls.as_ref().is_none_or(|tls| tls.is_handshaking())
    }

    /// The negotiated application protocol, if any.
    pub fn alpn(&self) -> Option<&[u8]> {
        self.tls.as_ref().and_then(|tls| tls.alpn_protocol())
    }

    /// The protocol failure, including while its alert is still pending.
    pub fn failure(&self) -> Option<&HandshakeError> {
        self.failure.as_ref()
    }

    /// Takes the protocol failure. Taking it does not reopen the connection.
    pub fn take_failure(&mut self) -> Option<HandshakeError> {
        self.failure.take()
    }

    /// Whether ciphertext remains queued or awaits downstream completion.
    pub fn output_pending(&self) -> bool {
        self.below.is_some()
            || self.produced != self.delivered
            || self.alert.is_some()
            || self.reject
            || self.tls.as_ref().is_some_and(|tls| tls.wants_write())
    }

    fn fail(&mut self, error: HandshakeError) {
        if !self.failed {
            self.failure = Some(error);
            self.failed = true;
            self.closing = true;
        }
    }

    /// Whether the handshake is still outstanding and may yet finish: not
    /// failed and not reset.
    fn awaits_handshake(&self) -> bool {
        self.is_handshaking() && !self.failed && !self.reset
    }

    /// Fails a handshake that has not finished by its deadline. No alert:
    /// the client hears the end of the stream.
    fn time_out(&mut self) {
        self.work = false;
        self.accepted = None;
        self.fail(HandshakeError::TimedOut);
    }

    /// Brings the handshake's timer in line with the handshake, around
    /// every call. A deadline set and not yet armed is armed, or, if it
    /// has already passed, fails the handshake as its timer would have.
    /// Once the handshake is no longer outstanding the timer is disarmed
    /// for good.
    fn keep_deadline(&mut self, env: &mut Env<'_, ()>) {
        match self.deadline {
            Deadline::None => {}
            _ if !self.awaits_handshake() => {
                if matches!(self.deadline, Deadline::Armed) {
                    env.disarm(&());
                }
                self.deadline = Deadline::None;
            }
            Deadline::Set(at) if at <= env.now() => {
                self.deadline = Deadline::None;
                self.time_out();
            }
            Deadline::Set(at) => {
                self.deadline = Deadline::Armed;
                // Later than now: the case above took the rest.
                let _ = env.arm((), at);
            }
            Deadline::Armed => {}
        }
    }

    /// Runs one of the layer's calls with its deadline kept around it,
    /// after moving the run state's clock to the world's time.
    fn timed<R>(
        &mut self,
        env: &mut Env<'_, ()>,
        call: impl FnOnce(&mut Self, &mut Env<'_, ()>) -> R,
    ) -> R {
        self.clock.tick(&mut self.shared, env.now());
        self.keep_deadline(env);
        let result = call(self, env);
        self.keep_deadline(env);
        result
    }

    fn protocol_error(error: rustls::Error) -> HandshakeError {
        match error {
            rustls::Error::AlertReceived(alert) => HandshakeError::Alert(u8::from(alert)),
            error => HandshakeError::Failed(error.to_string()),
        }
    }

    fn accept(&mut self) {
        let Some(acceptor) = self.acceptor.as_mut() else {
            return;
        };
        match acceptor.accept(&mut self.shared) {
            Ok(Some(accepted)) => {
                self.accepted = Some(accepted);
                self.acceptor = None;
            }
            Ok(None) => {}
            Err(error) => {
                if self.first_byte == Some(22) {
                    self.alert = acceptor.take_alert();
                }
                self.acceptor = None;
                self.fail(Self::protocol_error(error));
            }
        }
    }

    fn hello_waits(&self) -> bool {
        self.acceptor.as_ref().is_some_and(Acceptor::wants_budget)
    }

    fn process(&mut self) {
        if let Some(tls) = self.tls.as_mut()
            && let Err(error) = tls.process_new_packets(&mut self.shared)
        {
            self.fail(Self::protocol_error(error));
        }
    }

    fn abort(&mut self) {
        self.reset = true;
        self.input_ended = true;
        self.closing = true;
        self.work = false;
        self.above = None;
        self.below = None;
        self.acceptor = None;
        self.accepted = None;
        self.unpaid_config = None;
        self.unpaid_sessions = None;
        self.tls = None;
        self.hello = None;
        self.alert = None;
        self.reject = false;
        self.failure = None;
        self.delivered = self.produced;
        self.pending_plaintext = 0;
        self.fence = None;
        self.credit = 0;
    }

    /// Puts the session store the pick carried into the run state, its
    /// place paid for first. `false` if the budget had no room: the store
    /// is kept to try again when memory frees.
    fn install_sessions(&mut self, budget: &Budget) -> bool {
        let Some(sessions) = self.unpaid_sessions.take() else {
            return true;
        };
        let Some(charge) = budget.charge(size_of::<SessionStore>()) else {
            self.unpaid_sessions = Some(sessions);
            return false;
        };
        self.shared.server_sessions = Box::new(sessions);
        self.sessions_paid = Some(charge);
        true
    }

    /// Answers the client's hello with `config`. `false` if the budget had
    /// no room for the server's flight: the hello and the config are kept
    /// to try again when memory frees.
    fn connect(&mut self, config: Arc<ServerConfig>) -> bool {
        let Some(mut accepted) = self.accepted.take() else {
            return true;
        };
        match accepted.into_connection(config.clone(), &mut self.shared) {
            Ok(mut tls) => {
                tls.set_buffer_limit(Some(CHUNK * 2));
                self.tls = Some(tls);
            }
            Err(IntoConnectionError::Unpaid) => {
                self.accepted = Some(accepted);
                self.unpaid_config = Some(config);
                return false;
            }
            Err(IntoConnectionError::Failed(error)) => {
                self.alert = accepted.take_alert();
                self.fail(Self::protocol_error(error));
            }
        }
        true
    }

    /// Ciphertext for the carrier below, copied into an allocation of its
    /// size paid for first. `None` if the budget has no room for it yet.
    fn output(&mut self, env: &Env<'_, ()>) -> Result<Option<ChargedBytes>, HandshakeError> {
        let len = if self.reject {
            UNRECOGNIZED_NAME.len()
        } else if let Some(alert) = self.alert.as_ref() {
            alert.len()
        } else {
            self.tls.as_ref().unwrap().sendable_tls_len().min(CHUNK)
        };
        let Some(mut bytes) = ChargedBytes::with_capacity(env.budget(), len) else {
            return Ok(None);
        };
        let result = if self.reject {
            bytes.write(UNRECOGNIZED_NAME.as_slice())
        } else if let Some(alert) = self.alert.as_mut() {
            alert.write(&mut bytes)
        } else {
            self.tls.as_mut().unwrap().write_tls(&mut bytes)
        };
        result.map_err(|error| HandshakeError::Failed(error.to_string()))?;
        Ok(Some(bytes))
    }

    fn credit_written(&mut self) {
        if self.fence.is_some_and(|fence| self.delivered >= fence) {
            self.credit += self.pending_plaintext as u64;
            self.pending_plaintext = 0;
            self.fence = None;
        }
    }
}

/// The layer's calls, which [`Layer`] runs with the handshake's deadline
/// kept around them ([`TlsLayer::timed`]).
impl TlsLayer {
    fn event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, HandshakeError> {
        match event {
            event if self.reset => Ok(Admit::Closed(event)),
            StreamEvent::Written(n) => {
                if n > self.produced - self.delivered {
                    return Err(HandshakeError::Failed(
                        "TLS output completed more than once".into(),
                    ));
                }
                self.delivered += n;
                self.credit_written();
                Ok(Admit::Taken)
            }
            StreamEvent::Reset => {
                self.abort();
                self.reset_sent = true;
                self.above = Some(StreamEvent::Reset);
                Ok(Admit::Taken)
            }
            event if self.input_ended || self.failed || self.reset => Ok(Admit::Closed(event)),
            StreamEvent::Ended => {
                // The end comes after every record already read: after the
                // plaintext waiting above, and after a record waiting for
                // room.
                if let Some(tls) = self.tls.as_mut()
                    && (tls.wants_budget()
                        || tls
                            .reader()
                            .into_first_chunk()
                            .is_ok_and(|bytes| !bytes.is_empty()))
                {
                    return Ok(Admit::Blocked(StreamEvent::Ended));
                }
                if self.is_handshaking() {
                    self.input_ended = true;
                    self.fail(HandshakeError::Closed);
                } else if let Some(tls) = self.tls.as_mut() {
                    match tls.read_tls(&mut &[][..]) {
                        Ok(_) => {
                            self.input_ended = true;
                            self.process();
                        }
                        Err(error) if error.kind() == io::ErrorKind::OutOfMemory => {
                            return Ok(Admit::Blocked(StreamEvent::Ended));
                        }
                        Err(error) => {
                            self.input_ended = true;
                            self.fail(HandshakeError::Failed(error.to_string()));
                        }
                    }
                } else {
                    self.input_ended = true;
                }
                Ok(Admit::Taken)
            }
            StreamEvent::Data(mut chunk) => {
                if chunk.is_empty() {
                    return Ok(Admit::Taken);
                }
                if self.accepted.is_some()
                    || self.above.is_some()
                    || self.below.is_some()
                    || self.tls.as_ref().is_some_and(|tls| {
                        tls.wants_write() || !tls.wants_read() || tls.wants_budget()
                    })
                {
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                }
                if !self.initialized {
                    let Ok((budget, lent)) = TlsBudget::counted(env.budget()) else {
                        return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                    };
                    self.lent = Some(lent);
                    self.acceptor = Some(Acceptor::with_budget(budget));
                    self.initialized = true;
                }
                if self.hello_waits() {
                    self.accept();
                    if self.failed {
                        return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                    }
                    if self.hello_waits() || self.accepted.is_some() {
                        return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                    }
                }
                let limit = chunk.len().min(CHUNK);
                let read = if let Some(tls) = self.tls.as_mut() {
                    tls.read_tls(&mut &chunk[..limit])
                } else if let Some(acceptor) = self.acceptor.as_mut() {
                    self.first_byte.get_or_insert(chunk[0]);
                    acceptor.read_tls(&mut &chunk[..limit])
                } else {
                    return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                };
                let n = match read {
                    Ok(0) => {
                        self.fail(HandshakeError::Failed("TLS took no input bytes".into()));
                        return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                    }
                    Ok(n) => n,
                    // No room to read into: the bytes wait, and the runner
                    // comes back when memory frees.
                    Err(error) if error.kind() == io::ErrorKind::OutOfMemory => {
                        return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                    }
                    Err(error) => {
                        self.fail(HandshakeError::Failed(error.to_string()));
                        return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                    }
                };
                chunk.advance(n);
                if self.acceptor.is_some() {
                    self.accept();
                } else {
                    self.process();
                }
                Ok(if chunk.is_empty() {
                    Admit::Taken
                } else {
                    Admit::Partial(StreamEvent::Data(chunk))
                })
            }
        }
    }

    fn command(&mut self, command: StreamCommand) -> Result<Admit<StreamCommand>, HandshakeError> {
        if matches!(command, StreamCommand::Reset) && !self.reset {
            self.abort();
            return Ok(Admit::Taken);
        }
        if self.closing || self.failed || self.reset {
            return Ok(Admit::Closed(command));
        }
        match command {
            StreamCommand::Reset => Ok(Admit::Closed(StreamCommand::Reset)),
            StreamCommand::End => {
                if self.is_handshaking() || !self.tls.as_mut().unwrap().send_close_notify() {
                    return Ok(Admit::Blocked(StreamCommand::End));
                }
                self.closing = true;
                Ok(Admit::Taken)
            }
            StreamCommand::Write(mut chunk) => {
                if self.is_handshaking() || self.pending_plaintext != 0 || self.output_pending() {
                    return Ok(Admit::Blocked(StreamCommand::Write(chunk)));
                }
                if chunk.is_empty() {
                    return Ok(Admit::Taken);
                }
                // Takes none if the budget has no room for its records.
                let n = self
                    .tls
                    .as_mut()
                    .unwrap()
                    .writer()
                    .write(&chunk[..chunk.len().min(CHUNK)])
                    .map_err(|error| HandshakeError::Failed(error.to_string()))?;
                if n == 0 {
                    return Ok(Admit::Blocked(StreamCommand::Write(chunk)));
                }
                self.pending_plaintext = n;
                chunk.advance(n);
                Ok(if chunk.is_empty() {
                    Admit::Taken
                } else {
                    Admit::Partial(StreamCommand::Write(chunk))
                })
            }
        }
    }

    fn done(
        &mut self,
        env: &mut Env<'_, ()>,
        config: Option<SelectedConfig>,
    ) -> Result<(), HandshakeError> {
        if self.failed || self.reset {
            // A pick that finished after the handshake gave up.
            return Ok(());
        }
        if self.accepted.is_none() {
            return Err(HandshakeError::Failed(
                "TLS configuration without a client hello".into(),
            ));
        }
        self.work = false;
        let Some(config) = config else {
            self.accepted = None;
            self.reject = true;
            self.fail(HandshakeError::Rejected);
            return Ok(());
        };
        // This owned variant fragments every outgoing record at 512 bytes.
        // Its caller still supplies certificates, protocol choices and entropy.
        let mut tls_config = (*config.config).clone();
        tls_config.max_fragment_size = Some(512);
        let tls_config = Arc::new(tls_config);
        // Without room for the store's place or the flight, `advance`
        // tries again when memory frees.
        self.unpaid_sessions = config.sessions;
        if !self.install_sessions(env.budget()) {
            self.unpaid_config = Some(tls_config);
            return Ok(());
        }
        self.connect(tls_config);
        Ok(())
    }

    fn step(&mut self, env: &mut Env<'_, ()>) -> Result<bool, HandshakeError> {
        if self.reset {
            if self.below.is_none() && !self.reset_sent {
                self.below = Some(StreamCommand::Reset);
                self.reset_sent = true;
                env.made_output();
                return Ok(true);
            }
            return Ok(false);
        }
        if self.hello_waits() {
            self.accept();
            if self.hello_waits() {
                return Ok(false);
            }
            if self.failed {
                env.took_input();
                return Ok(true);
            }
        }
        if self.hello.is_none()
            && let Some(accepted) = self.accepted.as_ref()
        {
            let hello = accepted.client_hello();
            let (count, payload) = hello.alpn().map_or((0, 0), |protocols| {
                protocols.fold((0, 0), |(count, size), protocol| {
                    (count + 1, size + protocol.len())
                })
            });
            let bytes = std::mem::size_of::<Hello>()
                + 2 * std::mem::size_of::<usize>()
                + count * std::mem::size_of::<Vec<u8>>()
                + payload
                + hello.server_name().map_or(0, str::len);
            let Some(charge) = env.budget().charge(bytes) else {
                return Ok(false);
            };
            let mut alpn = Vec::with_capacity(count);
            if let Some(protocols) = hello.alpn() {
                alpn.extend(protocols.map(<[u8]>::to_vec));
            }
            self.hello = Some(Arc::new(Hello {
                server_name: hello.server_name().map(str::to_owned),
                alpn,
                _charge: charge,
            }));
            self.work = true;
            env.made_output();
            return Ok(true);
        }
        // Memory freed since the budget had no room for the server's
        // flight, or for a record waiting in rustls.
        let mut moved = false;
        if let Some(config) = self.unpaid_config.take() {
            if !self.install_sessions(env.budget()) {
                self.unpaid_config = Some(config);
                return Ok(false);
            }
            if !self.connect(config) {
                return Ok(false);
            }
            // The config the pick gave is in.
            env.took_input();
            moved = true;
        }
        if let Some(tls) = self.tls.as_mut()
            && tls.wants_budget()
        {
            self.process();
            // Records that waited for memory are read.
            if !self.tls.as_ref().is_some_and(|tls| tls.wants_budget()) {
                env.took_input();
                moved = true;
            }
        }
        // At most one charged chunk each way is retained by this layer.
        if self.below.is_none()
            && (self.reject
                || self.alert.is_some()
                || self.tls.as_ref().is_some_and(|tls| tls.wants_write()))
        {
            let Some(bytes) = self.output(env)? else {
                return Ok(moved);
            };
            self.reject = false;
            let wrote = !bytes.is_empty();
            if wrote {
                self.produced += bytes.len() as u64;
                self.below = Some(StreamCommand::Write(Chunk::from(bytes)));
                env.made_output();
            } else {
                self.alert = None;
            }
            let mut credited = false;
            if self.pending_plaintext != 0
                && self.fence.is_none()
                && !self.tls.as_ref().is_some_and(|tls| tls.wants_write())
            {
                self.fence = Some(self.produced);
                let before = self.credit;
                self.credit_written();
                // Credit for the layer above is a write completion to come.
                credited = self.credit != before;
                if credited {
                    env.made_output();
                }
            }
            // An answer with no bytes and no credit is no change, and the
            // rest of the step goes on.
            if wrote || credited {
                return Ok(true);
            }
        }
        if self.above.is_none()
            && !self.ended
            && !self.failed
            && let Some(tls) = self.tls.as_mut()
        {
            match tls.reader().into_first_chunk() {
                Ok([]) => {
                    self.ended = true;
                    self.input_ended = true;
                    self.above = Some(StreamEvent::Ended);
                    env.made_output();
                    return Ok(true);
                }
                Ok(plaintext) => {
                    let n = plaintext.len().min(CHUNK);
                    let Some(bytes) = ChargedBytes::copy_of(env.budget(), &plaintext[..n]) else {
                        return Ok(false);
                    };
                    tls.reader().consume(n);
                    self.above = Some(StreamEvent::Data(Chunk::from(bytes)));
                    env.made_output();
                    return Ok(true);
                }
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {}
                Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => {
                    self.ended = true;
                    self.above = Some(StreamEvent::Ended);
                    env.made_output();
                    return Ok(true);
                }
                Err(error) => self.fail(HandshakeError::Failed(error.to_string())),
            }
        }
        if self.closing && !self.end_sent && !self.output_pending() {
            self.end_sent = true;
            self.below = Some(StreamCommand::End);
            env.made_output();
            return Ok(true);
        }
        if self.failed
            && !self.output_pending()
            && let Some(error) = self.failure.take()
        {
            return Err(error);
        }
        Ok(moved)
    }
}

impl Layer for TlsLayer {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = ();
    /// The handshake's deadline, the one timer.
    type Timer = ();
    type Work = Choosing;
    type Done = Option<SelectedConfig>;
    type Error = HandshakeError;

    /// Terminal once its own direction is over below: its `close_notify`
    /// and the end of the stream went down, or a reset did, and the
    /// carrier took them, or the carrier was reset. What the peer still
    /// sends is for the layer above, so a chain with this below it ends
    /// when that layer does.
    fn is_terminal(&self) -> bool {
        (self.end_sent || self.reset_sent) && self.below.is_none()
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, HandshakeError> {
        self.timed(env, |layer, env| layer.event(env, event))
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, ()>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, HandshakeError> {
        self.timed(env, |layer, _| layer.command(command))
    }

    fn on_done(&mut self, env: &mut Env<'_, ()>, config: Self::Done) -> Result<(), HandshakeError> {
        self.timed(env, |layer, env| layer.done(env, config))
    }

    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, HandshakeError> {
        self.timed(env, Self::step)
    }

    /// The handshake is due: it fails if it is still outstanding.
    fn on_timer(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<(), HandshakeError> {
        self.deadline = Deadline::None;
        if self.awaits_handshake() {
            self.time_out();
        }
        Ok(())
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        self.below.take()
    }

    fn take_event(&mut self) -> Option<StreamEvent> {
        if self.credit != 0 {
            return Some(StreamEvent::Written(std::mem::take(&mut self.credit)));
        }
        self.above.take()
    }

    fn take_urgent(&mut self) -> Option<StreamEvent> {
        (self.credit != 0).then(|| StreamEvent::Written(std::mem::take(&mut self.credit)))
    }

    fn take_work(&mut self) -> Option<Choosing> {
        if !std::mem::take(&mut self.work) {
            return None;
        }
        let hello = self.hello.clone()?;
        let pick = match &self.select {
            Select::Config(config) => Pick::Now(Some(config.clone().into())),
            Select::With(select) => select(&hello),
        };
        Some(Choosing {
            hello,
            pick: Some(pick),
        })
    }
}

impl Negotiation for TlsLayer {
    fn handshake(&self) -> Handshake<'_> {
        if self.failed || self.reset {
            Handshake::Failed
        } else if self.is_handshaking() {
            Handshake::Pending
        } else {
            Handshake::Established {
                server_name: self.hello().and_then(Hello::server_name),
                alpn: self.alpn(),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::layer::Driver;
    use fictionet::stdlib::services::tls;

    #[test]
    fn a_hello_waiting_for_memory_is_parsed_without_more_input() {
        let entropy = fictionet::Stream::new([1; 32]);
        let shared = || {
            tls::run_state_from(
                &mut fictionet::Stream::new([2; 32]),
                Instant::ZERO,
                std::time::SystemTime::UNIX_EPOCH,
            )
        };
        let config = tls::client_config_builder()
            .with_safe_default_protocol_versions()
            .unwrap()
            .with_root_certificates(rustls::RootCertStore::empty())
            .with_no_client_auth();
        let mut client = rustls::ClientConnection::new(
            Arc::new(config),
            "example.test".try_into().unwrap(),
            &mut shared(),
        )
        .unwrap();
        let mut hello = Vec::new();
        client.write_tls(&mut hello).unwrap();
        let final_byte = hello.pop().unwrap();
        let budget = Budget::new(1 << 20);
        let layer = TlsLayer::selecting(|_| Pick::Now(None), shared());
        let mut driver = Driver::new(
            layer,
            entropy.child(fictionet::Label::Named("server")),
            budget.clone(),
            Instant::ZERO,
        );
        assert!(matches!(
            driver
                .deliver(StreamEvent::Data(Chunk::unpaid(hello)))
                .unwrap(),
            Admit::Taken
        ));
        let held = budget.charge(budget.limit() - budget.used()).unwrap();
        assert!(matches!(
            driver
                .deliver(StreamEvent::Data(Chunk::unpaid([final_byte])))
                .unwrap(),
            Admit::Taken
        ));
        assert!(driver.layer().hello_waits());
        assert!(!driver.run().unwrap());
        assert!(driver.take_work().is_none());
        drop(held);
        driver.run().unwrap();
        assert!(!driver.layer().hello_waits());
        assert!(driver.take_work().is_some());
    }
}
