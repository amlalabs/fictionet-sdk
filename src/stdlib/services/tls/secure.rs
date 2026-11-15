use super::{Handshake, Negotiation, TlsLayer};
use fictionet::stdlib::layer::{
    Admit, ByteStream, Chain, CommandOf, Env, EventOf, Later, Layer, Lower, Side, StreamCommand,
    StreamEvent, Successor, Upper,
};
use fictionet_buf::Audit;

/// A TLS negotiation layer with the layer above it made once the handshake is done,
/// from what the handshake settled: the name in the client's hello and the
/// protocol both sides agreed on with ALPN.
///
/// The default is [`Chain`]`<TlsLayer, `[`Later`]`<U>>`: the plaintext the client sends
/// right after its handshake waits in order until `make` has made the layer
/// above, then reaches it first. A handshake that fails never makes it.
/// Once negotiation reports failure, no more plaintext reaches the application,
/// including plaintext it previously refused. Control events and final commands
/// still pass through, and TLS still drains its alerts.
///
/// It is also what STARTTLS switches to: a plaintext layer whose
/// [`Handoff`](fictionet::stdlib::layer::Handoff) names a `Secure` as what
/// comes next runs in a [`Switch`](fictionet::stdlib::layer::Switch), and
/// `make` carries the plaintext session's context into the layer above.
/// As the switch's [`Successor`] it reads none of the bytes that came
/// before it took over.
#[derive(Audit)]
pub struct Secure<U: Layer<Lower = ByteStream>, F, T: Negotiation = TlsLayer> {
    chain: Chain<Driven<T>, Later<U>>,
    #[audit(skip)]
    make: Option<F>,
    refused: bool,
    reset_sent: bool,
}


impl<U, F, T> Secure<U, F, T>
where
    U: Layer<Lower = ByteStream>,
    T: Negotiation,
    F: FnOnce(&T) -> Option<U>,
{
    /// `tls`, with what `make` makes from it above, once its handshake is
    /// done. Returning `None` refuses the connection and emits one reset.
    pub fn new(tls: T, make: F) -> Secure<U, F, T> {
        Secure {
            chain: Chain::new(
                Driven {
                    tls,
                    event: None,
                    urgent: None,
                },
                Later::new(),
            ),
            make: Some(make),
            refused: false,
            reset_sent: false,
        }
    }



    /// The TLS layer.
    pub fn tls(&self) -> &T {
        &self.chain.lower().tls
    }

    /// The layer above, once it is made.
    pub fn upper(&self) -> Option<&U> {
        self.chain.upper().get()
    }
}

impl<U, F, T> Layer for Secure<U, F, T>
where
    U: Layer<Lower = ByteStream>,
    T: Negotiation,
    F: FnOnce(&T) -> Option<U>,
{
    type Lower = ByteStream;
    type Upper = U::Upper;
    type Report = Side<T::Report, U::Report>;
    type Timer = Side<T::Timer, U::Timer>;
    type Work = Side<T::Work, U::Work>;
    type Done = Side<T::Done, U::Done>;
    type Error = Side<T::Error, U::Error>;

    fn report_bytes(report: &Self::Report) -> Option<usize> {
        match report {
            Side::Lower(report) => T::report_bytes(report),
            Side::Upper(report) => U::report_bytes(report),
        }
    }

    fn depth(&self) -> usize {
        self.chain.depth()
    }

    fn is_terminal(&self) -> bool {
        self.refused || self.chain.is_terminal()
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        if self.refused {
            return Ok(Admit::Closed(event));
        }
        self.chain.on_event(env, event)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        command: CommandOf<U::Upper>,
    ) -> Result<Admit<CommandOf<U::Upper>>, Self::Error> {
        if self.refused {
            return Ok(Admit::Closed(command));
        }
        self.chain.on_command(env, command)
    }

    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        self.chain.on_timer(env, timer)
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        self.chain.on_done(env, done)
    }

    fn advance(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Result<bool, Self::Error> {
        if self.refused {
            return Ok(false);
        }
        let lower = env.scoped(self.chain.lower_mut(), Side::Lower, Lower, |driven, env| {
            driven.step(env)
        });
        let mut moved = lower.as_ref().copied().unwrap_or(false);
        match self.tls().handshake() {
            Handshake::Pending => return lower.map_err(Side::Lower),
            Handshake::Failed => {
                let mut dropped = self
                    .chain
                    .retain_events(|event| !matches!(event, StreamEvent::Data(_)));
                let driven = self.chain.lower_mut();
                for slot in [&mut driven.event, &mut driven.urgent] {
                    if matches!(slot, Some(StreamEvent::Data(_))) {
                        *slot = None;
                        dropped = true;
                    }
                }
                // Plaintext from a failed handshake is input dropped.
                if dropped {
                    env.took_input();
                    moved = true;
                }
            }
            Handshake::Established { .. } => {
                if let Some(make) = self.make.take() {
                    let Some(upper) = make(self.tls()) else {
                        self.refused = true;
                        // A refused connection has nothing left to time.
                        env.disarm_where(|_| true);
                        // Its reset is the output.
                        env.made_output();
                        return Ok(true);
                    };
                    // The chain calls the `Later` one level down, on its upper side.
                    let later = self.chain.upper_mut();
                    let made_again = false;
                    // A layer made again with the kept factory has nowhere
                    // to go: the one above is set once.
                    if !made_again {
                        env.scoped(later, Side::Upper, Upper, |later, env| {
                            later.set(env, upper)
                        });
                    }
                    // The handshake's result is taken: the layer above is made.
                    env.took_input();
                    moved = true;
                }
            }
        }
        let upper = self.chain.advance(env);
        // Deliver already-produced control before surfacing the lower error.
        // The connection still fails on this turn, with its original error.
        lower.map_err(Side::Lower)?;
        Ok(upper? || moved)
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<CommandOf<ByteStream>> {
        if self.refused {
            return (!std::mem::replace(&mut self.reset_sent, true))
                .then_some(StreamCommand::Reset);
        }
        self.chain.take_command(env)
    }

    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<U::Upper>> {
        self.chain.take_event(_env)
    }

    fn take_urgent(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<U::Upper>> {
        self.chain.take_urgent(_env)
    }

    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        self.chain.cancel(env);
        self.make = None;
    }

    fn take_work(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Self::Work> {
        if self.refused {
            return None;
        }
        self.chain.take_work(_env)
    }
}

/// STARTTLS: a plaintext layer names a `Secure` as what comes next. TLS
/// starts on the carrier when it takes over and reads none of the bytes
/// that came before, so no plaintext the client pipelined after its request
/// reaches it, whatever the plaintext layer did with them.
impl<U, F, T> Successor<Secure<U, F, T>> for Secure<U, F, T>
where
    U: Layer<Lower = ByteStream>,
    T: Negotiation,
    F: FnOnce(&T) -> Option<U>,
{
    fn succeed(next: Secure<U, F, T>) -> Secure<U, F, T> {
        next
    }

    fn inherits(event: &StreamEvent) -> bool {
        !matches!(event, StreamEvent::Data(_))
    }
}

// Stage the lower step and its output before checking negotiation. Chain
// must not call into TLS between that check and application delivery.
#[derive(Audit)]
struct Driven<T> {
    tls: T,
    event: Option<StreamEvent>,
    urgent: Option<StreamEvent>,
}

impl<T: Negotiation> Driven<T> {
    fn step(&mut self, env: &mut Env<'_, T::Report, T::Timer>) -> Result<bool, T::Error> {
        let advanced = self.tls.advance(env);
        let mut moved = false;
        if self.urgent.is_none() {
            self.urgent = self.tls.take_urgent(env);
            moved |= self.urgent.is_some();
        }
        if self.event.is_none() {
            self.event = self.tls.take_event(env);
            moved |= self.event.is_some();
        }
        // An event taken from the TLS layer is input this one took.
        if moved {
            env.took_input();
        }
        advanced.map(|progress| progress || moved)
    }
}

impl<T: Negotiation> Layer for Driven<T> {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = T::Report;
    type Timer = T::Timer;
    type Work = T::Work;
    type Done = T::Done;
    type Error = T::Error;

    fn report_bytes(report: &Self::Report) -> Option<usize> {
        T::report_bytes(report)
    }

    fn depth(&self) -> usize {
        self.tls.depth()
    }

    fn is_terminal(&self) -> bool {
        self.tls.is_terminal()
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        self.tls.on_event(env, event)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, Self::Error> {
        self.tls.on_command(env, command)
    }

    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        self.tls.on_timer(env, timer)
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        self.tls.on_done(env, done)
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamCommand> {
        self.tls.take_command(env)
    }

    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamEvent> {
        self.urgent.take().or_else(|| self.event.take())
    }

    fn take_urgent(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamEvent> {
        self.urgent.take()
    }

    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        self.tls.cancel(env);
        self.event = None;
        self.urgent = None;
    }

    fn take_work(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Self::Work> {
        self.tls.take_work(_env)
    }
}

