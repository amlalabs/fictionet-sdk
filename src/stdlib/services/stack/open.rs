use std::collections::VecDeque;
use std::task::Poll;

use fictionet::Keeping;
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, ChargedBytes, Chunk, Layer, LayerWork, StreamCommand, StreamEvent,
};
use fictionet::stdlib::network::{ConnError, Connection};
use fictionet::world::Env;

use super::live::{Halt, Live};
use super::{StackError, StreamEnd, StreamLimits};

/// The most decrypted, decoded or otherwise delivered bytes an opened
/// stack holds for its reader before the stack's input waits.
const ROOM: usize = 64 * 1024;
/// The most bytes one write offers the stack.
const WRITE: usize = 16 * 1024;

/// A stack with a byte stream above it, run over a live connection, as a
/// [`Connection`]: reads are the stack's bytes from above, and writes go
/// down through it. TLS over TCP opened this way is a connection that
/// carries the decrypted bytes.
///
/// Reading, writing or flushing moves the stack and the connection
/// underneath on, with the same runner as [`stream`](crate::run::stream). A
/// write returns as soon as the stack takes its bytes. A flush returns once
/// the stack reports every byte it took written ([`StreamEvent::Written`]
/// from above), so a flush that returns has crossed every layer and the
/// transport took what they made of it. The stack carries one write at a
/// time: the next write waits until the one before is written. Bytes the
/// stack delivers wait for a read, up to 64 KiB; past that the stack's
/// input waits, and with it the peer.
///
/// The runner moves on in the step of whoever reads, writes or flushes,
/// with that step's `Env`, and a wake from outside the core wakes that
/// proc. The stack's work runs under a separate owner's environment, so
/// a connection can move between tasks. [`cancel`](Self::cancel) gives
/// back what the work holds, and [`rest`](Self::rest) lets go of the wake
/// it waits on while its user does not move it. The world owns its work;
/// dropping the connection cancels it immediately when the run lends an
/// environment, or wakes its owner to cancel it on its next step.
pub struct Opened<L: Layer<Lower = ByteStream, Upper = ByteStream>, C> {
    live: Live<L, C>,
    above: Above,
    /// End went to the stack.
    closing: bool,
}

/// What came up from the stack and has not been read.
#[derive(Default)]
struct Above {
    bytes: VecDeque<Chunk>,
    len: usize,
    /// Bytes the stack took and has not yet reported written.
    unwritten: u64,
    ended: bool,
    reset: bool,
    /// The rule an exploration broke on purpose, if any.
    #[cfg(feature = "explore")]
    mutation: WriteMutation,
}

/// Whether writes run without the rule [`WriteMutation::$rule`] takes
/// out: only ever in a build with the `explore` feature.
#[cfg(feature = "explore")]
macro_rules! without {
    ($above:expr, $rule:ident) => {
        $above.mutation == WriteMutation::$rule
    };
}

#[cfg(not(feature = "explore"))]
macro_rules! without {
    ($above:expr, $rule:ident) => {
        false
    };
}

/// A rule of [`Opened::poll_write`] taken out, chosen at run time with
/// [`Opened::mutate`]. The explorer runs writes with each, and must
/// find the property the rule keeps broken.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum WriteMutation {
    /// Every rule kept.
    #[default]
    None,
    /// A write the stack took in part is confirmed whole.
    ConfirmWhole,
    /// A completion from the stack settles every byte outstanding, not
    /// the bytes it reports.
    SettleAll,
    /// A write the stack took is not remembered as outstanding.
    ForgetWrite,
    /// A write looks at the earlier write before it runs the stack.
    LookFirst,
}

/// What an [`Opened`] holds besides its stack, for explorations: the
/// runner's state, what came up and was not read, how many written bytes
/// are outstanding, how it ended, and whether it is closing.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct OpenedSnapshot {
    stream: Option<super::StreamSnapshot>,
    bytes: Vec<Vec<u8>>,
    unwritten: u64,
    ended: bool,
    reset: bool,
    closing: bool,
    mutation: WriteMutation,
}

impl Above {
    fn take(&mut self, event: StreamEvent) -> Admit<StreamEvent> {
        match event {
            StreamEvent::Data(chunk) if self.len >= ROOM => {
                Admit::Blocked(StreamEvent::Data(chunk))
            }
            StreamEvent::Data(chunk) => {
                self.len += chunk.len();
                self.bytes.push_back(chunk);
                Admit::Taken
            }
            StreamEvent::Written(_) if without!(self, SettleAll) => {
                self.unwritten = 0;
                Admit::Taken
            }
            StreamEvent::Written(n) => {
                self.unwritten = self.unwritten.saturating_sub(n);
                Admit::Taken
            }
            StreamEvent::Ended => {
                self.ended = true;
                Admit::Taken
            }
            StreamEvent::Reset => {
                self.ended = true;
                self.reset = true;
                Admit::Taken
            }
        }
    }
}

impl<L, C> Opened<L, C>
where
    L: Layer<Lower = ByteStream, Upper = ByteStream>,
    L::Error: Into<ConnError>,
{
    /// Runs `stack` over `conn`, drawing from `entropy` and charging
    /// `budget`, with no idle or write limit: the connection's user decides
    /// how long to wait.
    pub fn new(entropy: fictionet::Stream, conn: C, stack: L, budget: Budget) -> Opened<L, C> {
        let limits = StreamLimits {
            idle: None,
            write_timeout: None,
        };
        Opened {
            live: Live::new(entropy, conn, stack, budget, limits),
            above: Above::default(),
            closing: false,
        }
    }

    /// Ends it before it is done, in the step of `env`: cancels the
    /// stack's work, which gives back what it holds.
    pub fn cancel<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        L::Work: LayerWork<S, P>,
    {
        self.live.cancel(env);
    }

    /// Lets go of the wake it waits on, in the step of `env`: for a stack
    /// its user stops moving for now. The next call that moves it waits
    /// anew.
    pub fn rest<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        L::Work: LayerWork<S, P>,
    {
        self.live.rest(env);
    }

    /// Runs writes from now on without the rule `mutation` takes out, or
    /// with every rule for [`WriteMutation::None`].
    #[cfg(feature = "explore")]
    pub fn mutate(&mut self, mutation: WriteMutation) {
        self.above.mutation = mutation;
    }

    /// What it holds besides the stack, with times taken from `now`, for
    /// explorations.
    #[cfg(feature = "explore")]
    pub fn snapshot(&self, now: fictionet::time::Instant) -> OpenedSnapshot {
        let probe = super::StreamProbe::default();
        self.live.observe(&probe);
        OpenedSnapshot {
            // An opened stack has no limits, so no horizon applies.
            stream: probe.snapshot(now, std::time::Duration::ZERO),
            bytes: self
                .above
                .bytes
                .iter()
                .map(|chunk| chunk.to_vec())
                .collect(),
            unwritten: self.above.unwritten,
            ended: self.above.ended,
            reset: self.above.reset,
            closing: self.closing,
            mutation: self.above.mutation,
        }
    }

    /// The stack.
    pub fn stack(&self) -> &L {
        self.live.stack()
    }

    /// The stack, to change. What it then has to move moves in the next
    /// call that runs it.
    pub fn with_stack<S: Keeping<P>, P, R>(
        &mut self,
        env: &mut Env<'_, S, P>,
        call: impl FnOnce(&mut L, &mut crate::stdlib::layer::Env<'_, L::Report, L::Timer>) -> R,
    ) -> Option<R>
    where
        L::Work: LayerWork<S, P> + Send + 'static,
    {
        self.live
            .with_driver(env, |driver, env| driver.with_layer(env.room(), call))
    }

    /// The connection underneath.
    pub fn conn(&self) -> &C {
        self.live.conn()
    }

    /// Moves the stack and its connection on until nothing more can move
    /// now, in the step of `env`. `Pending` while it waits, having declared
    /// through `env` what moves it again; `Ready` when reading or writing
    /// the connection failed, which stepping again retries, or with how the
    /// run ended: the stack's own error the first time it gives up.
    pub(crate) fn poll_run<S: Keeping<P>, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
    ) -> Poll<Result<Halt, StackError<L::Error>>>
    where
        L::Work: LayerWork<S, P, Output = L::Done> + Send + 'static,
        L::Done: Send + 'static,
        C: Connection<S, P>,
    {
        // The connection may have moved to another proc since: a wake from
        // outside goes to the proc that steps it now.
        self.live.rebind(env);
        let above = &mut self.above;
        self.live
            .poll(env, &mut |event| above.take(event), &mut |_| {})
    }

    /// Runs the stack in the step of `env`, with a failure as the
    /// connection's error.
    fn pump<S: Keeping<P>, P>(&mut self, env: &mut Env<'_, S, P>) -> Result<(), ConnError>
    where
        L::Work: LayerWork<S, P, Output = L::Done> + Send + 'static,
        L::Done: Send + 'static,
        C: Connection<S, P>,
    {
        let polled = self.poll_run(env);
        match polled {
            Poll::Pending => Ok(()),
            Poll::Ready(Ok(Halt::Conn(e))) => Err(e),
            Poll::Ready(Ok(Halt::End(StreamEnd::Conn(e)))) => Err(e),
            Poll::Ready(Ok(Halt::End(StreamEnd::Reset))) => Err(ConnError::Reset),
            Poll::Ready(Ok(Halt::End(_))) => Err(ConnError::Broken),
            Poll::Ready(Err(StackError::Cancelled)) => Err(ConnError::Cancelled),
            Poll::Ready(Err(StackError::Layer(e))) => Err(e.into()),
            Poll::Ready(Err(
                StackError::Timer { .. } | StackError::Unmoved { .. } | StackError::Panicked(_),
            )) => Err(ConnError::Broken),
        }
    }

    /// Reads what the stack delivered into `buf`, if it delivered anything,
    /// or its end.
    fn deliver(&mut self, buf: &mut [u8]) -> Option<Result<usize, ConnError>> {
        if let Some(chunk) = self.above.bytes.front_mut() {
            let n = chunk.len().min(buf.len());
            buf[..n].copy_from_slice(&chunk[..n]);
            chunk.advance(n);
            if chunk.is_empty() {
                self.above.bytes.pop_front();
            }
            self.above.len -= n;
            return Some(Ok(n));
        }
        if self.above.reset {
            return Some(Err(ConnError::Reset));
        }
        self.above.ended.then_some(Ok(0))
    }
}

/// An opened stack is a connection in the world its connection underneath
/// and its stack's work are of, when that world's steps can be woken from
/// outside the core.
impl<L, C, S: Keeping<P>, P> Connection<S, P> for Opened<L, C>
where
    L: Layer<Lower = ByteStream, Upper = ByteStream> + Send + 'static,
    L::Work: LayerWork<S, P, Output = L::Done> + Send + 'static,
    L::Done: Send + 'static,
    L::Error: Into<ConnError>,
    L::Report: Send,
    C: Connection<S, P>,
{
    fn poll_read(
        &mut self,
        env: &mut Env<'_, S, P>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let Some((owner, region)) = self.live.owner(env) else {
            return Poll::Ready(Err(ConnError::Cancelled));
        };
        S::enter_works(env, owner, region.as_ref(), |env| {
            if buf.is_empty() {
                return Poll::Ready(Ok(0));
            }
            // What came before goes first; a failure comes before what this
            // call brings.
            if let Some(read) = self.deliver(buf) {
                return Poll::Ready(read);
            }
            self.pump(env)?;
            match self.deliver(buf) {
                Some(read) => Poll::Ready(read),
                None => Poll::Pending,
            }
        })
        .unwrap_or(Poll::Ready(Err(ConnError::Cancelled)))
    }

    fn poll_write(
        &mut self,
        env: &mut Env<'_, S, P>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let Some((owner, region)) = self.live.owner(env) else {
            return Poll::Ready(Err(ConnError::Cancelled));
        };
        S::enter_works(env, owner, region.as_ref(), |env| {
            if without!(self.above, LookFirst) && self.above.unwritten > 0 {
                return Poll::Pending;
            }
            self.pump(env)?;
            if self.closing {
                return Poll::Ready(Err(ConnError::Closed));
            }
            if data.is_empty() {
                return Poll::Ready(Ok(0));
            }
            // One write at a time: the stack holds at most one write's bytes.
            if self.above.unwritten > 0 {
                return Poll::Pending;
            }
            let n = data.len().min(WRITE);
            let bytes = ChargedBytes::copy_of(self.live.driver().budget(), &data[..n])
                .ok_or(ConnError::Broken)?;
            let command = StreamCommand::Write(Chunk::from(bytes));
            let taken = match self
                .live
                .with_driver(env, |driver, env| driver.command(env.room(), command))
                .ok_or(ConnError::Cancelled)?
                .map_err(Into::into)?
            {
                Admit::Taken => n,
                Admit::Partial(StreamCommand::Write(_)) if without!(self.above, ConfirmWhole) => n,
                Admit::Partial(StreamCommand::Write(rest)) => n - rest.len(),
                Admit::Closed(_) => return Poll::Ready(Err(ConnError::Closed)),
                Admit::Blocked(_) => return Poll::Pending,
                Admit::Partial(_) => return Poll::Ready(Err(ConnError::Broken)),
            };
            if !without!(self.above, ForgetWrite) {
                self.above.unwritten += taken as u64;
            }
            Poll::Ready(Ok(taken))
        })
        .unwrap_or(Poll::Ready(Err(ConnError::Cancelled)))
    }

    fn poll_flush(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        let Some((owner, region)) = self.live.owner(env) else {
            return Poll::Ready(Err(ConnError::Cancelled));
        };
        S::enter_works(env, owner, region.as_ref(), |env| {
            self.pump(env)?;
            if self.above.unwritten == 0 {
                Poll::Ready(Ok(()))
            } else {
                Poll::Pending
            }
        })
        .unwrap_or(Poll::Ready(Err(ConnError::Cancelled)))
    }

    fn poll_shutdown(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        let Some((owner, region)) = self.live.owner(env) else {
            return Poll::Ready(Err(ConnError::Cancelled));
        };
        S::enter_works(env, owner, region.as_ref(), |env| {
            self.pump(env)?;
            if !self.closing {
                match self
                    .live
                    .with_driver(env, |driver, env| {
                        driver.command(env.room(), StreamCommand::End)
                    })
                    .ok_or(ConnError::Cancelled)?
                    .map_err(Into::into)?
                {
                    Admit::Taken | Admit::Closed(_) => self.closing = true,
                    _ => return Poll::Pending,
                }
                self.pump(env)?;
            }
            if self.live.shut() {
                Poll::Ready(Ok(()))
            } else {
                Poll::Pending
            }
        })
        .unwrap_or(Poll::Ready(Err(ConnError::Cancelled)))
    }

    /// Asks the connection underneath.
    fn poll_gone(&self, env: &mut Env<'_, S, P>) -> Poll<()> {
        self.live.conn().poll_gone(env)
    }
}
