//! A listener's handshake decisions, immediate or resumed by its connection.

use std::net::SocketAddr;
use std::sync::Arc;
use std::task::Poll;

use fictionet::stdlib::layer::{Audit, Held};
use fictionet::stdlib::network::ip::{Ipv4Option, Ipv4Reply};
use fictionet::stdlib::services::tls::{AtOnce, Pick};
use fictionet::world::{Env, ProcId, Step};

use super::{AckAnswer, Handshake, Kept, Segments, Syn, SynAnswer, TcpOption};

/// A SYN retained while a listener decides how to answer it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Offer {
    /// TCP options in wire order.
    pub options: Arc<[TcpOption]>,
    /// IPv4 options, empty for IPv6.
    pub ipv4_options: Arc<[Ipv4Option]>,
    /// Listener address and port.
    pub to: SocketAddr,
    /// Peer address and port.
    pub from: SocketAddr,
    /// Initial peer sequence number.
    pub seq: u32,
    /// Whether this attempt uses a stateless SYN cookie.
    pub cookie: bool,
}

impl Offer {
    /// Borrows the SYN's wire values.
    pub fn syn(&self) -> Syn<'_> {
        Syn {
            options: &self.options,
            ipv4_options: &self.ipv4_options,
            to: self.to,
            from: self.from,
            seq: self.seq,
            cookie: self.cookie,
        }
    }
}

impl fictionet_buf::Fork for Offer {
    fn fork(&self) -> Self {
        self.clone()
    }
}

/// The handshake transition awaiting a listener's decision.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Question {
    /// Decide the SYN-ACK options, or refuse the SYN.
    Syn(Offer),
    /// Validate the completed handshake and install its segment options.
    Ack {
        /// Peer that returned the ACK or SYN cookie.
        from: SocketAddr,
        /// Handshake through its final ACK.
        handshake: Handshake,
    },
}

/// A handshake question and the native owners of its lifetime.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Request {
    /// The listener lease that accepted this attempt.
    pub listener: ProcId,
    /// The connection, or the one-shot owner of a cookie reply.
    pub connection: ProcId,
    /// The transition being decided.
    pub question: Question,
}

/// A completed listener decision.
pub enum Reply<G> {
    /// The SYN response and its IPv4 options. `None` silently drops it.
    Syn {
        /// SYN-ACK or reset options.
        answer: SynAnswer,
        /// Header options and optional source-route destination.
        ipv4: Option<Ipv4Reply>,
    },
    /// The final ACK decision and the connection's segment options.
    Ack {
        /// Whether the listener accepts this handshake.
        answer: AckAnswer,
        /// Options installed only when the handshake is accepted.
        segments: Option<G>,
        /// Options recovered from a listener's SYN-cookie state.
        kept: Option<Kept>,
    },
}

impl<G> Reply<G> {
    /// Accepts a SYN with these TCP options and default IPv4 headers.
    pub fn syn(answer: SynAnswer) -> Self {
        Self::Syn {
            answer,
            ipv4: Some(Ipv4Reply::default()),
        }
    }

    /// Accepts a completed handshake with optional segment options.
    pub fn accept(segments: Option<G>) -> Self {
        Self::Ack {
            answer: AckAnswer::Accept,
            segments,
            kept: None,
        }
    }

    pub(super) fn plain(question: &Question) -> Self {
        match question {
            Question::Syn(_) => Self::syn(SynAnswer::Accept(Vec::new())),
            Question::Ack { .. } => Self::accept(None),
        }
    }

    fn erase(self) -> Reply<Box<dyn Segments>>
    where
        G: Segments + 'static,
    {
        match self {
            Self::Syn { answer, ipv4 } => Reply::Syn { answer, ipv4 },
            Self::Ack {
                answer,
                segments,
                kept,
            } => Reply::Ack {
                answer,
                segments: segments.map(|segments| Box::new(segments) as Box<dyn Segments>),
                kept,
            },
        }
    }
}

impl<G: Audit> Audit for Reply<G> {
    fn audit(&self, held: &mut Held) {
        if let Self::Ack { segments, .. } = self {
            segments.audit(held);
        }
    }
}

/// The listener's handshake policy. Its work runs under the requesting
/// connection's lifetime and deadline; only that handshake waits for it.
pub trait Answer: Send {
    /// Options installed on an accepted connection.
    type Segments: Segments;
    /// Work that resolves a decision. Immediate policies use [`AtOnce`].
    type Work: Audit + Send;

    /// Decides a SYN or final ACK, immediately or through typed world work.
    fn answer(&mut self, request: Request) -> Pick<Reply<Self::Segments>, Self::Work>;

    /// Refreshes a retained SYN-ACK's IPv4 options on retransmission.
    /// `None` preserves the original options and source-route hop.
    fn retransmit_ipv4_options(&mut self, _: &Handshake) -> Option<Vec<Ipv4Option>> {
        None
    }
}

/// Audited runtime work for one listener decision.
pub type RunAnswerWork = fictionet::RunPickStep<Reply<Box<dyn Segments>>>;

/// A runtime policy with typed work and erased segment options.
pub type DynAnswer = dyn Answer<Segments = Box<dyn Segments>, Work = RunAnswerWork>;

impl Answer for Box<DynAnswer> {
    type Segments = Box<dyn Segments>;
    type Work = RunAnswerWork;

    fn answer(&mut self, request: Request) -> Pick<Reply<Self::Segments>, Self::Work> {
        (**self).answer(request)
    }
    fn retransmit_ipv4_options(&mut self, handshake: &Handshake) -> Option<Vec<Ipv4Option>> {
        (**self).retransmit_ipv4_options(handshake)
    }
}

impl<F: FnMut(&Syn<'_>) -> SynAnswer + Send> Answer for F {
    type Segments = Box<dyn Segments>;
    type Work = AtOnce<Reply<Self::Segments>>;

    fn answer(&mut self, request: Request) -> Pick<Reply<Self::Segments>, Self::Work> {
        Pick::Now(match request.question {
            Question::Syn(offer) => Reply::syn(self(&offer.syn())),
            Question::Ack { .. } => Reply::accept(None),
        })
    }
}

struct Erased<A>(A);
struct EraseReply<W>(W);

impl<W: Audit> Audit for EraseReply<W> {
    fn audit(&self, held: &mut Held) {
        self.0.audit(held);
    }
}
impl<W, G> Step<fictionet::AsyncState, fictionet::RunProc> for EraseReply<W>
where
    W: Step<fictionet::AsyncState, fictionet::RunProc, Output = Reply<G>>,
    G: Segments + 'static,
{
    type Output = Reply<Box<dyn Segments>>;
    fn step(
        &mut self,
        env: &mut Env<'_, fictionet::AsyncState, fictionet::RunProc>,
    ) -> Poll<Self::Output> {
        self.0.step(env).map(Reply::erase)
    }
    fn cancel(self, env: &mut Env<'_, fictionet::AsyncState, fictionet::RunProc>) {
        self.0.cancel(env);
    }
}

impl<A: Answer> Answer for Erased<A>
where
    A::Segments: 'static,
    A::Work: Step<fictionet::AsyncState, fictionet::RunProc, Output = Reply<A::Segments>> + 'static,
{
    type Segments = Box<dyn Segments>;
    type Work = RunAnswerWork;
    fn answer(&mut self, request: Request) -> Pick<Reply<Self::Segments>, Self::Work> {
        match self.0.answer(request) {
            Pick::Now(reply) => Pick::Now(reply.erase()),
            Pick::Step(work) => Pick::Step(fictionet::RunPickStep::new(EraseReply(work))),
        }
    }
    fn retransmit_ipv4_options(&mut self, handshake: &Handshake) -> Option<Vec<Ipv4Option>> {
        self.0.retransmit_ipv4_options(handshake)
    }
}

/// Erases a runtime policy while preserving its typed work and audit.
pub fn boxed<A: Answer + 'static>(answer: A) -> Box<DynAnswer>
where
    A::Segments: 'static,
    A::Work: Step<fictionet::AsyncState, fictionet::RunProc, Output = Reply<A::Segments>> + 'static,
{
    Box::new(Erased(answer))
}
