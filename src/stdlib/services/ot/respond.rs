//! The layer every request-and-reply server here shares.

use core::convert::Infallible;

use fictionet::stdlib::codec::{Decode, Fail};
use fictionet::stdlib::layer::{
    Admit, BoundedDecode, BoundedWire, Decoded, Env, Framing, Layer, MessageCommand, MessageEvent,
    Owned, Top,
};
use fictionet_buf::Audit;

/// What a server does with each request: the protocol's half of a
/// [`Responder`].
pub trait Answer: Send + 'static {
    /// Cuts requests out of the connection's bytes.
    type Decoder: BoundedDecode<Error: Clone>;
    /// What the server writes back.
    type Reply: BoundedWire + Send;

    /// The most bytes one call of [`answer`](Self::answer) or
    /// [`failed`](Self::failed) holds at any moment, the reply it returns
    /// included. The responder charges it to the connection's budget
    /// before the call.
    fn most_held(&self) -> usize;

    /// The bytes `reply` holds. Once a call returns, the responder keeps
    /// only this much of its charge, until the reply is written.
    fn held(reply: &Self::Reply) -> usize;

    /// Answers one request.
    fn answer(&mut self, request: <Self::Decoder as Decode>::Item) -> Outcome<Self::Reply>;

    /// Answers a framing failure, after which no request can be read: the
    /// connection ends after the reply, if there is one. By default there
    /// is none.
    fn failed(&mut self, failure: &Fail<<Self::Decoder as Decode>::Error>) -> Outcome<Self::Reply> {
        let _ = failure;
        Outcome::End
    }
}

/// What becomes of one request.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome<R> {
    /// Send the reply and read the next request.
    Reply(R),
    /// Send the reply, then end the connection's direction.
    Last(R),
    /// Send nothing and read the next request.
    Silent,
    /// Send nothing and end the connection's direction.
    End,
}

/// A server on a framed byte stream: each request goes to its [`Answer`]
/// in order, and each reply is written before the next request is read.
///
/// Before each call it charges [`Answer::most_held`] to the connection's
/// budget; with no room, the request waits, and nothing is allocated for
/// it. After the call it keeps the reply's share of the charge until the
/// frame layer takes the reply. The peer ending its direction ends the
/// server's once its replies are written.
#[derive(Audit)]
pub struct Responder<A: Answer> {
    #[audit(skip)]
    answer: A,
    reply: Option<Owned<A::Reply>>,
    /// No more requests are read.
    over: bool,
    end_sent: bool,
}

impl<A: Answer> Responder<A> {
    /// A server that answers with `answer`.
    pub fn new(answer: A) -> Responder<A> {
        Responder {
            answer,
            reply: None,
            over: false,
            end_sent: false,
        }
    }

    /// The protocol's half.
    pub fn answer(&self) -> &A {
        &self.answer
    }

    /// The protocol's half, to change.
    pub fn answer_mut(&mut self) -> &mut A {
        &mut self.answer
    }
}

impl<A: Answer> Layer for Responder<A> {
    type Lower = Framing<A::Decoder, A::Reply>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: MessageEvent<Decoded<A::Decoder>>,
    ) -> Result<Admit<MessageEvent<Decoded<A::Decoder>>>, Infallible> {
        if self.over {
            return Ok(Admit::Closed(event));
        }
        let decoded = match event {
            MessageEvent::Message(decoded) => decoded,
            MessageEvent::Ended => {
                self.over = true;
                return Ok(Admit::Taken);
            }
        };
        if self.reply.is_some() {
            return Ok(Admit::Blocked(MessageEvent::Message(decoded)));
        }
        let Some(mut charge) = env.budget().charge(self.answer.most_held()) else {
            return Ok(Admit::Blocked(MessageEvent::Message(decoded)));
        };
        let outcome = match decoded {
            Ok(request) => {
                let (request, request_charge) = request.into_parts();
                let outcome = self.answer.answer(request);
                drop(request_charge);
                outcome
            }
            Err(failure) => match self.answer.failed(&failure) {
                Outcome::Reply(reply) | Outcome::Last(reply) => Outcome::Last(reply),
                Outcome::Silent | Outcome::End => Outcome::End,
            },
        };
        let (reply, last) = match outcome {
            Outcome::Reply(reply) => (Some(reply), false),
            Outcome::Last(reply) => (Some(reply), true),
            Outcome::Silent => (None, false),
            Outcome::End => (None, true),
        };
        if let Some(reply) = reply {
            charge.shrink_to(A::held(&reply));
            self.reply = Some(Owned::new(reply, charge));
        }
        self.over |= last;
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report>,
    ) -> Option<MessageCommand<Owned<A::Reply>>> {
        if let Some(reply) = self.reply.take() {
            return Some(MessageCommand::Send(reply));
        }
        if self.over && !self.end_sent {
            self.end_sent = true;
            return Some(MessageCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}
