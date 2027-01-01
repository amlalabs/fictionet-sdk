use super::{Ready, incoming::Incoming, response};
use crate::{
    Body, Bytes, Error, Field, Limits, Reply, Site, channel::Channel, connection::Connection,
    writer::Writer,
};
use alloc::vec::Vec;
use fictionet_core::{Endpoint, Time};
use fictionet_engine_http1::{Command, Event};
use fictionet_net::{OwnedNet, TcpStream};

#[derive(Clone)]
pub(super) struct Row<U, B, T> {
    channel: T,
    pub(super) wire: Connection,
    peer: Endpoint,
    head: Option<Incoming>,
    upload: Option<U>,
    piece: Option<Bytes>,
    trailers: Vec<Field>,
    phase: Phase,
    reply: Option<Reply<B>>,
    writer: Option<Writer<B>>,
}

#[derive(Clone, Copy)]
enum Phase {
    Reading,
    Complete(u64),
    Dispatch(u64),
    Reply,
    Reject(u16),
    Closing,
}
pub(super) enum State {
    Moved,
    Wait,
    Ready,
    Done,
}

impl<U, B: Body, T: Channel> Row<U, B, T> {
    pub(super) fn new(
        now: Time,
        stream: TcpStream,
        limits: Limits,
        peer: Endpoint,
        config: &T::Config,
    ) -> Option<Self> {
        Some(Self {
            channel: T::new(config)?,
            wire: Connection::new(now, stream, limits, true)?,
            peer,
            head: None,
            upload: None,
            piece: None,
            trailers: Vec::new(),
            phase: Phase::Reading,
            reply: None,
            writer: None,
        })
    }

    pub(super) fn ready<S: Site<Upload = U, Body = B>>(&mut self) -> Option<Ready<'_, S>> {
        Some(Ready {
            request: self.head.as_ref()?.view(self.peer),
            trailers: &self.trailers,
            upload: &mut self.upload,
            slot: &mut self.reply,
        })
    }

    pub(super) fn step<S: Site<Upload = U, Body = B>>(
        &mut self,
        now: Time,
        net: &mut OwnedNet,
        site: &S,
    ) -> Result<State, Error> {
        if self.wire.closed() {
            return Ok(State::Done);
        }
        // A previously lent Ready may have been dropped. Check the
        // transport again before handing the site any work to commit.
        if (self.piece.is_some() || matches!(self.phase, Phase::Dispatch(_)))
            && !net
                .tcp(&self.wire.stream)
                .status()
                .is_ok_and(|s| s.is_active)
        {
            self.wire.abort(net);
            return Ok(State::Done);
        }
        if let Phase::Dispatch(_) = self.phase
            && self.reply.is_none()
        {
            return Ok(State::Ready);
        }
        if self.piece.is_some() {
            if self.accept_piece(site)? {
                return Ok(State::Moved);
            }
            // Zero also means internal work is ready. Only the engine
            // can decide whether a deadline actually closes the exchange.
            let progress = self.wire.pump(now, net, &mut self.channel, false);
            if !self.wire.engine.live() {
                self.cancel();
            }
            return Ok(if progress { State::Moved } else { State::Wait });
        }
        if self.wire.engine.room_above() && self.outgoing(now)? {
            return Ok(State::Moved);
        }
        if self.writer.is_none()
            && matches!(self.phase, Phase::Reading | Phase::Closing)
            && let Some(event) = self.wire.event()
        {
            self.incoming(event, site)?;
            return Ok(State::Moved);
        }
        let read = matches!(self.phase, Phase::Reading | Phase::Closing) && self.writer.is_none();
        if self.wire.pump(now, net, &mut self.channel, read) {
            Ok(State::Moved)
        } else {
            Ok(State::Wait)
        }
    }

    fn outgoing(&mut self, now: Time) -> Result<bool, Error> {
        if let Some(writer) = &mut self.writer {
            let moved = writer.drive(now, &mut self.wire)?;
            if writer.done() {
                self.writer = None;
            }
            return Ok(moved);
        }
        match self.phase {
            Phase::Reading | Phase::Closing => return Ok(false),
            Phase::Complete(number) => {
                self.wire.send(now, Command::Process(number))?;
                self.phase = Phase::Dispatch(number);
            }
            Phase::Dispatch(number) => {
                self.wire.send(now, Command::Processed(number))?;
                self.phase = Phase::Reply;
            }
            Phase::Reply | Phase::Reject(_) => {
                let is_head = self
                    .head
                    .take()
                    .is_some_and(|h| h.view(self.peer).method == "HEAD");
                if let Phase::Reject(status) = self.phase {
                    response::reject(&mut self.wire, now, is_head, status)?;
                } else {
                    let reply = self.reply.take().ok_or(Error::Protocol)?;
                    let writer = response::send(&mut self.wire, now, is_head, reply)?;
                    if !writer.done() {
                        self.writer = Some(writer);
                    }
                }
                self.trailers.clear();
                self.phase = Phase::Reading;
            }
        }
        Ok(true)
    }

    fn incoming<S: Site<Upload = U, Body = B>>(
        &mut self,
        event: Event<crate::Shared>,
        site: &S,
    ) -> Result<(), Error> {
        match event {
            Event::RequestHead { .. } => {
                let head = match Incoming::read(&self.wire, &self.channel) {
                    Ok(head) => head,
                    Err(status) => {
                        self.phase = Phase::Reject(status);
                        return Ok(());
                    }
                };
                match site.begin(head.view(self.peer)) {
                    Ok(upload) => self.upload = Some(upload),
                    Err(reply) => self.reject(reply),
                }
                self.head = Some(head);
            }
            Event::Content { bytes, .. } if self.upload.is_some() => self.piece = Some(bytes),
            Event::EndMessage { number, trailers } if self.upload.is_some() => {
                if trailers > 0 {
                    self.trailers = self.wire.fields();
                }
                self.phase = Phase::Complete(number);
            }
            Event::RequestRejected { .. } | Event::Error { .. } | Event::Closed => self.cancel(),
            Event::Refused { .. } => return Err(Error::Invalid),
            _ => {}
        }
        Ok(())
    }

    fn accept_piece<S: Site<Upload = U, Body = B>>(&mut self, site: &S) -> Result<bool, Error> {
        let piece = self.piece.as_ref().ok_or(Error::Protocol)?;
        let upload = self.upload.as_mut().ok_or(Error::Protocol)?;
        match site.receive(upload, piece.bytes()) {
            Ok(0) => return Ok(false),
            Ok(n) if n <= piece.len() => {
                self.piece = (n < piece.len()).then(|| piece.part(n, piece.len()));
            }
            Ok(_) => return Err(Error::Body),
            Err(reply) => self.reject(reply),
        }
        Ok(true)
    }
    fn reject(&mut self, reply: Reply<B>) {
        self.upload = None;
        self.piece = None;
        self.reply = Some(reply);
        self.phase = Phase::Reply;
    }
    fn cancel(&mut self) {
        self.upload = None;
        self.piece = None;
        self.head = None;
        self.phase = Phase::Closing;
    }
}
