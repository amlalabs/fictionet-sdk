//! One HTTP/1.1 client connection, with one upload and one response at a time.

mod request;

use alloc::string::String;
use alloc::vec::Vec;
use core::num::NonZeroUsize;
use fictionet_core::Time;
use fictionet_engine_http1::{Admission, Command, Event};
use fictionet_net::{OwnedNet, TcpStream};

use crate::connection::Connection;
use crate::writer::Writer;
use crate::{Body, Bytes, Error, Field, Limits, Origin, Outgoing, Shared};

/// A request number, unique within a client connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Id(u64);

/// What to schedule after a client turn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Progress {
    /// The budget ran out or a response item is available. Run again after pulling it.
    More,
    /// Waiting for network progress, time, or the application to pull a response item.
    Idle,
}

/// One part of a response. The terminal event is either `End` or `Failed`.
#[derive(Clone, Debug)]
pub enum Response {
    /// An informational response. The client handles the Continue signal itself.
    Interim {
        /// The submitted request.
        id: Id,
        /// Status from the wire.
        status: u16,
        /// End-to-end fields in wire order.
        fields: Vec<Field>,
    },
    /// The final response head.
    Head {
        /// The submitted request.
        id: Id,
        /// Status from the wire.
        status: u16,
        /// End-to-end fields in wire order.
        fields: Vec<Field>,
    },
    /// The next piece of the representation, without chunk framing.
    Content {
        /// The submitted request.
        id: Id,
        /// Owned range of the received content.
        bytes: Bytes,
    },
    /// The response is complete, including for responses without content.
    End {
        /// The submitted request.
        id: Id,
        /// Fields at the end of the body.
        trailers: Vec<Field>,
    },
    /// There was no complete response. The client never retries automatically.
    Failed {
        /// The submitted request.
        id: Id,
        /// Why the exchange ended.
        reason: Error,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Closing {
    Open,
    Draining,
    Sent,
    Aborted,
}

/// A persistent HTTP/1.1 connection to one origin.
///
/// Submit one request with [`take_above`](Self::take_above), alternate
/// [`drive`](Self::drive) with network polls, and pull response items with
/// [`give_above`](Self::give_above). An unread item eventually stops TCP input.
/// Drive through shutdown or use [`abort`](Self::abort) before dropping the client.
/// Pair a clone only with the matching copy of the network.
#[derive(Clone)]
pub struct Client<B: Body> {
    wire: Connection,
    authority: String,
    next: u64,
    active: Option<Id>,
    upload: Option<Writer<B>>,
    waiting: bool,
    response: Option<Response>,
    closing: Closing,
}

impl<B: Body> Client<B> {
    /// Use a TCP stream for cleartext HTTP/1.1. The origin supplies the Host
    /// field and target URI even when several names share the same address.
    /// Use a hostname, IPv4 address or bracketed IPv6 address without a port.
    ///
    /// # Errors
    /// Returns the stream if the origin or limits cannot be used.
    pub fn http1(
        now: Time,
        stream: TcpStream,
        origin: Origin<'_>,
        limits: Limits,
    ) -> Result<Self, (Error, TcpStream)> {
        let authority = match request::authority(origin) {
            Ok(name) => name,
            Err(error) => return Err((error, stream)),
        };
        let Some(wire) = Connection::new(now, stream.clone(), limits, false) else {
            return Err((Error::Invalid, stream));
        };
        Ok(Self {
            wire,
            authority,
            next: 0,
            active: None,
            upload: None,
            waiting: false,
            response: None,
            closing: Closing::Open,
        })
    }

    /// Whether the client has space to start a request now.
    #[must_use]
    pub fn room_above(&self) -> bool {
        self.closing == Closing::Open
            && self.active.is_none()
            && self.upload.is_none()
            && self.response.is_none()
            && !self.wire.closed()
            && !self.wire.engine.holds_up()
            && matches!(self.wire.engine.admits(), Admission::Ready)
            && self.next < u64::MAX
    }

    /// Submit an origin-form request or `OPTIONS *`. The client writes Host
    /// and framing fields. A body of unknown length uses chunked framing.
    /// Set `Expect: 100-continue` to delay the producer until the peer's
    /// Continue response or the configured deadline.
    ///
    /// # Errors
    /// Returns the entire request on refusal. Retry `Busy` after making room.
    /// A head rejected at intake never starts the body producer.
    pub fn take_above(
        &mut self,
        now: Time,
        request: Outgoing<B>,
    ) -> Result<Id, (Error, Outgoing<B>)> {
        if self.closing != Closing::Open || self.wire.closed() || !self.wire.engine.live() {
            return Err((Error::Closed, request));
        }
        if self.next == u64::MAX {
            return Err((Error::Limit, request));
        }
        if !self.room_above() {
            return Err((Error::Busy, request));
        }
        let (command, kind, wait) =
            match request::prepare(&self.authority, &request, self.wire.limits.max_body) {
                Ok(parts) => parts,
                Err(error) => return Err((error, request)),
            };
        if let Err(error) = self.wire.send(now, command) {
            return Err((error, request));
        }
        let id = Id(self.next);
        self.next += 1;
        self.active = Some(id);
        self.waiting = wait;
        let writer = Writer::new(request.body, kind);
        self.upload = (!writer.done()).then_some(writer);
        Ok(id)
    }

    /// Take one response item, freeing space for the next.
    pub const fn give_above(&mut self) -> Option<Response> {
        self.response.take()
    }

    /// When to drive without new input, on the microsecond clock used at construction.
    #[must_use]
    pub const fn wake(&self) -> Option<Time> {
        if self.is_closed() {
            None
        } else {
            self.wire.engine.wake()
        }
    }

    /// Stop admitting requests and close the write side after this exchange.
    /// Keep driving to finish the TCP shutdown.
    pub fn close(&mut self, now: Time) {
        if self.closing == Closing::Open {
            self.closing = Closing::Draining;
            self.send_close(now);
        }
    }

    /// Whether the TCP handle has been released.
    #[must_use]
    pub const fn is_closed(&self) -> bool {
        self.wire.closed()
    }

    /// Abort TCP immediately. Replace an unread partial response with its failure.
    pub fn abort(&mut self, net: &mut OwnedNet) {
        self.cancel(net, Error::Closed);
    }

    fn cancel(&mut self, net: &mut OwnedNet, reason: Error) {
        self.fail(reason);
        self.closing = Closing::Aborted;
        self.wire.abort(net);
    }

    fn send_close(&mut self, now: Time) -> bool {
        if self.closing == Closing::Draining
            && self.active.is_none()
            && self.upload.is_none()
            && !self.wire.closed()
            && !self.wire.engine.holds_up()
            && matches!(self.wire.engine.admits(), Admission::Ready)
            && self.wire.send(now, Command::Close).is_ok()
        {
            self.closing = Closing::Sent;
            true
        } else {
            false
        }
    }

    fn fail(&mut self, reason: Error) {
        self.upload = None;
        if let Some(id) = self.active.take() {
            self.response = Some(Response::Failed { id, reason });
        }
    }

    fn receive(&mut self, event: Event<Shared>) -> Result<(), Error> {
        match event {
            Event::BodyMayProceed { .. } => self.waiting = false,
            Event::StoppedBody { .. } => self.upload = None,
            Event::Interim { status, .. } | Event::ResponseHead { status, .. } => {
                let id = self.active.ok_or(Error::Protocol)?;
                if self.wire.engine.response().codings != 0 {
                    return Err(Error::Protocol);
                }
                let fields = self.wire.fields();
                self.response = Some(if matches!(event, Event::Interim { .. }) {
                    Response::Interim { id, status, fields }
                } else {
                    Response::Head { id, status, fields }
                });
            }
            Event::Content { bytes, .. } => {
                let id = self.active.ok_or(Error::Protocol)?;
                self.response = Some(Response::Content { id, bytes });
            }
            Event::EndMessage { trailers, .. } => {
                let id = self.active.take().ok_or(Error::Protocol)?;
                let trailers = if trailers == 0 {
                    Vec::new()
                } else {
                    self.wire.fields()
                };
                self.response = Some(Response::End { id, trailers });
            }
            Event::Error { .. } => self.fail(Error::Protocol),
            Event::Closed | Event::Recovery { .. } => self.fail(Error::Closed),
            // Retrying could repeat a mutation. Return the actual 417 response.
            Event::RepeatWithoutExpect { .. } => {}
            Event::HandedOff { .. }
            | Event::RequestHead { .. }
            | Event::RequestRejected { .. }
            | Event::Refused { .. } => return Err(Error::Protocol),
        }
        Ok(())
    }

    fn step(&mut self, now: Time, net: &mut OwnedNet) -> Result<bool, Error> {
        if self.closing == Closing::Aborted {
            return Ok(false);
        }
        if self.response.is_none()
            && let Some(event) = self.wire.event()
        {
            // Peer faults belong to the exchange. Only local failures escape drive.
            if let Err(reason) = self.receive(event) {
                self.cancel(net, reason);
            }
            return Ok(true);
        }
        if self.wire.closed() {
            if self.response.is_none() && self.active.is_some() {
                self.fail(Error::Transport);
                return Ok(true);
            }
            return Ok(false);
        }
        let moved = self.wire.drive(now, net);
        if self.wire.engine.holds_up() || self.wire.closed() {
            return Ok(moved || self.response.is_none());
        }
        if !self.waiting
            && let Some(writer) = &mut self.upload
            && matches!(self.wire.engine.admits(), Admission::Ready)
        {
            let wrote = writer.drive(now, &mut self.wire)?;
            if writer.done() {
                self.upload = None;
            }
            return Ok(moved || wrote);
        }
        Ok(self.send_close(now) || moved)
    }

    /// Advance TCP and HTTP by at most `budget` turns without polling the network.
    /// Inspect [`give_above`](Self::give_above) after each call.
    ///
    /// # Errors
    /// A local write failure aborts the connection. An unfinished request gets
    /// a terminal failure, including on a transport loss.
    pub fn drive(
        &mut self,
        now: Time,
        net: &mut OwnedNet,
        budget: NonZeroUsize,
    ) -> Result<Progress, Error> {
        for _ in 0..budget.get() {
            let was_empty = self.response.is_none();
            match self.step(now, net) {
                Ok(false) => return Ok(Progress::Idle),
                Ok(true) if was_empty && self.response.is_some() => break,
                Ok(true) => {}
                Err(reason) => {
                    self.cancel(net, reason);
                    return Err(reason);
                }
            }
        }
        Ok(Progress::More)
    }
}
