//! Handler policy on one typed SSH channel.

use super::channel::{ChannelCommand, ChannelEvent, ChannelPort, Opening};
use super::{
    Chunk, ConnInfo, ConnectionControl, Context, Handler, OUTPUT_LIMIT, Output, Program, Pty,
    Session, SessionEvent, SessionRequest, TransportError, wire,
};
use crate::stdlib::layer::{
    Admit, Budget, Charge, ChargedVec, Env, Layer, Owned, StreamCommand, StreamEvent, Top,
};
use core::convert::Infallible;
use fictionet_buf::Audit;
use std::sync::Arc;

/// The next message in an application's exit sequence.
#[derive(Audit, Clone, Copy)]
enum Exit {
    Status(u32),
    Eof,
    Close,
}

/// Adapts the synchronous session policy to one channel. Configuration and
/// callback-owned memory remain application allocations; retained session bytes
/// reported by `Session::held` are charged after each callback. Draining and
/// disconnection the session asks for go to the connection's control, so they
/// never wait behind this channel's output.
#[derive(Audit)]
pub struct SessionLayer<H: Handler> {
    #[audit(skip)]
    handler: Arc<H>,
    control: ConnectionControl,
    #[audit(skip)]
    connection: Arc<ConnInfo>,
    opening: Owned<Opening>,
    #[audit(skip)]
    session: Option<H::Session>,
    pty: Option<Pty>,
    environment: ChargedVec<(Vec<u8>, Vec<u8>)>,
    output: Output,
    pending: Option<ChannelCommand>,
    started: bool,
    draining: bool,
    eof: bool,
    closed: bool,
    exit: Option<Exit>,
    now: crate::time::Instant,
    state: Charge,
}
impl<H: Handler> SessionLayer<H> {
    /// One application instance, made by `Children` from the authenticated opening.
    pub fn new(
        handler: Arc<H>,
        connection: Arc<ConnInfo>,
        control: ConnectionControl,
        opening: Owned<Opening>,
        budget: &Budget,
    ) -> Self {
        Self {
            handler,
            control,
            connection,
            opening,
            session: None,
            pty: None,
            environment: ChargedVec::new(budget, 32),
            output: Output::with_budget(budget.clone()),
            pending: None,
            started: false,
            draining: false,
            eof: false,
            closed: false,
            exit: None,
            now: crate::time::Instant::ZERO,
            state: Charge::nothing(budget),
        }
    }
    /// Pass the shutdown a callback asked for to the connection.
    fn shutdown(&mut self) {
        if self.output.disconnect {
            self.control.disconnect();
        } else if self.output.hangup && !self.draining {
            self.draining = true;
            self.control.drain();
        }
    }
    fn account(&mut self) -> Result<(), TransportError> {
        let bytes = self.session.as_ref().map_or(0, Session::held)
            + self.pty.as_ref().map_or(0, |pty| {
                pty.terminal.capacity() + pty.modes.capacity() * size_of::<wire::TerminalMode>()
            })
            + self
                .environment
                .iter()
                .map(|(name, value)| name.capacity() + value.capacity())
                .sum::<usize>();
        if bytes <= self.state.bytes() {
            self.state.shrink_to(bytes);
            Ok(())
        } else if self.state.grow_to(bytes) {
            Ok(())
        } else {
            Err(TransportError::State)
        }
    }
    fn request(&mut self, request: wire::SessionRequest, want_reply: bool) {
        let context = Context {
            connection: &self.connection,
            now: self.now,
        };
        if !matches!(self.opening.kind, wire::OpenKind::Session) {
            if want_reply {
                self.pending = Some(ChannelCommand::Reply(false));
            }
            return;
        }
        let accepted = match request {
            wire::SessionRequest::Pty { .. } if self.session.is_none() && self.pty.is_none() => {
                let accepted = self
                    .handler
                    .configure(&context, self.opening.channel, &request);
                if accepted {
                    let wire::SessionRequest::Pty {
                        terminal,
                        dimensions,
                        modes,
                    } = request
                    else {
                        unreachable!()
                    };
                    self.pty = Some(Pty {
                        terminal,
                        columns: dimensions.columns,
                        rows: dimensions.rows,
                        pixel_width: dimensions.pixel_width,
                        pixel_height: dimensions.pixel_height,
                        modes,
                    });
                }
                accepted
            }
            wire::SessionRequest::Env {
                ref name,
                ref value,
            } if self.session.is_none() && self.environment.len() < 32 => {
                let held: usize = self
                    .environment
                    .iter()
                    .map(|(n, v)| n.len() + v.len())
                    .sum();
                let accepted = held + name.len() + value.len() <= 8192
                    && self.environment.reserve(1)
                    && self
                        .handler
                        .configure(&context, self.opening.channel, &request);
                if accepted {
                    let wire::SessionRequest::Env { name, value } = request else {
                        unreachable!()
                    };
                    self.environment
                        .push((name, value))
                        .expect("the environment place was reserved");
                }
                accepted
            }
            wire::SessionRequest::Shell
            | wire::SessionRequest::Exec(_)
            | wire::SessionRequest::Subsystem(_)
                if self.session.is_none() =>
            {
                let program = match request {
                    wire::SessionRequest::Shell => Program::Shell,
                    wire::SessionRequest::Exec(c) => Program::Exec(c),
                    wire::SessionRequest::Subsystem(n) => Program::Subsystem(n),
                    _ => unreachable!(),
                };
                let request = SessionRequest {
                    user: &self.opening.user,
                    channel: self.opening.channel,
                    program,
                    pty: self.pty.as_ref(),
                    environment: &self.environment,
                };
                self.session = self.handler.open(&context, &request, &mut self.output);
                if let Some(session) = &mut self.session {
                    if self.eof {
                        session.event(&context, &SessionEvent::Eof, &mut self.output);
                    }
                } else {
                    self.output.clear();
                }
                self.session.is_some()
            }
            wire::SessionRequest::WindowChange(dimensions) if self.pty.is_some() => {
                if let Some(pty) = &mut self.pty {
                    pty.columns = dimensions.columns;
                    pty.rows = dimensions.rows;
                    pty.pixel_width = dimensions.pixel_width;
                    pty.pixel_height = dimensions.pixel_height;
                }
                if let Some(session) = &mut self.session {
                    session.event(
                        &context,
                        &SessionEvent::WindowChange {
                            columns: dimensions.columns,
                            rows: dimensions.rows,
                            pixel_width: dimensions.pixel_width,
                            pixel_height: dimensions.pixel_height,
                        },
                        &mut self.output,
                    );
                }
                true
            }
            wire::SessionRequest::Signal(signal) if self.session.is_some() => {
                self.session.as_mut().unwrap().event(
                    &context,
                    &SessionEvent::Signal(signal),
                    &mut self.output,
                );
                true
            }
            _ => false,
        };

        if want_reply {
            self.pending = Some(ChannelCommand::Reply(accepted));
        }
    }
}
impl<H: Handler> Layer for SessionLayer<H> {
    type Lower = ChannelPort;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = TransportError;
    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, TransportError> {
        self.now = env.now();
        if self.started {
            return Ok(false);
        }
        self.account()?;
        self.started = true;
        let accepted = match &self.opening.kind {
            wire::OpenKind::Session => true,
            wire::OpenKind::DirectTcpIp(endpoint) => {
                let context = Context {
                    connection: &self.connection,
                    now: self.now,
                };
                self.session = self.handler.direct_tcpip(
                    &context,
                    self.opening.channel,
                    endpoint,
                    &mut self.output,
                );
                self.session.is_some()
            }
            _ => false,
        };
        // The channel is accepted or refused: the answer is output.
        self.pending = Some(ChannelCommand::Accept(accepted));
        env.made_output();
        self.shutdown();
        self.account()?;
        Ok(true)
    }
    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: ChannelEvent,
    ) -> Result<Admit<ChannelEvent>, TransportError> {
        self.now = env.now();
        if matches!(event, ChannelEvent::Stream(StreamEvent::Written(_))) {
            return Ok(Admit::Taken);
        }
        if matches!(event, ChannelEvent::Stream(StreamEvent::Reset)) {
            if !self.closed {
                self.closed = true;
                if let Some(session) = &mut self.session {
                    session.event(
                        &Context {
                            connection: &self.connection,
                            now: self.now,
                        },
                        &SessionEvent::Closed,
                        &mut self.output,
                    );
                }
            }
            return Ok(Admit::Taken);
        }
        if self.closed || self.draining || self.output.hangup || self.output.disconnect {
            return Ok(Admit::Closed(event));
        }
        if self.pending.is_some() || self.output.bytes > OUTPUT_LIMIT - super::PACKET as usize {
            return Ok(Admit::Blocked(event));
        }
        self.account()?;
        match event {
            ChannelEvent::Stream(StreamEvent::Data(data)) => {
                let session = self.session.as_mut().ok_or(TransportError::State)?;
                session.input(
                    &Context {
                        connection: &self.connection,
                        now: self.now,
                    },
                    &data,
                    &mut self.output,
                );
            }
            ChannelEvent::Stream(StreamEvent::Ended) => {
                self.eof = true;
                if let Some(session) = &mut self.session {
                    session.event(
                        &Context {
                            connection: &self.connection,
                            now: self.now,
                        },
                        &SessionEvent::Eof,
                        &mut self.output,
                    );
                }
            }
            ChannelEvent::Request {
                want_reply,
                request,
            } => {
                let (request, mut charge) = request.into_parts();
                if !charge.transfer(env.budget()) {
                    return Ok(Admit::Blocked(ChannelEvent::Request {
                        want_reply,
                        request: Owned::new(request, charge),
                    }));
                }
                self.state
                    .absorb(charge)
                    .expect("the request was admitted to the session budget");
                self.request(request, want_reply);
            }
            ChannelEvent::Extended { kind, data } => {
                if let Some(session) = &mut self.session {
                    session.extended(
                        &Context {
                            connection: &self.connection,
                            now: self.now,
                        },
                        kind,
                        &data,
                        &mut self.output,
                    );
                }
            }
            ChannelEvent::Reply(accepted) => {
                if let Some(session) = &mut self.session {
                    session.reply(
                        &Context {
                            connection: &self.connection,
                            now: self.now,
                        },
                        accepted,
                        &mut self.output,
                    );
                }
            }
            ChannelEvent::Stream(StreamEvent::Written(_) | StreamEvent::Reset) => unreachable!(),
        }
        self.shutdown();
        self.account()?;
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, TransportError> {
        match command {}
    }
    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
    fn take_command(&mut self, _env: &mut Env<'_, Self::Report>) -> Option<ChannelCommand> {
        // The connection is disconnecting; nothing more goes on this channel.
        if self.output.disconnect {
            return None;
        }
        if let Some(command) = self.pending.take() {
            return Some(command);
        }
        if let Some(exit) = self.exit {
            return Some(match exit {
                Exit::Status(status) => {
                    let charge = self.output.budget.charge(0)?;
                    self.exit = Some(Exit::Eof);
                    ChannelCommand::Request {
                        want_reply: false,
                        request: Owned::new(wire::SessionRequest::ExitStatus(status), charge),
                    }
                }
                Exit::Eof => {
                    self.exit = Some(Exit::Close);
                    ChannelCommand::Stream(StreamCommand::End)
                }
                Exit::Close => {
                    self.exit = None;
                    ChannelCommand::Close
                }
            });
        }
        match self.output.chunks.pop_front() {
            Some(Chunk::Data { stderr, data, .. }) => {
                self.output.bytes -= data.len();
                Some(if stderr {
                    ChannelCommand::Extended { kind: 1, data }
                } else {
                    ChannelCommand::Stream(StreamCommand::Write(data))
                })
            }
            Some(Chunk::Exit(status)) => {
                self.exit = Some(if matches!(self.opening.kind, wire::OpenKind::Session) {
                    Exit::Status(status)
                } else {
                    Exit::Eof
                });
                self.take_command(_env)
            }
            None if self.output.hangup => {
                self.output.hangup = false;
                Some(ChannelCommand::Hangup)
            }
            None => None,
        }
    }
}
impl<H: Handler> Drop for SessionLayer<H> {
    fn drop(&mut self) {
        if !self.closed
            && let Some(session) = &mut self.session
        {
            session.event(
                &Context {
                    connection: &self.connection,
                    now: self.now,
                },
                &SessionEvent::Closed,
                &mut self.output,
            );
        }
    }
}
