//! The user's calls (`rfc/sockets`, the `Step` rules on `call`).

use fictionet_core::pool::{Id, Pool};

use crate::{
    Binding, CallError, Command, Endpoint, Event, Record, Sockets, ToTransport, UdpCall, Writing,
    after_command, byte_stream, streams,
};

impl<R, E, P, F, B, Q, U, X> Sockets<R, E, P, F, B, Q, U, X>
where
    R: Pool<Record<E, P>, Handle = Id>,
    E: Endpoint + Copy,
    P: Copy,
{
    /// Carries out one call of the user.
    pub(crate) fn call(&mut self, command: Command<E, F, B, Q, U>) {
        match command {
            Command::Bind {
                endpoint,
                backlog,
                receive,
                send,
            } => self.bind(endpoint, backlog, receive, send),
            Command::Listen {
                binding,
                receive,
                send,
            } => self.listen(binding, receive, send),
            Command::Accept { binding } => self.accept(binding),
            Command::Unbind { binding } => self.unbind(binding),
            Command::Open {
                endpoint,
                receive,
                send,
            } => self.open(endpoint, receive, send),
            Command::Stream {
                connection,
                command,
            } => self.stream(connection, command),
            Command::UdpBind { request } => self.udp_bind(request),
            Command::Udp { port, call } => self.udp(port, call),
            Command::UdpClose { port } => self.udp_close(port),
        }
    }

    /// `bind`: a binding and its first LISTEN record, or "error:
    /// insufficient resources" when the backlog is zero or the pool has no
    /// room for both (`Step.bindOk`, `Step.bindFull`).
    fn bind(&mut self, endpoint: E, backlog: u32, receive: F, send: F) {
        let taken = if backlog == 0 {
            None
        } else {
            self.take_binding(endpoint, backlog)
        };
        let Some((binding, slot)) = taken else {
            let refused = Command::Bind {
                endpoint,
                backlog,
                receive,
                send,
            };
            self.refuse(refused, CallError::InsufficientResources);
            return;
        };
        self.say(Event::Bound { binding });
        self.tell(ToTransport::Tcp(streams::Command::Listen {
            slot,
            endpoint,
            receive,
            send,
        }));
    }

    /// Takes a binding and its first LISTEN record from the pool, or
    /// nothing when it has no room for both.
    fn take_binding(&mut self, endpoint: E, backlog: u32) -> Option<(Id, Id)> {
        let made = Binding {
            endpoint,
            backlog,
            records: 1,
            accepts: 0,
            listening: None,
            waiting: None,
            newest: None,
        };
        let Ok(binding) = self.records.take(Record::Binding(made)) else {
            return None;
        };
        let record = Record::Listening {
            binding,
            next: None,
        };
        let Ok(slot) = self.records.take(record) else {
            let _ = self.records.give(binding);
            return None;
        };
        if let Some(Record::Binding(made)) = self.records.get_mut(&binding) {
            made.listening = Some(slot);
        }
        Some((binding, slot))
    }

    /// `listen`: one more LISTEN record of a binding below its backlog
    /// (`Step.listenOk`, `Step.listenFull`, `Step.listenGone`).
    fn listen(&mut self, binding: Id, receive: F, send: F) {
        if self.binding_mut(binding).is_none() {
            let refused = Command::Listen {
                binding,
                receive,
                send,
            };
            self.refuse(refused, CallError::ConnectionDoesNotExist);
            return;
        }
        let room = self.listen_room(binding);
        let Some((endpoint, first)) = room else {
            let refused = Command::Listen {
                binding,
                receive,
                send,
            };
            self.refuse(refused, CallError::InsufficientResources);
            return;
        };
        let record = Record::Listening {
            binding,
            next: first,
        };
        let Ok(slot) = self.records.take(record) else {
            let refused = Command::Listen {
                binding,
                receive,
                send,
            };
            self.refuse(refused, CallError::InsufficientResources);
            return;
        };
        if let Some(found) = self.binding_mut(binding) {
            found.listening = Some(slot);
            found.records += 1;
        }
        self.tell(ToTransport::Tcp(streams::Command::Listen {
            slot,
            endpoint,
            receive,
            send,
        }));
    }

    /// The endpoint and first LISTEN record of `binding`, when it holds
    /// fewer records than its backlog.
    fn listen_room(&self, binding: Id) -> Option<(E, Option<Id>)> {
        match self.records.get(&binding) {
            Some(Record::Binding(found)) => {
                if found.records < found.backlog {
                    Some((found.endpoint, found.listening))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// `accept`: the oldest waiting connection is the user's now, or the
    /// call waits for one (`Step.acceptNow`, `Step.acceptLater`).
    fn accept(&mut self, binding: Id) {
        if self.binding_mut(binding).is_none() {
            self.refuse(
                Command::Accept { binding },
                CallError::ConnectionDoesNotExist,
            );
            return;
        }
        let Some(connection) = self.pop_waiting(binding) else {
            if let Some(found) = self.binding_mut(binding) {
                found.accepts += 1;
            }
            return;
        };
        if let Some(found) = self.binding_mut(binding) {
            found.records -= 1;
        }
        let peer = match self.records.get_mut(&connection) {
            Some(record) => {
                let was = core::mem::replace(
                    record,
                    Record::Connection {
                        writing: Writing::Open,
                    },
                );
                match was {
                    Record::Waiting { peer, .. } => Some(peer),
                    _ => None,
                }
            }
            None => None,
        };
        if let Some(peer) = peer {
            self.say(Event::Accepted {
                binding,
                connection,
                peer,
            });
        }
    }

    /// `unbind`: the binding's queued accepts are refused and its records
    /// closed, over this and the next steps (`Step.unbindOk`).
    fn unbind(&mut self, binding: Id) {
        if self.binding_mut(binding).is_none() {
            self.refuse(
                Command::Unbind { binding },
                CallError::ConnectionDoesNotExist,
            );
            return;
        }
        self.unbinding = Some(binding);
    }

    /// An active `open` (`Step.openOk`, `Step.openUnspecified`,
    /// `Step.openFull`).
    fn open(&mut self, endpoint: E, receive: F, send: F) {
        if !endpoint.remote_specified() {
            let refused = Command::Open {
                endpoint,
                receive,
                send,
            };
            self.refuse(refused, CallError::RemoteSocketUnspecified);
            return;
        }
        let record = Record::Connection {
            writing: Writing::Open,
        };
        let Ok(slot) = self.records.take(record) else {
            let refused = Command::Open {
                endpoint,
                receive,
                send,
            };
            self.refuse(refused, CallError::InsufficientResources);
            return;
        };
        self.say(Event::Opening { connection: slot });
        self.tell(ToTransport::Tcp(streams::Command::Open {
            slot,
            endpoint,
            receive,
            send,
        }));
    }

    /// SEND, CLOSE or ABORT on a connection (`Step.streamOk`,
    /// `Step.streamClosing`, `Step.streamGone`).
    fn stream(&mut self, connection: Id, command: byte_stream::Command<B>) {
        let writing = self.writing_of(connection);
        if matches!(writing, Writing::Aborted) {
            let refused = Command::Stream {
                connection,
                command,
            };
            self.refuse(refused, CallError::ConnectionDoesNotExist);
            return;
        }
        let Some(after) = after_command(writing, &command) else {
            let refused = Command::Stream {
                connection,
                command,
            };
            self.refuse(refused, CallError::ConnectionClosing);
            return;
        };
        if let Some(Record::Connection { writing }) = self.records.get_mut(&connection) {
            *writing = after;
        }
        self.tell(ToTransport::Tcp(streams::Command::Stream {
            slot: connection,
            command,
        }));
    }

    /// `udpBind`: a new port (`Step.udpBindOk`, `Step.udpBindFull`).
    fn udp_bind(&mut self, request: Q) {
        let Ok(port) = self.records.take(Record::Port { closing: false }) else {
            self.refuse(
                Command::UdpBind { request },
                CallError::InsufficientResources,
            );
            return;
        };
        self.say(Event::UdpBound { port });
        self.tell(ToTransport::Udp(UdpCall::Bind {
            slot: port,
            request,
        }));
    }

    /// Whether `port` names a port the user has not closed.
    fn port_open(&self, port: Id) -> bool {
        matches!(
            self.records.get(&port),
            Some(Record::Port { closing: false })
        )
    }

    /// A UDP call on a port, unchanged (`Step.udpOk`, `Step.udpGone`).
    fn udp(&mut self, port: Id, call: U) {
        if !self.port_open(port) {
            self.refuse(
                Command::Udp { port, call },
                CallError::ConnectionDoesNotExist,
            );
            return;
        }
        self.tell(ToTransport::Udp(UdpCall::Call { slot: port, call }));
    }

    /// `udpClose` (`Step.udpCloseOk`, `Step.udpCloseGone`).
    fn udp_close(&mut self, port: Id) {
        if !self.port_open(port) {
            self.refuse(
                Command::UdpClose { port },
                CallError::ConnectionDoesNotExist,
            );
            return;
        }
        if let Some(Record::Port { closing }) = self.records.get_mut(&port) {
            *closing = true;
        }
        self.tell(ToTransport::Udp(UdpCall::Close { slot: port }));
    }
}
