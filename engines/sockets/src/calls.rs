//! The user's calls (`rfc/sockets`, the `Step` rules on `call`).

use fictionet_core::pool::{Id, Pool};

use crate::{
    Binding, CallError, CommandOf, Endpoint, Memory, Record, Sockets, Writing, after_command,
    sockets, streams,
};

impl<M: Memory> Sockets<M> {
    /// Carries out one call of the user.
    pub(crate) fn call(&mut self, command: CommandOf<M>) {
        match command {
            sockets::Command::Bind {
                endpoint,
                backlog,
                receive,
                send,
            } => self.bind(endpoint, backlog, receive, send),
            sockets::Command::Listen {
                binding,
                receive,
                send,
            } => self.listen(binding, receive, send),
            sockets::Command::Accept { binding } => self.accept(binding),
            sockets::Command::Unbind { binding } => self.unbind(binding),
            sockets::Command::Open {
                endpoint,
                receive,
                send,
            } => self.open(endpoint, receive, send),
            sockets::Command::Stream { connection, call } => self.stream(connection, call),
            sockets::Command::Status { connection } => self.status(connection),
            sockets::Command::Udp(call) => {
                let _ = self.udp.push(call);
            }
        }
    }

    /// `bind`: a binding and its first LISTEN record, given to TCP, which
    /// names its slot (`namedListen`), or "error: insufficient resources"
    /// when the backlog is zero or the pool has no room for both
    /// (`Step.bindOk`, `Step.bindFull`).
    fn bind(&mut self, endpoint: M::Endpoint, backlog: u32, receive: M::Buffer, send: M::Buffer) {
        let taken = if backlog == 0 {
            None
        } else {
            self.take_binding(endpoint, backlog)
        };
        let Some((binding, slot)) = taken else {
            let refused = sockets::Command::Bind {
                endpoint,
                backlog,
                receive,
                send,
            };
            self.refuse(refused, CallError::InsufficientResources);
            return;
        };
        self.say(sockets::Event::Bound { binding });
        self.await_name(slot);
        self.tell(streams::Command::Listen {
            endpoint,
            receive,
            send,
        });
    }

    /// Takes a binding and its first LISTEN record from the pool, or
    /// nothing when it has no room for both. The record is in the binding's
    /// count of records, and in its list once TCP names its slot.
    fn take_binding(&mut self, endpoint: M::Endpoint, backlog: u32) -> Option<(Id, Id)> {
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
        if !self.linkable(slot) {
            let _ = self.records.give(slot);
            let _ = self.records.give(binding);
            return None;
        }
        Some((binding, slot))
    }

    /// `listen`: one more LISTEN record of a binding below its backlog
    /// (`Step.listenOk`, `Step.listenFull`, `Step.listenGone`).
    fn listen(&mut self, binding: Id, receive: M::Buffer, send: M::Buffer) {
        if self.binding_mut(binding).is_none() {
            let refused = sockets::Command::Listen {
                binding,
                receive,
                send,
            };
            self.refuse(refused, CallError::ConnectionDoesNotExist);
            return;
        }
        let room = self.listen_room(binding);
        let Some(endpoint) = room else {
            let refused = sockets::Command::Listen {
                binding,
                receive,
                send,
            };
            self.refuse(refused, CallError::InsufficientResources);
            return;
        };
        let record = Record::Listening {
            binding,
            next: None,
        };
        let taken = match self.records.take(record) {
            Ok(slot) => {
                if self.linkable(slot) {
                    Some(slot)
                } else {
                    let _ = self.records.give(slot);
                    None
                }
            }
            Err(_) => None,
        };
        let Some(slot) = taken else {
            let refused = sockets::Command::Listen {
                binding,
                receive,
                send,
            };
            self.refuse(refused, CallError::InsufficientResources);
            return;
        };
        if let Some(found) = self.binding_mut(binding) {
            found.records += 1;
        }
        self.await_name(slot);
        self.tell(streams::Command::Listen {
            endpoint,
            receive,
            send,
        });
    }

    /// The endpoint of `binding`, when it holds fewer records than its
    /// backlog.
    fn listen_room(&self, binding: Id) -> Option<M::Endpoint> {
        match self.records.get(&binding) {
            Some(Record::Binding(found)) => {
                if found.records < found.backlog {
                    Some(found.endpoint)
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
                sockets::Command::Accept { binding },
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
        let Some((peer, held)) = self.make_connection(connection) else {
            return;
        };
        self.say(sockets::Event::Accepted {
            binding,
            connection,
            peer,
        });
        if held.is_some() {
            self.draining = Some(connection);
        }
    }

    /// The waiting record `slot` becomes a connection the user holds, with
    /// what was held for it; its socket pair and the first thing held.
    fn make_connection(&mut self, slot: Id) -> Option<(M::Peer, Option<Id>)> {
        let Some((peer, held)) = self.waiting_parts(slot) else {
            return None;
        };
        self.set_record(
            slot,
            Record::Connection {
                writing: Writing::Open,
                held,
            },
        );
        Some((peer, held))
    }

    /// The socket pair of the waiting record `slot`, and the first thing
    /// held for it.
    fn waiting_parts(&self, slot: Id) -> Option<(M::Peer, Option<Id>)> {
        match self.records.get(&slot) {
            Some(Record::Waiting { peer, held, .. }) => Some((peer.clone(), *held)),
            _ => None,
        }
    }

    /// `unbind`: the binding's queued accepts are refused and its records
    /// closed, over this and the next steps (`Step.unbindOk`).
    fn unbind(&mut self, binding: Id) {
        if self.binding_mut(binding).is_none() {
            self.refuse(
                sockets::Command::Unbind { binding },
                CallError::ConnectionDoesNotExist,
            );
            return;
        }
        self.unbinding = Some(binding);
    }

    /// An active `open`, given to TCP; the user has the connection's name
    /// once TCP names its slot (`Step.openOk`, `Step.namedOpen`,
    /// `Step.openUnspecified`, `Step.openFull`).
    fn open(&mut self, endpoint: M::Endpoint, receive: M::Buffer, send: M::Buffer) {
        if !endpoint.remote_specified() {
            let refused = sockets::Command::Open {
                endpoint,
                receive,
                send,
            };
            self.refuse(refused, CallError::RemoteSocketUnspecified);
            return;
        }
        let taken = match self.records.take(Record::Opening { endpoint }) {
            Ok(record) => {
                if self.linkable(record) {
                    Some(record)
                } else {
                    let _ = self.records.give(record);
                    None
                }
            }
            Err(_) => None,
        };
        let Some(record) = taken else {
            let refused = sockets::Command::Open {
                endpoint,
                receive,
                send,
            };
            self.refuse(refused, CallError::InsufficientResources);
            return;
        };
        self.await_name(record);
        self.tell(streams::Command::Open {
            endpoint,
            receive,
            send,
        });
    }

    /// SEND, RECEIVE, CLOSE or ABORT on a connection (`Step.streamOk`,
    /// `Step.streamClosing`, `Step.streamGone`).
    fn stream(&mut self, connection: Id, call: streams::Call<M::Octets, M::Params>) {
        let writing = self.writing_of(connection);
        if matches!(writing, Writing::Aborted) {
            let refused = sockets::Command::Stream { connection, call };
            self.refuse(refused, CallError::ConnectionDoesNotExist);
            return;
        }
        let Some(after) = after_command(writing, &call) else {
            let refused = sockets::Command::Stream { connection, call };
            self.refuse(refused, CallError::ConnectionClosing);
            return;
        };
        let Some(slot) = self.slot_of(connection) else {
            let refused = sockets::Command::Stream { connection, call };
            self.refuse(refused, CallError::ConnectionDoesNotExist);
            return;
        };
        if let Some(Record::Connection { writing, .. }) = self.records.get_mut(&connection) {
            *writing = after;
        }
        self.tell(streams::Command::Stream { slot, call });
    }

    /// STATUS on a connection the user holds and has not aborted, asked of
    /// its slot (`Step.statusOk`, `Step.statusGone`).
    fn status(&mut self, connection: Id) {
        let slot = if matches!(self.writing_of(connection), Writing::Aborted) {
            None
        } else {
            self.slot_of(connection)
        };
        let Some(slot) = slot else {
            self.refuse(
                sockets::Command::Status { connection },
                CallError::ConnectionDoesNotExist,
            );
            return;
        };
        self.tell(streams::Command::Status { slot });
    }
}
