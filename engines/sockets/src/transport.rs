//! What TCP gives (`rfc/sockets`, the `Step` rules on `below`).

use fictionet_core::pool::{Id, Pool};

use crate::{CallError, EventOf, Memory, Record, Sockets, TcpEventOf, Writing, sockets, streams};

/// What TCP told of a stream, as the user is told it for `connection`:
/// what it tells of the stream, and its room to write again.
pub fn user_event<M: Memory>(connection: Id, event: TcpEventOf<M>) -> Option<EventOf<M>> {
    match event {
        streams::Event::Stream { notice, .. } => {
            Some(sockets::Event::Stream { connection, notice })
        }
        streams::Event::Writable { room, .. } => {
            Some(sockets::Event::Writable { connection, room })
        }
        _ => None,
    }
}

/// What a record is, read before it changes.
#[derive(Clone, Copy)]
enum Kind {
    Listening(Id),
    Waiting(Id),
    Connection,
    Releasing(Id),
    Other,
}

impl<M: Memory> Sockets<M> {
    /// What the record `slot` is.
    fn kind(&self, slot: Id) -> Kind {
        match self.records.get(&slot) {
            Some(Record::Listening { binding, .. }) => Kind::Listening(*binding),
            Some(Record::Waiting { binding, .. }) => Kind::Waiting(*binding),
            Some(Record::Connection { .. }) => Kind::Connection,
            Some(Record::Releasing { binding }) => Kind::Releasing(*binding),
            Some(Record::Binding(_) | Record::Opening { .. }) | None => Kind::Other,
        }
    }

    /// Whether the layer takes `item` now: what TCP tells of a connection
    /// the user has not accepted needs room in the pool of held things.
    pub(crate) fn takes(&self, item: &TcpEventOf<M>) -> bool {
        let slot = match item {
            streams::Event::Stream { slot, .. } | streams::Event::Writable { slot, .. } => *slot,
            _ => return true,
        };
        let Some(record) = self.record_of(slot) else {
            return true;
        };
        !matches!(self.kind(record), Kind::Waiting(_)) || self.hold_room()
    }

    /// Takes one item from below. What TCP tells of a slot goes to the
    /// record on that slot; a slot that maps to no record is no record's.
    pub(crate) fn tcp_event(&mut self, item: TcpEventOf<M>) {
        match item {
            streams::Event::Named { slot } => self.named(slot),
            streams::Event::Refused { receive, send } => {
                self.refused(receive, send);
            }
            streams::Event::Opened { slot, peer } => {
                if let Some(record) = self.record_of(slot) {
                    self.opened(record, peer);
                }
            }
            streams::Event::Stream { slot, notice } => {
                if let Some(record) = self.record_of(slot) {
                    self.tcp_report(record, streams::Event::Stream { slot, notice });
                }
            }
            streams::Event::Closed {
                slot,
                receive,
                send,
            } => {
                if let Some(record) = self.record_of(slot) {
                    self.closed(record, receive, send);
                }
            }
            streams::Event::Status { slot, info } => {
                if let Some(record) = self.record_of(slot)
                    && matches!(self.kind(record), Kind::Connection)
                {
                    self.say(sockets::Event::Status {
                        connection: record,
                        info,
                    });
                }
            }
            streams::Event::Writable { slot, room } => {
                if let Some(record) = self.record_of(slot) {
                    self.tcp_report(record, streams::Event::Writable { slot, room });
                }
            }
        }
    }

    /// TCP named the slot of the oldest OPEN it had not answered
    /// (`Step.namedListen`, `Step.namedReleasing`, `Step.namedOpen`): the
    /// record is on that slot. A LISTEN record goes first in its binding's
    /// list; one whose binding was unbound since is closed; an active OPEN's
    /// record is the user's connection, and the user is told its name.
    fn named(&mut self, slot: Id) {
        let Some(record) = self.next_awaiting() else {
            return;
        };
        if !self.link(record, slot) {
            // The table is shorter than TCP's pool of slots (`Link`): the
            // slot cannot be mapped, so TCP is told to end it.
            let _ = self.records.give(record);
            self.tell(streams::Command::Stream {
                slot,
                call: streams::Call::Abort,
            });
            return;
        }
        match self.records.get(&record) {
            Some(Record::Listening { binding, .. }) => {
                let binding = *binding;
                if self.binding_live(binding) {
                    let first = self.first_listening(binding);
                    self.set_record(
                        record,
                        Record::Listening {
                            binding,
                            next: first,
                        },
                    );
                    if let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
                        found.listening = Some(record);
                    }
                } else {
                    self.release(record, binding, streams::Call::Close);
                }
            }
            Some(Record::Opening { .. }) => {
                self.set_record(
                    record,
                    Record::Connection {
                        writing: Writing::Open,
                        held: None,
                    },
                );
                self.say(sockets::Event::Opening { connection: record });
            }
            _ => {}
        }
    }

    /// TCP had no room for the oldest OPEN it had not answered
    /// (`Step.refusedListen`, `Step.refusedReleasing`, `Step.refusedOpen`):
    /// the record goes, a LISTEN record's binding holds one fewer and the
    /// buffers come back to the user, an active OPEN is refused with
    /// "error: insufficient resources" and its buffers come back in it.
    fn refused(&mut self, receive: M::Buffer, send: M::Buffer) {
        let Some(record) = self.next_awaiting() else {
            return;
        };
        match self.records.give(record) {
            Some(Record::Listening { binding, .. }) => {
                if let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
                    found.records -= 1;
                }
                self.say(sockets::Event::Released {
                    binding,
                    receive,
                    send,
                });
            }
            Some(Record::Opening { endpoint }) => {
                let command = sockets::Command::Open {
                    endpoint,
                    receive,
                    send,
                };
                self.refuse(command, CallError::InsufficientResources);
            }
            _ => {}
        }
    }

    /// Whether `binding` names a binding, being unbound or not.
    fn binding_live(&self, binding: Id) -> bool {
        matches!(self.records.get(&binding), Some(Record::Binding(_)))
    }

    /// What TCP tells of `slot`: up at once for a connection the user holds,
    /// held for one it has not accepted, dropped for a released record
    /// (`Step.tcpEvent`, `Step.tcpEventWaiting`, `Step.tcpEventReleasing`,
    /// and the same for room to write).
    fn tcp_report(&mut self, record: Id, event: TcpEventOf<M>) {
        match self.kind(record) {
            Kind::Connection => {
                if let Some(up) = user_event::<M>(record, event) {
                    self.say(up);
                }
            }
            Kind::Waiting(_) => self.hold(record, event),
            Kind::Listening(_) | Kind::Releasing(_) | Kind::Other => {}
        }
    }

    /// TCP opened `slot` (`Step.openedWaiting`, `Step.openedAccepted`,
    /// `Step.openedReleasing`, `Step.tcpOpened`).
    fn opened(&mut self, slot: Id, peer: M::Peer) {
        match self.kind(slot) {
            Kind::Listening(binding) => self.listener_opened(binding, slot, peer),
            Kind::Connection => self.say(sockets::Event::Opened {
                connection: slot,
                peer,
            }),
            Kind::Releasing(_) => {
                if let Some(tcp) = self.slot_of(slot) {
                    self.tell(streams::Command::Stream {
                        slot: tcp,
                        call: streams::Call::Abort,
                    });
                }
            }
            Kind::Waiting(_) | Kind::Other => {}
        }
    }

    /// A LISTEN record of `binding` is a connection: the user is told, and
    /// a waiting accept takes it, else it waits for one.
    fn listener_opened(&mut self, binding: Id, slot: Id, peer: M::Peer) {
        self.unlink_listening(binding, slot);
        if let Some(unbinding) = self.unbinding
            && unbinding == binding
        {
            self.release(slot, binding, streams::Call::Abort);
            return;
        }
        let accepted = self.accept_waits(binding);
        if accepted && let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
            found.accepts -= 1;
            found.records -= 1;
        }
        self.say(sockets::Event::NewConnection {
            binding,
            peer: peer.clone(),
        });
        if accepted {
            self.set_record(
                slot,
                Record::Connection {
                    writing: Writing::Open,
                    held: None,
                },
            );
            self.say(sockets::Event::Accepted {
                binding,
                connection: slot,
                peer,
            });
        } else {
            self.set_record(
                slot,
                Record::Waiting {
                    binding,
                    peer,
                    next: None,
                    held: None,
                    last: None,
                },
            );
            self.push_waiting(binding, slot);
        }
    }

    /// TCP closed `slot` and handed its buffers back (`Step.deliverClosed`,
    /// `Step.releasedRecord`).
    fn closed(&mut self, slot: Id, receive: M::Buffer, send: M::Buffer) {
        match self.kind(slot) {
            Kind::Connection => {
                self.unlink(slot);
                let _ = self.records.give(slot);
                self.say(sockets::Event::Closed {
                    connection: slot,
                    receive,
                    send,
                });
            }
            Kind::Listening(binding) => {
                self.unlink_listening(binding, slot);
                if let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
                    found.records -= 1;
                }
                self.unlink(slot);
                let _ = self.records.give(slot);
                self.say(sockets::Event::Released {
                    binding,
                    receive,
                    send,
                });
            }
            Kind::Releasing(binding) | Kind::Waiting(binding) => {
                self.unlink(slot);
                let _ = self.records.give(slot);
                self.say(sockets::Event::Released {
                    binding,
                    receive,
                    send,
                });
            }
            Kind::Other => {}
        }
    }
}
