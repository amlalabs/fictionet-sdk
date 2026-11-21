//! What TCP gives (`rfc/sockets`, the `Step` rules on `below`).

use fictionet_core::pool::{Id, Pool};

use crate::Link;
use crate::{
    CallError, Command, Endpoint, Event, FromTransport, Held, Hold, Record, Sockets, ToTransport,
    Writing, byte_stream, streams,
};

/// What a record is, read before it changes.
#[derive(Clone, Copy)]
enum Kind {
    Listening(Id),
    Waiting(Id),
    Connection,
    Releasing(Id),
    Other,
}

impl<R, H, L, E, P, F, B, D, M, I> Sockets<R, H, L, E, P, F, B, D, M, I>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<B>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    /// What the record `slot` is.
    fn kind(&self, slot: Id) -> Kind {
        match self.records.get(&slot) {
            Some(Record::Listening { binding, .. }) => Kind::Listening(*binding),
            Some(Record::Waiting { binding, .. }) => Kind::Waiting(*binding),
            Some(Record::Connection { .. }) => Kind::Connection,
            Some(Record::Releasing { binding }) => Kind::Releasing(*binding),
            Some(Record::Binding(_) | Record::Port(_) | Record::Opening { .. }) | None => {
                Kind::Other
            }
        }
    }

    /// Whether the layer takes `item` now: what TCP tells of a connection
    /// the user has not accepted needs room in the pool of held things.
    pub(crate) fn takes(&self, item: &FromTransport<P, F, B, D, M, I>) -> bool {
        let slot = match item {
            FromTransport::Tcp(
                streams::Event::Stream { slot, .. } | streams::Event::Writable { slot, .. },
            ) => *slot,
            _ => return true,
        };
        let Some(record) = self.record_of(slot) else {
            return true;
        };
        !matches!(self.kind(record), Kind::Waiting(_)) || self.hold_room()
    }

    /// Takes one item from below. What TCP tells of a slot goes to the
    /// record on that slot; a slot that maps to no record is no record's.
    pub(crate) fn below(&mut self, item: FromTransport<P, F, B, D, M, I>) {
        match item {
            FromTransport::Tcp(streams::Event::Named { slot }) => self.named(slot),
            FromTransport::Tcp(streams::Event::Refused { receive, send }) => {
                self.refused(receive, send);
            }
            FromTransport::Tcp(streams::Event::Opened { slot, peer }) => {
                if let Some(record) = self.record_of(slot) {
                    self.opened(record, peer);
                }
            }
            FromTransport::Tcp(streams::Event::Stream { slot, event }) => {
                if let Some(record) = self.record_of(slot) {
                    self.tcp_report(record, Hold::Event(event));
                }
            }
            FromTransport::Tcp(streams::Event::Closed {
                slot,
                receive,
                send,
            }) => {
                if let Some(record) = self.record_of(slot) {
                    self.closed(record, receive, send);
                }
            }
            FromTransport::Tcp(streams::Event::Status { slot, info }) => {
                if let Some(record) = self.record_of(slot)
                    && matches!(self.kind(record), Kind::Connection)
                {
                    self.say(Event::Status {
                        connection: record,
                        info,
                    });
                }
            }
            FromTransport::Tcp(streams::Event::Writable { slot, room }) => {
                if let Some(record) = self.record_of(slot) {
                    self.tcp_report(record, Hold::Writable(room));
                }
            }
            FromTransport::Udp(result) => self.udp_result(result),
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
            self.tell(ToTransport::Tcp(streams::Command::Stream {
                slot,
                command: byte_stream::Command::Abort,
            }));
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
                    self.release(record, binding, byte_stream::Command::Close);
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
                self.say(Event::Opening { connection: record });
            }
            _ => {}
        }
    }

    /// TCP had no room for the oldest OPEN it had not answered
    /// (`Step.refusedListen`, `Step.refusedReleasing`, `Step.refusedOpen`):
    /// the record goes, a LISTEN record's binding holds one fewer and the
    /// buffers come back to the user, an active OPEN is refused with
    /// "error: insufficient resources" and its buffers come back in it.
    fn refused(&mut self, receive: F, send: F) {
        let Some(record) = self.next_awaiting() else {
            return;
        };
        match self.records.give(record) {
            Some(Record::Listening { binding, .. }) => {
                if let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
                    found.records -= 1;
                }
                self.say(Event::Released {
                    binding,
                    receive,
                    send,
                });
            }
            Some(Record::Opening { endpoint }) => {
                let command = Command::Open {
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
    fn tcp_report(&mut self, slot: Id, item: Hold<B>) {
        match self.kind(slot) {
            Kind::Connection => match item {
                Hold::Event(event) => self.say(Event::Stream {
                    connection: slot,
                    event,
                }),
                Hold::Writable(room) => self.say(Event::Writable {
                    connection: slot,
                    room,
                }),
            },
            Kind::Waiting(_) => self.hold(slot, item),
            Kind::Listening(_) | Kind::Releasing(_) | Kind::Other => {}
        }
    }

    /// TCP opened `slot` (`Step.openedWaiting`, `Step.openedAccepted`,
    /// `Step.openedReleasing`, `Step.tcpOpened`).
    fn opened(&mut self, slot: Id, peer: P) {
        match self.kind(slot) {
            Kind::Listening(binding) => self.listener_opened(binding, slot, peer),
            Kind::Connection => self.say(Event::Opened {
                connection: slot,
                peer,
            }),
            Kind::Releasing(_) => {
                if let Some(tcp) = self.slot_of(slot) {
                    self.tell(ToTransport::Tcp(streams::Command::Stream {
                        slot: tcp,
                        command: byte_stream::Command::Abort,
                    }));
                }
            }
            Kind::Waiting(_) | Kind::Other => {}
        }
    }

    /// A LISTEN record of `binding` is a connection: the user is told, and
    /// a waiting accept takes it, else it waits for one.
    fn listener_opened(&mut self, binding: Id, slot: Id, peer: P) {
        self.unlink_listening(binding, slot);
        if let Some(unbinding) = self.unbinding
            && unbinding == binding
        {
            self.release(slot, binding, byte_stream::Command::Abort);
            return;
        }
        let accepted = self.accept_waits(binding);
        if accepted && let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
            found.accepts -= 1;
            found.records -= 1;
        }
        self.say(Event::NewConnection { binding, peer });
        if accepted {
            self.set_record(
                slot,
                Record::Connection {
                    writing: Writing::Open,
                    held: None,
                },
            );
            self.say(Event::Accepted {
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
    fn closed(&mut self, slot: Id, receive: F, send: F) {
        match self.kind(slot) {
            Kind::Connection => {
                self.unlink(slot);
                let _ = self.records.give(slot);
                self.say(Event::Closed {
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
                self.say(Event::Released {
                    binding,
                    receive,
                    send,
                });
            }
            Kind::Releasing(binding) | Kind::Waiting(binding) => {
                self.unlink(slot);
                let _ = self.records.give(slot);
                self.say(Event::Released {
                    binding,
                    receive,
                    send,
                });
            }
            Kind::Other => {}
        }
    }
}
