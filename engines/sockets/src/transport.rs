//! What TCP gives (`rfc/sockets`, the `Step` rules on `below`).

use fictionet_core::pool::{Id, Pool};

use crate::{
    Endpoint, Event, FromTransport, Held, Hold, Record, Sockets, ToTransport, Writing, byte_stream,
    streams,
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

impl<R, H, E, P, F, B, D, M, I> Sockets<R, H, E, P, F, B, D, M, I>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<B>, Handle = Id>,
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
            Some(Record::Binding(_) | Record::Port(_)) | None => Kind::Other,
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
        !matches!(self.kind(slot), Kind::Waiting(_)) || self.hold_room()
    }

    /// Takes one item from below.
    pub(crate) fn below(&mut self, item: FromTransport<P, F, B, D, M, I>) {
        match item {
            FromTransport::Tcp(streams::Event::Opened { slot, peer }) => self.opened(slot, peer),
            FromTransport::Tcp(streams::Event::Stream { slot, event }) => {
                self.tcp_report(slot, Hold::Event(event));
            }
            FromTransport::Tcp(streams::Event::Closed {
                slot,
                receive,
                send,
            }) => self.closed(slot, receive, send),
            FromTransport::Tcp(streams::Event::Status { slot, info }) => {
                if matches!(self.kind(slot), Kind::Connection) {
                    self.say(Event::Status {
                        connection: slot,
                        info,
                    });
                }
            }
            FromTransport::Tcp(streams::Event::Writable { slot, room }) => {
                self.tcp_report(slot, Hold::Writable(room));
            }
            FromTransport::Udp(result) => self.udp_result(result),
        }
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
            Kind::Releasing(_) => self.tell(ToTransport::Tcp(streams::Command::Stream {
                slot,
                command: byte_stream::Command::Abort,
            })),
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
                let _ = self.records.give(slot);
                self.say(Event::Released {
                    binding,
                    receive,
                    send,
                });
            }
            Kind::Releasing(binding) | Kind::Waiting(binding) => {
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
