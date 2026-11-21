//! What TCP and UDP give (`rfc/sockets`, the `Step` rules on `below`).

use fictionet_core::pool::{Id, Pool};

use crate::{
    Endpoint, Event, FromTransport, Record, Sockets, ToTransport, UdpGives, Writing, byte_stream,
    streams,
};

/// What a record is, read before it changes.
#[derive(Clone, Copy)]
enum Kind {
    Listening(Id),
    Waiting(Id),
    Connection,
    Releasing(Id),
    Port,
    Other,
}

impl<R, E, P, F, B, Q, U, X> Sockets<R, E, P, F, B, Q, U, X>
where
    R: Pool<Record<E, P>, Handle = Id>,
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
            Some(Record::Port { .. }) => Kind::Port,
            Some(Record::Binding(_)) | None => Kind::Other,
        }
    }

    /// Whether the layer takes `item` now: what TCP tells of a connection
    /// the user has not accepted stays with TCP until the accept.
    pub(crate) fn takes(&self, item: &FromTransport<P, F, B, X>) -> bool {
        match item {
            FromTransport::Tcp(streams::Event::Stream { slot, .. }) => {
                !matches!(self.kind(*slot), Kind::Waiting(_))
            }
            _ => true,
        }
    }

    /// Takes one item from below.
    pub(crate) fn below(&mut self, item: FromTransport<P, F, B, X>) {
        match item {
            FromTransport::Tcp(streams::Event::Opened { slot, peer }) => self.opened(slot, peer),
            FromTransport::Tcp(streams::Event::Stream { slot, event }) => {
                if matches!(self.kind(slot), Kind::Connection) {
                    self.say(Event::Stream {
                        connection: slot,
                        event,
                    });
                }
            }
            FromTransport::Tcp(streams::Event::Closed {
                slot,
                receive,
                send,
            }) => self.closed(slot, receive, send),
            FromTransport::Udp(UdpGives::Event { slot, event }) => {
                if matches!(self.kind(slot), Kind::Port) {
                    self.say(Event::Udp { port: slot, event });
                }
            }
            FromTransport::Udp(UdpGives::Closed { slot }) => {
                if matches!(self.kind(slot), Kind::Port) {
                    let _ = self.records.give(slot);
                    self.say(Event::UdpClosed { port: slot });
                }
            }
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
            Kind::Waiting(_) | Kind::Port | Kind::Other => {}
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
                },
            );
            self.push_waiting(binding, slot);
        }
    }

    /// Replaces what the record `slot` holds.
    pub(crate) fn set_record(&mut self, slot: Id, record: Record<E, P>) {
        if let Some(held) = self.records.get_mut(&slot) {
            *held = record;
        }
    }

    /// The record `slot` of `binding` is released: TCP is told to end it
    /// with `command`, and its buffers come back when TCP closes it.
    pub(crate) fn release(&mut self, slot: Id, binding: Id, command: byte_stream::Command<B>) {
        self.set_record(slot, Record::Releasing { binding });
        self.tell(ToTransport::Tcp(streams::Command::Stream { slot, command }));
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
            Kind::Port | Kind::Other => {}
        }
    }
}
