//! What the layer owes the user, kept small and built into the user's event
//! when the user pulls it (`Source<Up<Event>>`). A refusal's command, a
//! large payload, waits apart in the same order. UDP's items wait in their
//! own queue, in their events; a bit for each thing owed, oldest lowest,
//! says which queue it is in, so the user is told them in the order owed.

use fictionet_core::pool::Id;

use crate::{CallError, Event, FromUdp, Memory, Sockets, sockets, streams};

/// One event owed the user, without the payloads that wait apart.
pub enum Told<P, F, I, R, C> {
    /// `Bound`.
    Bound {
        /// The binding.
        binding: Id,
    },
    /// `Refused`: its command and error are the oldest waiting apart.
    Refused,
    /// `RefusedOpening`.
    RefusedOpening {
        /// What was asked.
        asked: sockets::Asked,
        /// The receive buffer, back.
        receive: F,
        /// The send buffer, back.
        send: F,
        /// The error.
        error: CallError,
    },
    /// `NewConnection`.
    NewConnection {
        /// The binding.
        binding: Id,
        /// The socket pair.
        peer: P,
    },
    /// `Accepted`.
    Accepted {
        /// The binding.
        binding: Id,
        /// The connection's name.
        connection: Id,
        /// The socket pair.
        peer: P,
    },
    /// `Opening`.
    Opening {
        /// The connection's name.
        connection: Id,
    },
    /// `Opened`.
    Opened {
        /// The connection.
        connection: Id,
        /// The socket pair.
        peer: P,
    },
    /// `Stream`.
    Stream {
        /// The connection.
        connection: Id,
        /// What TCP told.
        notice: streams::Notice<R, C>,
    },
    /// `Closed`.
    Closed {
        /// The connection.
        connection: Id,
        /// The receive buffer, back.
        receive: F,
        /// The send buffer, back.
        send: F,
    },
    /// `Released`.
    Released {
        /// The binding.
        binding: Id,
        /// The receive buffer, back.
        receive: F,
        /// The send buffer, back.
        send: F,
    },
    /// `Status`.
    Status {
        /// The connection.
        connection: Id,
        /// TCP's answer.
        info: I,
    },
    /// `Writable`.
    Writable {
        /// The connection.
        connection: Id,
        /// The room in its send buffer.
        room: usize,
    },
}

/// One owed event ([`Told`]) in `M`'s types.
pub type ToldOf<M> = Told<
    <M as Memory>::Peer,
    <M as Memory>::Buffer,
    <M as Memory>::Info,
    <M as Memory>::Report,
    <M as Memory>::Error,
>;

impl<M: Memory> Sockets<M> {
    /// Owes the user `event`. Room was checked before the input was taken
    /// (`output_room`); the payloads apart have as much room as the owed
    /// events.
    pub(crate) fn say(&mut self, event: Event<M>) {
        let owed = match event {
            sockets::Event::Bound { binding } => Told::Bound { binding },
            sockets::Event::Refused { command, error } => {
                let _ = self.refusals.push((command, error));
                Told::Refused
            }
            sockets::Event::RefusedOpening {
                asked,
                receive,
                send,
                error,
            } => Told::RefusedOpening {
                asked,
                receive,
                send,
                error,
            },
            sockets::Event::NewConnection { binding, peer } => {
                Told::NewConnection { binding, peer }
            }
            sockets::Event::Accepted {
                binding,
                connection,
                peer,
            } => Told::Accepted {
                binding,
                connection,
                peer,
            },
            sockets::Event::Opening { connection } => Told::Opening { connection },
            sockets::Event::Opened { connection, peer } => Told::Opened { connection, peer },
            sockets::Event::Stream { connection, notice } => Told::Stream { connection, notice },
            sockets::Event::Closed {
                connection,
                receive,
                send,
            } => Told::Closed {
                connection,
                receive,
                send,
            },
            sockets::Event::Released {
                binding,
                receive,
                send,
            } => Told::Released {
                binding,
                receive,
                send,
            },
            sockets::Event::Status { connection, info } => Told::Status { connection, info },
            sockets::Event::Writable { connection, room } => Told::Writable { connection, room },
            sockets::Event::Udp(item) => {
                self.say_udp(item);
                return;
            }
        };
        let _ = self.up.push(owed);
    }

    /// Owes the user UDP's item `item`, as it came.
    pub(crate) fn say_udp(&mut self, item: FromUdp<M>) {
        self.order |= 1 << self.owed_len();
        let _ = self.from_udp.push(sockets::Event::Udp(item));
    }

    /// How many things are owed the user: events and UDP's items.
    pub(crate) const fn owed_len(&self) -> usize {
        self.up.len() + self.from_udp.len()
    }

    /// Whether the oldest thing owed the user is UDP's item, which is then
    /// taken from the order.
    pub(crate) const fn udp_next(&mut self) -> bool {
        let udp = self.order & 1 == 1;
        self.order >>= 1;
        udp
    }

    /// The oldest event owed the user, built. Built out of line, so UDP's
    /// items, which go up as they came, are moved once.
    #[inline(never)]
    pub(crate) fn told(&mut self) -> Option<Event<M>> {
        let Some(owed) = self.up.pop() else {
            return None;
        };
        match owed {
            Told::Bound { binding } => Some(sockets::Event::Bound { binding }),
            Told::Refused => match self.refusals.pop() {
                Some((command, error)) => Some(sockets::Event::Refused { command, error }),
                None => None,
            },
            Told::RefusedOpening {
                asked,
                receive,
                send,
                error,
            } => Some(sockets::Event::RefusedOpening {
                asked,
                receive,
                send,
                error,
            }),
            Told::NewConnection { binding, peer } => {
                Some(sockets::Event::NewConnection { binding, peer })
            }
            Told::Accepted {
                binding,
                connection,
                peer,
            } => Some(sockets::Event::Accepted {
                binding,
                connection,
                peer,
            }),
            Told::Opening { connection } => Some(sockets::Event::Opening { connection }),
            Told::Opened { connection, peer } => Some(sockets::Event::Opened { connection, peer }),
            Told::Stream { connection, notice } => {
                Some(sockets::Event::Stream { connection, notice })
            }
            Told::Closed {
                connection,
                receive,
                send,
            } => Some(sockets::Event::Closed {
                connection,
                receive,
                send,
            }),
            Told::Released {
                binding,
                receive,
                send,
            } => Some(sockets::Event::Released {
                binding,
                receive,
                send,
            }),
            Told::Status { connection, info } => Some(sockets::Event::Status { connection, info }),
            Told::Writable { connection, room } => {
                Some(sockets::Event::Writable { connection, room })
            }
        }
    }
}
