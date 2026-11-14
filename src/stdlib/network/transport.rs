//! Connection opening metadata, transport lifetime control and the passive TCP observer port.

use core::any::Any;
use fictionet::stdlib::layer::{Direction, Mux, ObservedStream, Top};
use fictionet::stdlib::network::packet::Scope;
use fictionet::stdlib::network::tcp::Handshake;
use fictionet::time::Duration;
use std::net::SocketAddr;
use std::task::{Context, Poll};

/// One child byte stream for each passively observed TCP connection.
pub type TcpObserver = Mux<ObservedStream, Top, ObservedConnection>;

/// Control of a connection independently of its application child.
///
/// A replacement transport implements this boundary for world admission and
/// service limits. Closing an application must not release held items while
/// its transport still waits for the peer to finish closing. Retirement
/// releases them. Reset wakes watches; transport cleanup releases any
/// items still held by the reset connection.
pub trait Retirement: Send + Sync {
    /// Ready once the transport has retired or reset this connection.
    fn poll_gone(&self, cx: &mut Context<'_>) -> Poll<()>;

    /// Reset this connection, including while its transport is closing.
    fn reset(&self);

    /// Keep an item until transport retirement; release it immediately if
    /// retirement already happened. Each call retains one more item.
    fn hold_until_gone(&self, item: Box<dyn Any + Send>);

    /// Set the interval for transport keepalives, or disable them.
    fn set_keep_alive(&self, interval: Option<Duration>);
}

/// What a TCP connection is, given when its child opens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TcpOpening {
    /// This side's address and port.
    pub local: SocketAddr,
    /// The peer's address and port.
    pub remote: SocketAddr,
    /// How it was opened.
    pub origin: TcpOrigin,
}

/// How a TCP connection was opened.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TcpOrigin {
    /// The listener on the local port accepted it, after this handshake.
    Accepted(Handshake),
}

impl fictionet_buf::Audit for TcpOpening {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

/// What an observed TCP connection is, given when its child opens.
///
/// A connection is one generation of one pair of endpoints in one scope, so
/// the same tuple inside a tunnel and outside it, or before and after a new
/// SYN, are different connections.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ObservedConnection {
    /// The network the connection belongs to.
    pub scope: Scope,
    /// The sender of the first packet the observer saw of it.
    /// [`Direction::Forward`] runs from here to `second`.
    pub first: SocketAddr,
    /// The other endpoint.
    pub second: SocketAddr,
    /// Which connection on this scope and pair of endpoints it is, counting
    /// from zero in the order the observer saw them start.
    pub generation: u64,
    /// The direction its SYN went, when the observer saw it: that side
    /// opened the connection. `None` when the capture started later.
    pub opened: Option<Direction>,
}

impl ObservedConnection {
    /// The endpoints in a fixed order, the lower first, with the scope and
    /// generation: the same for both directions. The order says nothing
    /// about which side is client or server.
    pub fn key(&self) -> (Scope, SocketAddr, SocketAddr, u64) {
        let (a, b) = if self.first <= self.second {
            (self.first, self.second)
        } else {
            (self.second, self.first)
        };
        (self.scope, a, b, self.generation)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::convert::Infallible;
    use std::sync::{Arc, Mutex};

    use fictionet::Seed;
    use fictionet::stdlib::layer::{
        Admit, Budget, ByteStream, Children, Chunk, CommandOf, Credited, Datagram, DatagramEvent,
        Datagrams, Driver, Env, EventOf, Layer, MuxEvent, ObservedEvent, Port, ScopeSource, Slots,
        StreamEvent, Termination,
    };
    use fictionet::stdlib::network::packet::Scopes;
    use fictionet::time::Instant;

    /// A child application that keeps every event it is given.
    struct Keep<P: Port> {
        seen: Arc<Mutex<Vec<EventOf<P>>>>,
    }

    impl<P> Layer for Keep<P>
    where
        P: Port,
    {
        type Lower = P;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            event: EventOf<P>,
        ) -> Result<Admit<EventOf<P>>, Infallible> {
            self.seen.lock().unwrap().push(event);
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<CommandOf<P>> {
            None
        }

        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    fn drive<B: Layer<Upper = Top>, K: Port, O>(
        children: Children<B, K, O>,
    ) -> Driver<Children<B, K, O>>
    where
        EventOf<B::Lower>: Credited,
        CommandOf<B::Lower>: Credited,
    {
        Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(5)),
            Budget::new(1 << 20),
            Instant::ZERO,
        )
    }

    fn addr(s: &str) -> SocketAddr {
        s.parse().unwrap()
    }

    #[test]
    fn a_connection_child_is_made_from_its_opening() {
        let openings = Arc::new(Mutex::new(Vec::new()));
        let seen = Arc::new(Mutex::new(Vec::new()));
        let (o, s) = (openings.clone(), seen.clone());
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = drive(Children::<Keep<ByteStream>, Top, TcpOpening>::new(
            4,
            1024,
            move |_, opening, _| {
                o.lock().unwrap().push(opening);
                Some(Keep { seen: s.clone() })
            },
        ));
        let opening = TcpOpening {
            local: addr("10.0.0.1:443"),
            remote: addr("10.0.0.2:50000"),
            origin: TcpOrigin::Accepted(Handshake::default()),
        };
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        assert!(matches!(
            world.enter(d.now(), |room| d
                .deliver(room, MuxEvent::Opened(child, opening.clone(), 1024))),
            Ok(Admit::Taken)
        ));
        world.enter(d.now(), |room| d.run(room)).unwrap();
        assert_eq!(*openings.lock().unwrap(), [opening]);
        let _ = world
            .enter(d.now(), |room| {
                d.deliver(
                    room,
                    MuxEvent::Child(id, StreamEvent::Data(Chunk::unpaid(b"hi".to_vec()))),
                )
            })
            .unwrap();
        world.enter(d.now(), |room| d.run(room)).unwrap();
        let seen = seen.lock().unwrap();
        assert!(matches!(&seen[..], [StreamEvent::Data(bytes)] if &bytes[..] == b"hi"));
    }

    #[test]
    fn a_socket_child_keeps_empty_datagrams_and_their_peers() {
        let seen = Arc::new(Mutex::new(Vec::new()));
        let s = seen.clone();
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = drive(
            Children::<Keep<Datagrams<SocketAddr>>, Top, SocketAddr>::new(
                4,
                8,
                move |_, bound, _| {
                    assert_eq!(bound, addr("10.0.0.1:53"));
                    Some(Keep { seen: s.clone() })
                },
            ),
        );
        let bound = addr("10.0.0.1:53");
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(d.now(), |room| {
                d.deliver(room, MuxEvent::Opened(child, bound, 1))
            })
            .unwrap();
        world.enter(d.now(), |room| d.run(room)).unwrap();
        let peer = addr("10.0.0.2:1234");
        for payload in [&b""[..], b"query"] {
            let datagram = Datagram::new(Chunk::unpaid(payload.to_vec()), peer);
            let event = MuxEvent::Child(id, DatagramEvent::Datagram(datagram));
            assert!(matches!(
                world.enter(d.now(), |room| d.deliver(room, event)),
                Ok(Admit::Taken)
            ));
            world.enter(d.now(), |room| d.run(room)).unwrap();
        }
        let seen = seen.lock().unwrap();
        let got: Vec<(Vec<u8>, SocketAddr)> = seen
            .iter()
            .map(|event| match event {
                DatagramEvent::Datagram(d) => (d.payload().to_vec(), *d.meta()),
                DatagramEvent::Ended => panic!("the socket ended"),
                DatagramEvent::Sent(_) => panic!("no completion was requested"),
            })
            .collect();
        assert_eq!(got, [(Vec::new(), peer), (b"query".to_vec(), peer)]);
    }

    #[test]
    fn an_observed_child_gets_both_directions_gaps_and_ends_in_order() {
        let seen = Arc::new(Mutex::new(Vec::new()));
        let s = seen.clone();
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut d = drive(
            Children::<Keep<ObservedStream>, Top, ObservedConnection>::new(
                4,
                1024,
                move |_, _, _| Some(Keep { seen: s.clone() }),
            ),
        );
        let connection = ObservedConnection {
            scope: Scopes::default().tunnel(),
            first: addr("10.0.0.2:50000"),
            second: addr("10.0.0.1:443"),
            generation: 0,
            opened: Some(Direction::Forward),
        };
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(d.now(), |room| {
                d.deliver(room, MuxEvent::Opened(child, connection, 0))
            })
            .unwrap();
        world.enter(d.now(), |room| d.run(room)).unwrap();
        let data = |direction, bytes: &[u8], sequence| ObservedEvent::Data {
            direction,
            bytes: Chunk::unpaid(bytes.to_vec()),
            sequence,
            source: None,
        };
        let events = [
            data(Direction::Forward, b"GET", 1),
            data(Direction::Reverse, b"HTTP", 1),
            ObservedEvent::Gap {
                direction: Direction::Reverse,
                sequence: 5,
                missing: Some(10),
            },
            data(Direction::Reverse, b"tail", 15),
            ObservedEvent::End {
                direction: Direction::Reverse,
                cause: Termination::Truncated,
            },
            ObservedEvent::End {
                direction: Direction::Forward,
                cause: Termination::Fin,
            },
        ];
        let sent: Vec<Seen> = events.iter().map(seen_as).collect();
        for event in events {
            assert!(matches!(
                world.enter(d.now(), |room| d.deliver(room, MuxEvent::Child(id, event))),
                Ok(Admit::Taken)
            ));
            world.enter(d.now(), |room| d.run(room)).unwrap();
        }
        let got: Vec<Seen> = seen.lock().unwrap().iter().map(seen_as).collect();
        assert_eq!(got, sent);
    }

    /// What an observed event says, without the charge its bytes carry.
    type Seen = (Direction, Vec<u8>, u64, Option<u64>, Option<Termination>);

    fn seen_as(event: &ObservedEvent) -> Seen {
        match event {
            ObservedEvent::Data {
                direction,
                bytes,
                sequence,
                ..
            } => (*direction, bytes.to_vec(), *sequence, None, None),
            ObservedEvent::Gap {
                direction,
                sequence,
                missing,
            } => (*direction, Vec::new(), *sequence, *missing, None),
            ObservedEvent::End { direction, cause } => {
                (*direction, Vec::new(), 0, None, Some(*cause))
            }
        }
    }

    #[test]
    fn an_observed_connection_has_one_key_for_both_orders() {
        let scope = Scopes::default().tunnel();
        let forward = ObservedConnection {
            scope,
            first: addr("10.0.0.2:50000"),
            second: addr("10.0.0.1:443"),
            generation: 3,
            opened: None,
        };
        let reverse = ObservedConnection {
            first: forward.second,
            second: forward.first,
            ..forward
        };
        assert_eq!(forward.key(), reverse.key());
        assert_ne!(
            forward.key(),
            ObservedConnection {
                scope: Scope::ROOT,
                ..forward
            }
            .key()
        );
        assert_ne!(
            forward.key(),
            ObservedConnection {
                generation: 4,
                ..forward
            }
            .key()
        );
    }
}
