use fictionet_core::{Bytes, FromIter, SM, Source, Time};

#[derive(Debug, PartialEq, Eq)]
struct Write(u16);
struct Frame(Write);
struct Read(Write);

#[derive(Default)]
struct Peer {
    outgoing: Option<Write>,
    incoming: Option<Write>,
}

impl SM<Write> for Peer {
    fn step<I: Source<Write>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.outgoing.is_none() {
            self.outgoing = inputs.next();
            return self.outgoing.as_ref().map(|_| now);
        }
        None
    }
}

impl SM<Frame> for Peer {
    fn step<I: Source<Frame>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.incoming.is_none() {
            self.incoming = inputs.next().map(|Frame(item)| item);
            return self.incoming.as_ref().map(|_| now);
        }
        None
    }
}

impl Source<Frame> for Peer {
    fn next(&mut self) -> Option<Frame> {
        self.outgoing.take().map(Frame)
    }
}

impl Source<Read> for Peer {
    fn next(&mut self) -> Option<Read> {
        self.incoming.take().map(Read)
    }
}

struct Link {
    held: Option<(Time, Frame)>,
    now: Time,
    delay: u64,
    error: Option<&'static str>,
}

impl Link {
    fn new(delay: u64) -> Self {
        Self {
            held: None,
            now: Time(0),
            delay,
            error: None,
        }
    }
}

impl SM<Frame> for Link {
    fn step<I: Source<Frame>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let became_ready = self
            .held
            .as_ref()
            .is_some_and(|(at, _)| self.now < *at && *at <= now);
        self.now = now;
        if self.held.is_none() {
            let Some(at) = now.0.checked_add(self.delay) else {
                self.error = Some("link deadline exceeds time");
                return None;
            };
            if let Some(item) = inputs.next() {
                self.held = Some((Time(at), item));
                return Some(now);
            }
        }
        if became_ready {
            Some(now)
        } else {
            self.held
                .as_ref()
                .and_then(|(at, _)| (*at > now).then_some(*at))
        }
    }
}

impl Source<Frame> for Link {
    fn next(&mut self) -> Option<Frame> {
        if self.held.as_ref().is_some_and(|(at, _)| *at <= self.now) {
            self.held.take().map(|(_, item)| item)
        } else {
            None
        }
    }
}

struct World {
    a: Peer,
    b: Peer,
    ab: Link,
    ba: Link,
}

impl World {
    fn new(delay: u64) -> Self {
        Self {
            a: Peer::default(),
            b: Peer::default(),
            ab: Link::new(delay),
            ba: Link::new(delay),
        }
    }

    fn step<A: Source<Write>, B: Source<Write>>(
        &mut self,
        now: Time,
        a: &mut A,
        b: &mut B,
    ) -> Result<Option<Time>, &'static str> {
        loop {
            let at = [
                self.a.step(now, a),
                self.b.step(now, b),
                self.ab.step(now, &mut self.a),
                self.ba.step(now, &mut self.b),
                self.b.step(now, &mut self.ab),
                self.a.step(now, &mut self.ba),
            ]
            .into_iter()
            .flatten()
            .min();
            if let Some(error) = self.ab.error.or(self.ba.error) {
                return Err(error);
            }
            if !at.is_some_and(|at| at <= now) {
                return Ok(at);
            }
        }
    }
}

#[test]
fn both_directions_deliver_each_write_in_order() -> Result<(), &'static str> {
    for delay in [0, 1, 7] {
        for length in 0..32u16 {
            let mut world = World::new(delay);
            let mut a = FromIter((0..length).map(Write));
            let mut b = FromIter((0..length).rev().map(Write));
            let mut expected_a = (0..length).rev().map(Write);
            let mut expected_b = (0..length).map(Write);
            let mut now = Time(0);
            loop {
                let at = world.step(now, &mut a, &mut b)?;
                let received_a = <Peer as Source<Read>>::next(&mut world.a);
                let received_b = <Peer as Source<Read>>::next(&mut world.b);
                let read = received_a.is_some() || received_b.is_some();
                if let Some(Read(item)) = received_a {
                    assert_eq!(Some(item), expected_a.next());
                }
                if let Some(Read(item)) = received_b {
                    assert_eq!(Some(item), expected_b.next());
                }
                if read {
                    continue;
                }
                match at {
                    Some(at) => {
                        assert!(at > now);
                        now = at;
                    }
                    None => break,
                }
            }
            assert!(expected_a.next().is_none() && expected_b.next().is_none());
            assert!(a.next().is_none() && b.next().is_none());
        }
    }
    Ok(())
}

#[test]
fn an_unread_peer_leaves_writes_at_the_writer() -> Result<(), &'static str> {
    for delay in [0, 1, 7] {
        let mut world = World::new(delay);
        let mut writes = FromIter((0..16u16).map(Write));
        let mut empty = FromIter(core::iter::empty());
        let mut now = Time(0);
        while let Some(at) = world.step(now, &mut writes, &mut empty)? {
            assert!(at > now);
            now = at;
        }
        let remaining = writes.0.len();
        assert!(remaining > 0);
        assert!(world.b.incoming.is_some());
        assert!(world.ab.held.is_some() && world.a.outgoing.is_some());
        assert!(world.step(now, &mut writes, &mut empty)?.is_none());
        assert_eq!(writes.0.len(), remaining);
        let mut expected = (0..16u16).map(Write);
        while let Some(Read(item)) = <Peer as Source<Read>>::next(&mut world.b) {
            assert_eq!(Some(item), expected.next());
            if let Some(at) = world.step(now, &mut writes, &mut empty)? {
                now = at;
                while let Some(at) = world.step(now, &mut writes, &mut empty)? {
                    now = at;
                }
            }
        }
        assert!(expected.next().is_none() && writes.next().is_none());
    }
    Ok(())
}

#[test]
fn byte_events_preserve_owned_data_and_the_selected_end() -> Result<(), &'static str> {
    for end in [Bytes::End, Bytes::Reset] {
        let data = [1u8, 2, 3];
        let mut source = FromIter([Bytes::Data(&data), end].into_iter());
        let Some(Bytes::Data(received)) = source.next() else {
            return Err("data missing");
        };
        assert!(core::ptr::eq(received, &data));
        assert_eq!(source.next(), Some(end));
        assert!(source.next().is_none());
    }
    Ok(())
}
