//! RELEASE is CLOSE (RFC 9293 section 3.10.4) of a connection that the
//! program has not closed: the host sends the same segments after either.

use crate::common::{A_TO_B, B_TO_A, Host, Opens, Opts, drain, made, pair, row_send};
use fictionet_core::layer::Pulled;
use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::{Bound, Ends, State, Syns};
use fictionet_proto_tcp::segment::Network;

const GONE: TcpHostAnswer = TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);

/// A host with a connection in its row 0, the peer, and the time.
#[derive(Clone)]
struct World {
    host: Host,
    peer: Host,
    now: u64,
    /// From the host to the peer, and back.
    nets: (Network, Network),
}

impl World {
    fn new(host: Host, peer: Host, a: bool) -> Self {
        let nets = if a {
            (A_TO_B, B_TO_A)
        } else {
            (B_TO_A, A_TO_B)
        };
        Self {
            host,
            peer,
            now: 1,
            nets,
        }
    }

    fn established() -> Self {
        let (a, b) = pair(Opts::PLAIN, 7);
        Self::new(a, b, true)
    }

    /// The host dials the peer, or listens and the peer dials it.
    fn opening(dials: bool) -> Self {
        let (mut a, mut b) = (made(65536, 7), made(65536, 8));
        b.listen(0, 80, Bound::Any).unwrap();
        let ends = Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        if dials {
            Self::new(a, b, true)
        } else {
            Self::new(b, a, false)
        }
    }

    fn call(&mut self, call: impl Fn(TcpName) -> TcpHostCall) -> TcpHostAnswer {
        let generation = self.host.rows[0].generation;
        self.host
            .host_call(self.now, call(TcpName { row: 0, generation }))
    }

    /// The host sends what it owes, and the peer takes it.
    fn sends(&mut self) -> Vec<Vec<u8>> {
        let sent = drain(&mut self.host, self.now);
        for segment in &sent {
            let _ = self
                .peer
                .take(&self.nets.0, segment, Syns::Taken, 0, self.now, 0);
        }
        sent
    }

    fn hears(&mut self) {
        for segment in drain(&mut self.peer, self.now) {
            let _ = self
                .host
                .take(&self.nets.1, &segment, Syns::Taken, 0, self.now, 0);
        }
    }

    fn settle(&mut self) -> Vec<Vec<u8>> {
        let mut sent = Vec::new();
        for _ in 0..50 {
            sent.extend(self.sends());
            self.hears();
        }
        sent
    }

    fn state(&self) -> State {
        self.host.rows[0].incarnation.state
    }

    /// The peer closes its side.
    fn peer_closes(&mut self) {
        let generation = self.peer.rows[0].generation;
        let name = TcpName { row: 0, generation };
        let _ = self.peer.host_call(self.now, TcpHostCall::Close { name });
    }

    /// The segments that the host sends in the next four minutes with their
    /// times, and its last state. The peer sends ten octets if it `writes`,
    /// and closes a second later.
    fn later(mut self, writes: bool) -> (Vec<(u64, Vec<u8>)>, State) {
        let mut sent = Vec::new();
        for step in 0..2400 {
            if step == 10 && writes {
                let _ = row_send(&mut self.peer, 0, &[9; 10]);
            }
            if step == 20 {
                self.peer_closes();
            }
            for segment in self.settle() {
                sent.push((self.now, segment));
            }
            self.now += 100;
        }
        (sent, self.state())
    }

    /// Every report that the host owes its program.
    fn reports(&mut self) -> Vec<String> {
        let mut all = Vec::new();
        while let Pulled::Up(report) = self.host.pull_report() {
            all.push(format!("{report:?}"));
        }
        all
    }
}

fn close(name: TcpName) -> TcpHostCall {
    TcpHostCall::Close { name }
}

fn release(name: TcpName) -> TcpHostCall {
    TcpHostCall::Release { name }
}

/// Each state in which a program may release its connection and has not closed
/// it.
fn open() -> Vec<(&'static str, World)> {
    let mut all = Vec::new();
    let mut listens = World::opening(false);
    all.push(("LISTEN", listens.clone()));
    listens.hears();
    assert_eq!(listens.state(), State::SynReceived);
    all.push(("SYN-RECEIVED, SYN,ACK owed", listens.clone()));
    let _ = drain(&mut listens.host, 1);
    all.push(("SYN-RECEIVED, SYN,ACK sent", listens.clone()));
    row_send(&mut listens.host, 0, &[1; 100]).unwrap();
    all.push(("SYN-RECEIVED, octets queued", listens));

    let mut dials = World::opening(true);
    all.push(("SYN-SENT, before any poll", dials.clone()));
    let mut queued = dials.clone();
    row_send(&mut queued.host, 0, &[1; 100]).unwrap();
    all.push(("SYN-SENT, octets queued", queued));
    let _ = drain(&mut dials.host, 1);
    assert_eq!(dials.state(), State::SynSent);
    all.push(("SYN-SENT, SYN sent", dials));

    let quiet = World::established();
    all.push(("ESTABLISHED", quiet.clone()));
    let mut unsent = quiet.clone();
    row_send(&mut unsent.host, 0, &vec![1; 60000]).unwrap();
    all.push(("ESTABLISHED, octets to send", unsent.clone()));
    let _ = drain(&mut unsent.host, 1);
    all.push(("ESTABLISHED, octets in flight", unsent));
    let mut unread = quiet.clone();
    row_send(&mut unread.peer, 0, &[2; 100]).unwrap();
    unread.settle();
    all.push(("ESTABLISHED, octets unread", unread.clone()));
    for (name, world) in [
        ("CLOSE-WAIT", &quiet),
        ("CLOSE-WAIT, octets unread", &unread),
    ] {
        let mut world = world.clone();
        world.peer_closes();
        world.settle();
        assert_eq!(world.state(), State::CloseWait);
        all.push((name, world));
    }
    all
}

#[test]
fn release_does_what_close_does() {
    for (name, world) in open() {
        let (mut closed, mut released) = (world.clone(), world);
        assert_eq!(closed.call(close), TcpHostAnswer::Taken, "{name}");
        assert_eq!(released.call(release), TcpHostAnswer::Taken, "{name}");
        assert_eq!(released.state(), closed.state(), "{name}");
        assert_eq!(released.reports(), closed.reports(), "{name}");
        for writes in [false, true] {
            let (closed, released) = (closed.clone().later(writes), released.clone().later(writes));
            assert_eq!(released, closed, "{name}, the peer writes: {writes}");
        }
    }
}

/// After CLOSE a RELEASE sends nothing of its own. Where the CLOSE deleted the
/// connection, in LISTEN and SYN-SENT, the name is gone.
#[test]
fn release_after_close_sends_nothing_more() {
    for (name, mut closed) in open() {
        assert_eq!(closed.call(close), TcpHostAnswer::Taken, "{name}");
        let mut released = closed.clone();
        let answer = if closed.state() == State::Closed {
            GONE
        } else {
            TcpHostAnswer::Taken
        };
        assert_eq!(released.call(release), answer, "{name}");
        assert_eq!(released.state(), closed.state(), "{name}");
        for writes in [false, true] {
            let (closed, released) = (closed.clone().later(writes), released.clone().later(writes));
            assert_eq!(released, closed, "{name}, the peer writes: {writes}");
        }
    }
}

/// After ABORT the name is gone, and a RELEASE of it changes nothing.
#[test]
fn release_after_abort_is_refused() {
    for (name, mut aborted) in open() {
        assert_eq!(
            aborted.call(|name| TcpHostCall::Abort { name }),
            TcpHostAnswer::Taken,
            "{name}"
        );
        let mut released = aborted.clone();
        assert_eq!(released.call(release), GONE, "{name}");
        assert_eq!(released.later(true), aborted.later(true), "{name}");
    }
}
