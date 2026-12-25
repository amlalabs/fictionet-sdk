//! A read by place moves the clock to its own time, and the wake follows
//! (`PlaceCallsOk` of the layer's acceptance).

use crate::common::two_hosts::{World, address};
use crate::common::{B_TO_A, F_ACK, F_FIN, F_SYN, bytes_of, seq_of};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState};
use fictionet_proto_tcp::segment::{Outgoing, Summary};

/// The host 0, connected to a peer the test writes.
struct Run {
    w: World,
    name: TcpName,
    /// The peer's next sequence number, and what it acknowledges.
    seq: u32,
    ack: u32,
}

impl Run {
    fn set(&mut self, setting: TcpSetting) {
        let name = self.name;
        let answer = self.w.call(0, TcpHostCall::Set { name, setting });
        assert_eq!(answer, TcpHostAnswer::Taken);
    }

    /// A segment of the peer arrives.
    fn peer_sends(&mut self, flags: u8, window: u16, text: &[u8]) {
        let out = Outgoing {
            source_port: 80,
            destination_port: 1000,
            sequence: self.seq,
            acknowledgment: self.ack,
            flags,
            window,
            urgent: 0,
            options: Summary::absent(),
        };
        let _ = self.w.arrive(0, &bytes_of(&B_TO_A, &out, text));
        let controls = u32::from(flags & F_SYN != 0) + u32::from(flags & F_FIN != 0);
        self.seq = self.seq.wrapping_add(text.len() as u32 + controls);
    }

    /// The host opens at 1; the peer answers `rtt` later.
    fn open(rtt: u64, window: u16, before: &[TcpSetting]) -> Self {
        Self::answered(rtt, window, F_SYN | F_ACK, before)
    }

    /// As `open`, with the flags of the peer's answer.
    fn answered(rtt: u64, window: u16, flags: u8, before: &[TcpSetting]) -> Self {
        let mut w = World::new(7);
        let call = TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(address(0)),
            local_port: 1000,
            remote_address: Address::v4(address(1)),
            remote_port: 80,
        };
        let TcpHostAnswer::Named(name) = w.call(0, call) else {
            panic!("the OPEN is taken")
        };
        let mut run = Self {
            w,
            name,
            seq: 5000,
            ack: 0,
        };
        for s in before {
            run.set(*s);
        }
        let syn = run.w.send_one(0).expect("the SYN");
        run.ack = seq_of(&syn).wrapping_add(1);
        run.w.now += rtt;
        run.peer_sends(flags, window, &[]);
        let _ = run.all();
        assert_eq!(run.state(), Some(TcpState::Established));
        run
    }

    fn state(&self) -> Option<TcpState> {
        self.w.hosts[0].row_state(0)
    }

    fn send(&mut self, count: usize) {
        let name = self.name;
        let answer = self.w.send(0, name, &vec![7; count], false);
        assert_eq!(answer, TcpHostAnswer::Taken);
    }

    /// Every segment the host has at this time.
    fn all(&mut self) -> Vec<Vec<u8>> {
        core::iter::from_fn(|| self.w.send_one(0)).collect()
    }

    /// `prepare` has no segment, and nothing waits below.
    fn quiet(&mut self) {
        let now = self.w.now;
        assert!(Layer::prepare(&mut self.w.hosts[0], now).is_none());
        assert!(!self.w.hosts[0].waits_below());
    }

    /// The host has one segment, and the layer below puts it off.
    fn put_off(&mut self) {
        let now = self.w.now;
        let host = &mut self.w.hosts[0];
        assert!(Layer::prepare(host, now).is_some());
        Layer::deferred(host, now);
        assert!(Layer::prepare(host, now).is_none());
        assert!(host.waits_below());
    }

    fn wake(&self) -> u64 {
        Layer::wake(&self.w.hosts[0])
    }
}

/// Ten ready octets are read by place at `now`, and no window update is owed.
/// The wake before the read and the wake after it.
fn wakes_of_read(r: &mut Run, now: u64) -> (u64, u64) {
    let before = r.wake();
    let read = r.w.hosts[0].read_recv_at(now, 0, &mut [0; 10]);
    assert_eq!(read, Ok((10, false)));
    (before, r.wake())
}

/// A read by place moves the clock, and a segment the layer below put off at an
/// earlier clock is due at once: the wake comes sooner though the read leaves
/// nothing owed (`PlaceCallsOk` asks `waitsBelow` for this).
#[test]
fn a_read_at_a_later_time_makes_a_put_off_segment_due() {
    for (now, after) in [(5, 1005), (6, 0)] {
        let mut r = Run::open(0, 4000, &[]);
        r.w.now = 5;
        r.peer_sends(F_ACK, 4000, &[7; 10]);
        let _ = r.all();
        r.send(100);
        r.put_off();
        assert_eq!(wakes_of_read(&mut r, now), (1005, after), "read at {now}");
    }
}

/// In FIN-WAIT-2 no timer runs. From the middle of the clock's range on the
/// host wakes at `u64::MAX - 1` for such a connection, so a read by place that
/// moves the clock there brings the wake forward with nothing put off or owed
/// (`PlaceCallsOk` asks for a time below `u64::MAX / 2` for this).
#[test]
fn a_read_in_the_last_half_of_the_clock_brings_the_wake_forward() {
    const HALF: u64 = u64::MAX / 2;
    for (now, after) in [(HALF - 1, u64::MAX), (HALF, u64::MAX - 1)] {
        let mut r = Run::open(0, 4000, &[]);
        let name = r.name;
        let answer = r.w.call(0, TcpHostCall::Close { name });
        assert_eq!(answer, TcpHostAnswer::Taken);
        assert_eq!(r.all().len(), 1);
        r.ack = r.ack.wrapping_add(1);
        r.peer_sends(F_ACK, 4000, &[7; 10]);
        let _ = r.all();
        r.quiet();
        assert_eq!(r.state(), Some(TcpState::FinWait2));
        assert_eq!(wakes_of_read(&mut r, now), (u64::MAX, after), "at {now}");
    }
}
