//! What a SACK block reports after a retransmission timeout is not sent
//! again (RFC 2018 section 5: "the data sender will skip that segment during
//! any later retransmission"), and what one reported before it is (section
//! 5.1: the data sender "MUST ignore prior SACK information"). In loss
//! recovery reported text does not go again either.

use crate::common::two_hosts::{PLACES, World, address};
use crate::common::{B_TO_A, F_ACK, F_SYN, bytes_of, made_rows, seq_of, text_len};
use fictionet_core::{Address, layer::Layer};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::runs_for;
use fictionet_proto_tcp::segment::{Outgoing, Permitted, SackBlock, Summary};

/// Host 0 with a connection whose peer takes segments of 64 octets and agreed
/// SACK. Offsets count from its first octet of text.
struct Sender {
    w: World,
    name: TcpName,
    /// The peer's next segment.
    peer: Outgoing,
    first: u32,
}

impl Sender {
    /// 256 octets went in four segments.
    fn four_segments() -> Self {
        let mut s = Self::open(World::new(1204));
        assert_eq!(s.w.send(0, s.name, &[7; 256], false), TcpHostAnswer::Taken);
        assert_eq!(s.goes(), [(0, 64), (64, 64), (128, 64), (192, 64)]);
        s
    }

    fn open(mut w: World) -> Self {
        let open = TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(address(0)),
            local_port: 10000,
            remote_address: Address::v4(address(1)),
            remote_port: 80,
        };
        let TcpHostAnswer::Named(name) = w.call(0, open) else {
            panic!("the OPEN is taken")
        };
        let syn = w.send_one(0).expect("the SYN");
        let first = seq_of(&syn).wrapping_add(1);
        let peer = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: 5000,
            acknowledgment: first,
            flags: F_SYN | F_ACK,
            window: 4000,
            urgent: 0,
            options: Summary {
                mss: Some(64),
                sack_permitted: Permitted::Yes,
                ..Summary::absent()
            },
        };
        let _ = w.arrive(0, &bytes_of(&B_TO_A, &peer, &[]));
        while w.send_one(0).is_some() {}
        let peer = Outgoing {
            sequence: 5001,
            flags: F_ACK,
            options: Summary::absent(),
            ..peer
        };
        Self {
            w,
            name,
            peer,
            first,
        }
    }

    /// The offset and the length of every segment that goes now.
    fn goes(&mut self) -> Vec<(u32, usize)> {
        std::iter::from_fn(|| self.w.send_one(0))
            .map(|s| (seq_of(&s).wrapping_sub(self.first), text_len(&s)))
            .collect()
    }

    /// The retransmission timer expires, and the first segment goes again.
    fn timeout(&mut self) {
        self.w.now = Layer::wake(&self.w.hosts[0]);
        assert_eq!(self.goes(), [(0, 64)]);
        self.w.now += 10;
    }

    /// The peer acknowledges the octets below `to` and reports `block`.
    fn acknowledges(&mut self, to: u32, block: (u32, u32)) {
        self.peer.acknowledgment = self.first.wrapping_add(to);
        self.peer.options.sack_len = 1;
        self.peer.options.sack[0] = SackBlock {
            left: self.first.wrapping_add(block.0),
            right: self.first.wrapping_add(block.1),
        };
        let _ = self.w.arrive(0, &bytes_of(&B_TO_A, &self.peer, &[]));
    }
}

#[test]
fn text_reported_after_the_timeout_does_not_go_again() {
    let mut s = Sender::four_segments();
    s.timeout();
    s.acknowledges(128, (192, 256));
    assert_eq!(s.goes(), [(128, 64)]);
}

#[test]
fn the_next_segment_starts_past_reported_text() {
    let mut s = Sender::four_segments();
    s.timeout();
    s.acknowledges(32, (64, 96));
    assert_eq!(s.goes(), [(96, 32)]);
}

#[test]
fn text_reported_before_the_timeout_goes_again() {
    let mut s = Sender::four_segments();
    s.acknowledges(0, (192, 256));
    s.timeout();
    s.w.now += 1;
    s.peer.options = Summary::absent();
    s.peer.acknowledgment = s.first.wrapping_add(128);
    let _ = s.w.arrive(0, &bytes_of(&B_TO_A, &s.peer, &[]));
    assert_eq!(s.goes(), [(128, 64), (192, 64)]);
}

/// The host keeps one run of reported text. The ACK that acknowledges it
/// frees its place for the block the same ACK carries.
#[test]
fn a_place_the_ack_frees_holds_its_own_block() {
    let mut s = Sender::four_segments();
    s.timeout();
    s.acknowledges(0, (64, 128));
    assert_eq!(s.goes(), []);
    s.acknowledges(128, (192, 256));
    assert_eq!(s.goes(), [(128, 64)]);
}

/// The peer reports the octets past 288 and drops them again, so the first
/// timeout sends only 256..288 again. At the second one the octet at 288 has
/// not gone again by the timer, and ssthresh falls to half of the 480 octets
/// in flight (RFC 5681 section 3.1): 240. Slow start ends there, and the round
/// trip after it adds one segment.
#[test]
fn text_the_timer_left_out_lowers_ssthresh_at_the_next_timeout() {
    let mut w = World::new(1204);
    w.hosts[0] = made_rows(PLACES, 4096, 1204);
    let mut s = Sender::open(w);
    assert_eq!(s.w.send(0, s.name, &[7; 2048], false), TcpHostAnswer::Taken);
    s.goes();
    for to in [64, 128, 192, 256] {
        s.w.now += 10;
        s.acknowledges(to, (0, 0));
        s.goes();
    }
    s.w.now += 10;
    s.peer.window = 32;
    s.acknowledges(256, (0, 0));
    assert_eq!(s.goes(), []);
    s.w.now = Layer::wake(&s.w.hosts[0]);
    assert_eq!(s.goes(), [(256, 32)]);
    s.w.now += 10;
    s.peer.window = 4000;
    s.acknowledges(256, (288, 304));
    s.goes();
    s.w.now += 10;
    s.acknowledges(288, (0, 0));
    s.goes();
    s.w.now = Layer::wake(&s.w.hosts[0]);
    assert_eq!(s.goes(), [(288, 64)]);
    let mut end = 0;
    for to in [352, 416, 464, 528, 592] {
        s.w.now += 10;
        s.acknowledges(to, (0, 0));
        end = s.goes().last().map_or(end, |(at, len)| at + *len as u32);
    }
    assert_eq!(end - 592, 304);
}

/// The runs of reported text a sender with `places` places holds, as offsets.
struct Reported {
    places: usize,
    una: u32,
    runs: Vec<(u32, u32)>,
}

impl Reported {
    /// An ACK of the octets below `to` with one block, `max` octets sent. A
    /// run that starts at or below SND.UNA goes: the peer has acknowledged it,
    /// or says now that it lacks an octet of it.
    fn acknowledged(&mut self, to: u32, block: (u32, u32), max: u32) {
        self.una = self.una.max(to);
        self.runs.retain(|r| r.0 > self.una);
        let (left, right) = block;
        if left <= self.una || right <= left || right > max {
            return;
        }
        let (near, apart): (Vec<_>, Vec<_>) =
            self.runs.iter().partition(|r| r.0 <= right && left <= r.1);
        if near.is_empty() && apart.len() == self.places {
            return;
        }
        let join = |a: (u32, u32), b: &(u32, u32)| (a.0.min(b.0), a.1.max(b.1));
        self.runs = apart;
        self.runs.push(near.iter().fold(block, join));
    }
}

/// A peer that acknowledges and reports what it likes, with windows that
/// close and open: no segment carries text of a run held since the last
/// timeout, in loss recovery or outside it.
#[test]
fn no_segment_carries_reported_text() {
    let mut again = 0;
    for seed in 1..=400 {
        let bytes = 4096;
        let mut w = World::new(seed);
        w.hosts[0] = made_rows(PLACES, bytes, seed);
        let mut s = Sender::open(w);
        let mut held = Reported {
            places: runs_for(bytes),
            una: 0,
            runs: Vec::new(),
        };
        let mut max = 0;
        for _ in 0..200 {
            match s.w.below(8) {
                0 => {
                    let _ = s.w.send(0, s.name, &[7; 512], false);
                }
                1 => {
                    s.w.now = Layer::wake(&s.w.hosts[0]).min(s.w.now + 120_000);
                    held.runs.clear();
                }
                _ => {
                    let timer = Layer::wake(&s.w.hosts[0]);
                    s.w.now = (s.w.now + s.w.below(3)).min(timer - 1).max(s.w.now);
                    let ahead = u64::from((max - held.una) / 32 + 1);
                    let to = match s.w.below(3) {
                        0 => (held.una + 32 * s.w.below(ahead) as u32).min(max),
                        _ => held.una,
                    };
                    let left = held.una + 32 * s.w.below(ahead) as u32;
                    let block = (left, left + 32 * (1 + s.w.below(5) as u32));
                    s.peer.window = [0, 100, 4000, 4000][s.w.below(4) as usize];
                    s.acknowledges(to, block);
                    held.acknowledged(to, block, max);
                }
            }
            for (at, len) in s.goes().into_iter().filter(|(_, len)| *len > 0) {
                let end = at + len as u32;
                assert!(
                    held.runs.iter().all(|r| end <= r.0 || r.1 <= at),
                    "seed {seed}: {at}..{end} goes with {:?} reported, SND.UNA {}",
                    held.runs,
                    held.una
                );
                again += u32::from(at < max);
                max = max.max(end);
            }
        }
    }
    assert!(again > 1000, "{again} segments went again");
}
