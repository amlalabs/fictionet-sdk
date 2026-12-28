//! A host against a peer whose segments the test writes, with the numbers
//! read off the host's own segments.

use fictionet_core::Address;
use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};
use fictionet_proto_tcp::tcp::flags::{ACK, ECE, SYN};

use crate::end::{End, LOCAL_PORT, PEER_PORT, Sent};
use crate::heap::{Heap, made};
use crate::wire;

/// The most text of one segment to the peer, its MSS option.
pub const MSS: u16 = 536;

const LOCAL: [u8; 4] = [10, 0, 0, 1];
const PEER: [u8; 4] = [10, 0, 0, 2];
const IP_HEADER: usize = 20;

/// Later than any time of these tests, in milliseconds: a host that asks to
/// be called again and again and sends nothing fails its test.
pub const DAY: u64 = 86_400_000;

/// How a connection is opened.
#[derive(Clone, Copy)]
pub struct Open {
    /// Octets of the host's buffers.
    pub bytes: usize,
    pub timestamps: bool,
    pub ecn: bool,
    /// The peer's MSS option.
    pub mss: u16,
    /// The peer's Window Scale option.
    pub scale: Option<u8>,
    /// The window of the peer's SYN,ACK.
    pub window: u16,
}

impl Default for Open {
    fn default() -> Self {
        Self {
            bytes: 32_768,
            timestamps: false,
            ecn: false,
            mss: MSS,
            scale: None,
            window: 32_768,
        }
    }
}

/// A segment of the peer, at its next octet unless `ahead`.
#[derive(Clone, Copy)]
pub struct Says<'a> {
    /// How far past the peer's next octet it starts.
    pub ahead: u32,
    pub flags: u8,
    pub ack: u32,
    pub window: u16,
    pub text: &'a [u8],
}

/// The host, its connection open, and what its peer knows.
pub struct Peer {
    pub end: End<Heap>,
    /// The next octet the peer sends.
    pub next: u32,
    /// The host's port and the peer's.
    ports: (u16, u16),
    /// The host's last `TSval`, with Timestamps on.
    stamp: Option<u32>,
}

impl Peer {
    /// A connection the host opened at time 1, and the sequence number of
    /// its first octet of text. No Nagle algorithm.
    pub fn open(open: Open) -> (Self, u32) {
        let (local, peer) = (Address::V4(LOCAL), Address::V4(PEER));
        let mut end = End::connects(made(open.bytes, 616), 1, local, peer);
        end.set(1, TcpSetting::Timestamps(open.timestamps));
        end.set(1, TcpSetting::Ecn(open.ecn));
        end.set(1, TcpSetting::Nagle(false));
        end.set(1, TcpSetting::Reports(true));
        let syn = &end.sends(1)[0];
        let first = syn.end().wrapping_add(1);
        let mut it = Self {
            end,
            next: 5000,
            ports: (LOCAL_PORT, PEER_PORT),
            stamp: syn.stamp,
        };
        let says = Says {
            ahead: 0,
            flags: if open.ecn { SYN | ACK | ECE } else { SYN | ACK },
            ack: first,
            window: open.window,
            text: &[],
        };
        let options = Summary {
            mss: Some(open.mss),
            window_scale: open.scale,
            ..Summary::absent()
        };
        it.says_with(1, says, options);
        it.next += 1;
        assert_eq!(it.end.sends(1).len(), 1, "the ACK of the SYN");
        (it, first)
    }

    /// The peer opens a connection to `end`, which listens, at `now`.
    pub fn accepted(end: End<Heap>, now: u64) -> (Self, u32) {
        let mut it = Self {
            end,
            next: 5000,
            ports: (PEER_PORT, LOCAL_PORT),
            stamp: None,
        };
        let says = Says {
            ahead: 0,
            flags: SYN,
            ack: 0,
            window: 32_768,
            text: &[],
        };
        let options = Summary {
            mss: Some(MSS),
            ..Summary::absent()
        };
        it.says_with(now, says, options);
        it.next += 1;
        let first = it.hears_one(now).end().wrapping_add(1);
        it.tells(now, first, 32_768);
        it.end.set(now, TcpSetting::Nagle(false));
        it.hears_nothing(now);
        (it, first)
    }

    fn says_with(&mut self, now: u64, says: Says<'_>, options: Summary) {
        let network = Network::V4 {
            source: u32::from_be_bytes(PEER),
            destination: u32::from_be_bytes(LOCAL),
        };
        let timestamps = self.stamp.map(|echo| Timestamps {
            value: now as u32,
            echo,
        });
        let outgoing = Outgoing {
            source_port: self.ports.1,
            destination_port: self.ports.0,
            sequence: self.next.wrapping_add(says.ahead),
            acknowledgment: says.ack,
            flags: says.flags,
            window: says.window,
            urgent: 0,
            options: Summary {
                timestamps,
                ..options
            },
        };
        let header = segment::encode(&network, &outgoing, says.text).expect("fits");
        let mut packet = vec![0; IP_HEADER];
        packet.extend(&header.bytes[..usize::from(header.len)]);
        packet.extend(says.text);
        let len = packet.len() - IP_HEADER;
        wire::ip_header(&mut packet, Address::V4(PEER), Address::V4(LOCAL), 0, len);
        self.end.takes_packet(now, &packet, IP_HEADER);
    }

    pub fn says(&mut self, now: u64, says: Says<'_>) {
        self.says_with(now, says, Summary::absent());
    }

    /// The peer says: everything up to `ack` arrived, `window` is free.
    pub fn tells(&mut self, now: u64, ack: u32, window: u16) {
        let says = Says {
            ahead: 0,
            flags: ACK,
            ack,
            window,
            text: &[],
        };
        self.says(now, says);
    }

    /// An ACK from a port of the peer's that has no connection.
    pub fn stranger(&mut self, now: u64) {
        let ours = self.ports;
        self.ports = (ours.0, ours.1 + 1);
        self.tells(now, 1, 0);
        self.ports = ours;
    }

    /// `tells` with ECN-Echo.
    pub fn echoes(&mut self, now: u64, ack: u32, window: u16) {
        let says = Says {
            ahead: 0,
            flags: ACK | ECE,
            ack,
            window,
            text: &[],
        };
        self.says(now, says);
    }

    /// The peer sends `text`, everything up to `ack` arrived, its window
    /// closed.
    pub fn sends_text(&mut self, now: u64, ack: u32, text: &[u8]) {
        let says = Says {
            ahead: 0,
            flags: ACK,
            ack,
            window: 0,
            text,
        };
        self.says(now, says);
        self.next = self.next.wrapping_add(text.len() as u32);
    }

    /// Every segment of the host at `now`.
    pub fn hears(&mut self, now: u64) -> Vec<Sent> {
        let sent = self.end.sends(now);
        if let Some(last) = sent.last() {
            self.stamp = last.stamp;
        }
        sent
    }

    /// The one segment of the host at `now`.
    pub fn hears_one(&mut self, now: u64) -> Sent {
        let mut sent = self.hears(now);
        assert_eq!(sent.len(), 1, "one segment at {now}: {sent:?}");
        sent.remove(0)
    }

    pub fn hears_nothing(&mut self, now: u64) {
        let sent = self.hears(now);
        assert!(sent.is_empty(), "{now}: {sent:?}");
    }

    /// The times of the host's next `n` segments, and when the connection
    /// was gone, if it was. The peer answers each at `una` with its window
    /// closed when `answers`.
    pub fn times(&mut self, una: u32, n: usize, answers: bool) -> (Vec<u64>, Option<u64>) {
        let mut at = Vec::new();
        while at.len() < n {
            let now = self.end.wake();
            assert!(now < DAY, "a closed window is probed: next call at {now}");
            let sent = self.hears(now);
            if self.end.state().is_none() {
                return (at, Some(now));
            }
            if !sent.is_empty() {
                at.push(now);
                if answers {
                    self.tells(now + 1, una, 0);
                    self.hears_nothing(now + 1);
                }
            }
        }
        (at, None)
    }
}

/// What waits behind the closed window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Waits {
    Text,
    Fin,
}

/// The peer took 100 octets and closed its window at 20; `waits` waits. The
/// host and SND.UNA.
pub fn closed(waits: Waits) -> (Peer, u32) {
    closed_on(Open::default(), waits)
}

/// `closed` on a connection opened as `open` says.
pub fn closed_on(open: Open, waits: Waits) -> (Peer, u32) {
    let (mut p, first) = Peer::open(open);
    p.end.send(&[7; 100]);
    assert_eq!(p.hears_one(10).text, 100);
    let una = first.wrapping_add(100);
    p.tells(20, una, 0);
    match waits {
        Waits::Text => p.end.send(&[8; 4000]),
        Waits::Fin => p.end.close(20),
    }
    p.hears_nothing(20);
    (p, una)
}
