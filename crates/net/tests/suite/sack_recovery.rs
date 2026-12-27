//! RFC 6675 section 5: in loss recovery "(B) Upon receipt of an ACK that does not cover RecoveryPoint, the
//! following actions MUST be taken": the scoreboard is updated, and "(C) If cwnd - pipe >= 1 SMSS, the sender
//! SHOULD transmit one or more segments". An ACK with text or a FIN is such an ACK.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, FIN, Host, ISS, SYN, Segment, from_peer};
use fictionet_net::TcpStream;

const MSS: u32 = 200;

/// A host whose peer takes segments of `MSS` octets and sends SACK blocks.
struct Sender {
    host: Host,
    stream: TcpStream,
    port: u16,
    /// The peer's next number.
    seq: u32,
    /// The number of the first octet that was not acknowledged at the start.
    una: u32,
    now: i64,
}

impl Sender {
    /// Connected, and the congestion window open for ten segments.
    fn new() -> Self {
        let mut host = Host::new();
        let stream = host.dial();
        let (port, syn) = host.poll(0).remove(0);
        let mut sender = Self {
            host,
            stream,
            port,
            seq: ISS,
            una: syn.seq.wrapping_add(1),
            now: 0,
        };
        let options = [&[2, 4][..], &(MSS as u16).to_be_bytes(), &[4, 2, 1, 1]].concat();
        sender.arrives(sender.una, SYN | ACK, &options, b"");
        assert_eq!(sender.poll(), []);
        for count in [4, 8] {
            assert_eq!(sender.sends(count).len(), count);
            for _ in 0..count {
                sender.una = sender.una.wrapping_add(MSS);
                sender.arrives(sender.una, ACK, &[], b"");
            }
            assert_eq!(sender.poll(), []);
        }
        sender
    }

    /// The peer sends a segment.
    fn arrives(&mut self, ack: u32, flags: u8, options: &[u8], text: &[u8]) {
        let segment = Segment {
            seq: self.seq,
            ack,
            flags,
            window: 4000,
            text: text.to_vec(),
        };
        self.seq += text.len() as u32 + u32::from(flags & (SYN | FIN) != 0);
        self.host
            .wire
            .rx
            .push(from_peer(self.port, &segment, options));
    }

    /// The peer has the segments `from..to`, and none before `from`.
    fn has(&mut self, from: u32, to: u32, flags: u8, text: &[u8]) {
        let mut options = vec![1, 1, 5, 10];
        for at in [from, to] {
            options.extend(self.una.wrapping_add(at * MSS).to_be_bytes());
        }
        self.arrives(self.una, ACK | flags, &options, text);
    }

    /// The segments of text that go in a poll, numbered from `una`.
    fn poll(&mut self) -> Vec<u32> {
        self.now += 1;
        let sent = self.host.poll(self.now);
        sent.iter()
            .filter(|(_, segment)| !segment.text.is_empty())
            .map(|(_, segment)| segment.seq.wrapping_sub(self.una) / MSS)
            .collect()
    }

    fn sends(&mut self, count: usize) -> Vec<u32> {
        let text = vec![7; count * MSS as usize];
        let taken = self.host.net.tcp_mut(&self.stream).send(&text).unwrap();
        assert_eq!(taken, text.len());
        self.poll()
    }
}

/// Of ten segments the first two are lost. The ACK of each of the others has a SACK block, and what `with` gives for
/// it. Gives what goes after each ACK.
fn after_two_losses(with: fn(u32) -> (u8, &'static [u8])) -> Vec<(u32, Vec<u32>)> {
    let mut sender = Sender::new();
    assert_eq!(sender.sends(10), (0..10).collect::<Vec<_>>());
    let mut again = Vec::new();
    for arrived in 1..=8 {
        let (flags, text) = with(arrived);
        sender.has(2, 2 + arrived, flags, text);
        again.push((arrived, sender.poll()));
    }
    again.retain(|(_, sent)| !sent.is_empty());
    again
}

/// The third ACK starts loss recovery, and the fifth leaves room for a segment: half of the ten.
fn both_again() -> Vec<(u32, Vec<u32>)> {
    vec![(3, vec![0]), (5, vec![1])]
}

#[test]
fn acks_send_both_lost_segments_again() {
    assert_eq!(after_two_losses(|_| (0, b"")), both_again());
}

#[test]
fn acks_with_text_send_both_lost_segments_again() {
    let with = |arrived| (0, &b"z"[..usize::from(arrived > 3)]);
    assert_eq!(after_two_losses(with), both_again());
}

#[test]
fn an_ack_with_a_fin_sends_the_second_lost_segment_again() {
    let with = |arrived| (if arrived == 5 { FIN } else { 0 }, &b""[..]);
    assert_eq!(after_two_losses(with), both_again());
}

/// Of 16 segments the first is lost, and two more wait for room. What goes after each ACK that has `text`.
fn after_one_loss(text: &'static [u8]) -> Vec<Vec<u32>> {
    let mut sender = Sender::new();
    assert_eq!(sender.sends(18), (0..16).collect::<Vec<_>>());
    (1..=3)
        .map(|arrived| {
            sender.has(1, 1 + arrived, 0, text);
            sender.poll()
        })
        .collect()
}

/// RFC 3042 section 2: new data goes "upon the arrival of the first two consecutive duplicate ACKs". RFC 6675
/// section 2 counts an ACK with new SACK blocks as a duplicate "even if it carries new data".
#[test]
fn the_first_two_acks_with_new_sack_blocks_send_new_text() {
    let new_text_twice = [vec![16], vec![17], vec![0]];
    assert_eq!(after_one_loss(b""), new_text_twice);
    assert_eq!(after_one_loss(b"z"), new_text_twice);
}
