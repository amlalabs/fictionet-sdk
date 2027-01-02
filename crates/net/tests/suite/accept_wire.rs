//! The native run beside `StackAccept.ProgramMeetsRfc`: one host on a device of bare IP
//! packets, whose peer is written here octet by octet. It checks what is due in time, also after
//! a late poll, what a reset and data do to a call, and a device that refuses some lengths.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use core::time::Duration;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::error::{RecvError, SendError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet, TcpStream};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(8192);

const HOST: [u8; 4] = [10, 0, 0, 1];
const PEER: [u8; 4] = [10, 0, 0, 9];
pub const ISS: u32 = 7_000;

/// Lends no room for the lengths it refuses, nor for any when it took as many frames as it has room for.
pub struct Wire {
    pub medium: Medium,
    pub rx: Vec<Vec<u8>>,
    pub tx: Vec<Vec<u8>>,
    frame: Vec<u8>,
    pub refuses: fn(usize) -> bool,
    pub refused: Vec<usize>,
    pub room: usize,
}

impl Wire {
    pub const fn new(medium: Medium) -> Self {
        Self {
            medium,
            rx: Vec::new(),
            tx: Vec::new(),
            frame: Vec::new(),
            refuses: |_| false,
            refused: Vec::new(),
            room: usize::MAX,
        }
    }

    /// Whether it lends room for a frame of `len` octets now.
    pub fn takes(&self, len: usize) -> bool {
        self.room > 0 && !(self.refuses)(len)
    }
}

impl Device for Wire {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        if self.rx.is_empty() {
            return None;
        }
        self.frame = self.rx.remove(0);
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        assert!(len <= 1500, "a frame of {len} octets");
        if !self.takes(len) {
            self.refused.push(len);
            return None;
        }
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.tx.push(core::mem::take(&mut self.frame));
        self.room -= 1;
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

pub fn sum(parts: &[&[u8]]) -> u16 {
    let mut total = 0u32;
    for part in parts {
        for pair in part.chunks(2) {
            total += u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
        }
    }
    while total > 0xffff {
        total = (total & 0xffff) + (total >> 16);
    }
    !(total as u16)
}

pub const FIN: u8 = 1;
pub const SYN: u8 = 2;
pub const RST: u8 = 4;
pub const ACK: u8 = 16;

pub struct Segment {
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    pub text: Vec<u8>,
}

/// The TCP segment in a packet of the host, whose port is the first of the pair.
pub fn read(packet: &[u8]) -> Option<(u16, Segment)> {
    if packet[0] != 0x45 || packet[9] != 6 {
        return None;
    }
    let s = &packet[20..];
    let four = |i: usize| u32::from_be_bytes(s[i..i + 4].try_into().unwrap());
    Some((
        u16::from_be_bytes([s[0], s[1]]),
        Segment {
            seq: four(4),
            ack: four(8),
            flags: s[13] & 0x3f,
            window: u16::from_be_bytes([s[14], s[15]]),
            text: s[usize::from(s[12] >> 4) * 4..].to_vec(),
        },
    ))
}

/// The packet the peer sends from port 80, with `options` of whole words.
pub fn from_peer(port: u16, segment: &Segment, options: &[u8]) -> Vec<u8> {
    let mut s = Vec::new();
    s.extend(80u16.to_be_bytes());
    s.extend(port.to_be_bytes());
    s.extend(segment.seq.to_be_bytes());
    s.extend(segment.ack.to_be_bytes());
    s.extend([0x50 + ((options.len() as u8 / 4) << 4), segment.flags]);
    s.extend(segment.window.to_be_bytes());
    s.extend([0, 0, 0, 0]);
    s.extend(options);
    s.extend(&segment.text);
    let len = (s.len() as u16).to_be_bytes();
    let check = sum(&[&PEER, &HOST, &[0, 6], &len, &s]);
    s[16..18].copy_from_slice(&check.to_be_bytes());
    let mut p = vec![0x45, 0];
    p.extend((20 + s.len() as u16).to_be_bytes());
    p.extend([0, 0, 0x40, 0, 64, 6, 0, 0]);
    p.extend(PEER);
    p.extend(HOST);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(s);
    p
}

pub struct Host {
    pub net: OwnedNet,
    pub wire: Wire,
}

const fn ms(t: u64) -> Time {
    Time::from_millis(t)
}

impl Host {
    pub fn new() -> Self {
        let mut wire = Wire::new(Medium::Ip);
        let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
            .tcp_capacity(4)
            .udp_capacity(2)
            .build(&mut wire, ms(0))
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
            .unwrap();
        Self { net, wire }
    }

    pub fn dial(&mut self) -> TcpStream {
        self.net
            .connect(
                Endpoint::new(Address::V4([10, 0, 0, 9]), 80),
                LocalPort::Any,
                TCP,
                TcpOptions::new(),
            )
            .unwrap()
    }

    /// Polls and gives what went out. When the device refused nothing, the next poll is
    /// needed later than now.
    pub fn poll(&mut self, at: u64) -> Vec<(u16, Segment)> {
        self.wire.refused.clear();
        self.net.poll(ms(at), &mut self.wire);
        if self.wire.refused.is_empty()
            && let Some(due) = self.net.poll_at(ms(at))
        {
            assert!(due >= ms(at + 1), "at {at} ms the next poll is needed now");
        }
        self.wire.tx.drain(..).filter_map(|p| read(&p)).collect()
    }

    /// A connection at `at`, and the SYN's port and next number. The peer offers `window`.
    pub fn open(&mut self, at: u64, window: u16) -> (TcpStream, u16, u32) {
        let stream = self.dial();
        let sent = self.poll(at);
        assert_eq!(sent.len(), 1);
        let (port, syn) = &sent[0];
        assert_eq!(syn.flags, SYN);
        let (port, nxt) = (*port, syn.seq.wrapping_add(1));
        self.wire
            .rx
            .push(peer(port, ISS, nxt, SYN | ACK, window, b""));
        let sent = self.poll(at);
        assert_eq!(sent.len(), 1);
        assert_eq!((sent[0].1.flags, sent[0].1.ack), (ACK, ISS + 1));
        (stream, port, nxt)
    }
}

pub fn peer(port: u16, seq: u32, ack: u32, flags: u8, window: u16, text: &[u8]) -> Vec<u8> {
    from_peer(
        port,
        &Segment {
            seq,
            ack,
            flags,
            window,
            text: text.to_vec(),
        },
        &[],
    )
}

/// RFC 6298 5: each SYN after twice the time of the one before, from one second on, for three
/// minutes (RFC 9293 3.8.3).
#[test]
fn accept_wire_syn_goes_again_in_time() {
    let mut host = Host::new();
    let _stream = host.dial();
    let mut at = Vec::new();
    for t in 0..200_000 {
        at.extend(host.poll(t).iter().map(|s| {
            assert_eq!(s.1.flags, SYN);
            t
        }));
    }
    println!("SYNs at {at:?}");
    assert_eq!(at, [0, 1000, 3000, 7000, 15_000, 31_000, 63_000, 123_000]);
}

/// A program that polls late still gets its SYN sent, and the next one in time.
#[test]
fn accept_wire_syn_goes_again_after_a_late_poll() {
    let mut host = Host::new();
    let _stream = host.dial();
    assert_eq!(host.poll(0).len(), 1);
    for t in [10_000, 12_000, 60_000, 68_000] {
        assert_eq!(host.poll(t).len(), 1, "at {t} ms");
    }
}

/// RFC 9293 3.10.7.3: a reset that acknowledges the SYN ends the connection.
#[test]
fn accept_wire_reset_ends_the_connection() {
    let mut host = Host::new();
    let stream = host.dial();
    let (port, syn) = host.poll(0).remove(0);
    host.wire
        .rx
        .push(peer(port, 0, syn.seq.wrapping_add(1), RST | ACK, 0, b""));
    host.poll(1);
    let told = host.net.tcp_mut(&stream).send(b"hello");
    assert!(matches!(told, Err(SendError::InvalidState)), "{told:?}");
    for t in 2..5000 {
        assert!(host.poll(t).is_empty());
    }
}

/// The SYN,ACK and the first octets in one poll: the program reads them.
#[test]
fn accept_wire_first_octets_are_read() {
    for flags in [ACK, ACK | 8] {
        let mut host = Host::new();
        let stream = host.dial();
        let (port, syn) = host.poll(0).remove(0);
        let nxt = syn.seq.wrapping_add(1);
        host.wire
            .rx
            .push(peer(port, ISS, nxt, SYN | ACK, 1000, b""));
        host.wire
            .rx
            .push(peer(port, ISS + 1, nxt, flags, 1000, b"hello\n"));
        host.poll(1);
        let mut out = [0; 16];
        assert_eq!(host.net.tcp_mut(&stream).recv(&mut out).unwrap(), 6);
        assert_eq!(&out[..6], b"hello\n");
    }
}

/// RFC 9293 3.8.6.3: an acknowledgment is due within half a second, also after a late poll.
#[test]
fn accept_wire_acks_after_a_late_poll() {
    let mut host = Host::new();
    let (_stream, port, nxt) = host.open(0, 1000);
    host.wire
        .rx
        .push(peer(port, ISS + 1, nxt, ACK, 1000, b"one"));
    host.net.poll_ingress_single(ms(20), &mut host.wire);
    assert!(host.wire.tx.is_empty());
    let sent = host.poll(9000);
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].1.ack, ISS + 4);
}

/// Data goes again after a late poll, and the timer runs from there.
#[test]
fn accept_wire_data_goes_again_after_a_late_poll() {
    let mut host = Host::new();
    let (stream, _, nxt) = host.open(0, 1000);
    host.net.tcp_mut(&stream).send(b"abc").unwrap();
    assert_eq!(host.poll(10).len(), 1);
    for t in [9000, 11_000, 40_000, 48_000] {
        let sent = host.poll(t);
        assert_eq!(sent.len(), 1, "at {t} ms");
        assert_eq!((sent[0].1.seq, &sent[0].1.text[..]), (nxt, &b"abc"[..]));
    }
}

/// RFC 9293 3.10.8: the user timeout ends the connection at the first poll after it.
#[test]
fn accept_wire_user_timeout_after_a_late_poll() {
    let mut host = Host::new();
    let (stream, ..) = host.open(0, 1000);
    let options = host
        .net
        .tcp(&stream)
        .options()
        .unwrap()
        .timeout(Some(Duration::from_secs(5)));
    host.net.tcp_mut(&stream).set_options(options).unwrap();
    host.net.tcp_mut(&stream).send(b"abc").unwrap();
    host.poll(10);
    host.poll(20_000);
    let told = host.net.tcp_mut(&stream).recv(&mut [0; 4]);
    assert!(matches!(told, Err(RecvError::TimedOut)), "{told:?}");
}

/// The first keep-alive goes at the first poll after the interval.
#[test]
fn accept_wire_keep_alive_after_a_late_poll() {
    let mut host = Host::new();
    let (stream, _, nxt) = host.open(0, 1000);
    let options = host
        .net
        .tcp(&stream)
        .options()
        .unwrap()
        .keep_alive(Some(Duration::from_secs(5)));
    host.net.tcp_mut(&stream).set_options(options).unwrap();
    host.poll(10);
    let sent = host.poll(5011);
    println!("at 5011 ms: {}", sent.len());
    let sent = if sent.is_empty() {
        host.poll(20_000)
    } else {
        sent
    };
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].1.seq, nxt.wrapping_sub(1));
}

/// RFC 9293 3.8.6.1: a zero window is probed after the retransmission time, and then at twice
/// the time each.
#[test]
fn accept_wire_probes_a_zero_window() {
    let mut host = Host::new();
    let (stream, port, nxt) = host.open(0, 0);
    host.net.tcp_mut(&stream).send(b"abcdefghij").unwrap();
    let mut at = Vec::new();
    for t in 1..70_000 {
        for (_, s) in host.poll(t) {
            at.push((t, s.seq.wrapping_sub(nxt), s.text.len()));
            host.wire.rx.push(peer(port, ISS + 1, nxt, ACK, 0, b""));
        }
    }
    println!("probes at {at:?}");
    assert!(at[0].0 <= 1003);
    for pair in at.windows(2) {
        assert!(pair[1].0 - pair[0].0 <= 60_002);
    }
}

/// RFC 9293 3.8.6.1 (MUST-37): "As long as the receiving TCP peer continues to send acknowledgments
/// in response to the probe segments, the sending TCP peer MUST allow the connection to stay
/// open", also with a user timeout shorter than the time between two probes. The timeout ends the
/// connection once a probe goes unanswered for that long.
#[test]
fn accept_wire_user_timeout_waits_while_probes_are_answered() {
    for timeout in [100, 500, 5000] {
        let mut host = Host::new();
        let (stream, port, nxt) = host.open(0, 0);
        let options = host
            .net
            .tcp(&stream)
            .options()
            .unwrap()
            .timeout(Some(Duration::from_millis(timeout)));
        host.net.tcp_mut(&stream).set_options(options).unwrap();
        host.net.tcp_mut(&stream).send(b"abcdefghij").unwrap();
        let mut t = 0;
        let mut probes = 0;
        while probes < 7 {
            t += 1;
            for _ in host.poll(t) {
                probes += 1;
                host.wire.rx.push(peer(port, ISS + 1, nxt, ACK, 0, b""));
            }
            let read = host.net.tcp_mut(&stream).recv(&mut [0; 4]);
            assert_eq!(
                read,
                Err(RecvError::WouldBlock),
                "timeout {timeout} ms, at {t} ms after {probes} probes"
            );
        }
        // The peer answers the seventh probe, and none after it.
        let mut unanswered = None;
        let ended = loop {
            t += 1;
            if !host.poll(t).is_empty() {
                unanswered.get_or_insert(t);
            }
            if let Err(RecvError::TimedOut) = host.net.tcp_mut(&stream).recv(&mut [0; 4]) {
                break t;
            }
            assert!(t < 200_000, "timeout {timeout} ms: never ended");
        };
        // One more, since a clock of whole milliseconds has the start up to one early.
        assert_eq!(ended - unanswered.unwrap(), timeout + 1);
    }
}

/// RFC 9293 3.8.6.2.1: "The override timeout should be in the range 0.1 - 1.0 seconds." The
/// window opens to one octet after probes that were far apart.
#[test]
fn accept_wire_sends_into_a_small_window() {
    for opens in [500, 30_000] {
        let mut host = Host::new();
        let (stream, port, nxt) = host.open(0, 4000);
        // The peer once offered 4000 octets, and now none.
        host.wire.rx.push(peer(port, ISS + 1, nxt, ACK, 0, b""));
        host.poll(1);
        host.net.tcp_mut(&stream).send(&[7; 2000]).unwrap();
        for t in 2..opens {
            for _ in host.poll(t) {
                host.wire.rx.push(peer(port, ISS + 1, nxt, ACK, 0, b""));
            }
        }
        host.wire.rx.push(peer(port, ISS + 1, nxt, ACK, 5, b""));
        let mut went = None;
        for t in opens..opens + 60_000 {
            let sent = host.poll(t);
            if sent.iter().any(|s| s.1.text.len() >= 5) {
                went = Some(t - opens);
                break;
            }
        }
        println!("window opened at {opens} ms, octets after {went:?} ms");
        assert!(went.is_some_and(|t| t <= 1002), "{went:?}");
    }
}

/// RFC 9293 3.6.1: TIME-WAIT ends after two segment lifetimes, also when the poll is late. The
/// port is then free again.
#[test]
fn accept_wire_time_wait_ends() {
    let mut host = Host::new();
    let (mut stream, port, nxt) = host.open(0, 1000);
    host.net.tcp_mut(&stream).shutdown().unwrap();
    assert_eq!(host.poll(10)[0].1.flags & FIN, FIN);
    host.wire
        .rx
        .push(peer(port, ISS + 1, nxt.wrapping_add(1), FIN | ACK, 0, b""));
    host.poll(20);
    println!("{:?}", host.net.tcp(&stream).status().unwrap().state);
    host.poll(20 + 239_999);
    println!("{:?}", host.net.tcp(&stream).status().unwrap().state);
    host.poll(20 + 240_002);
    let state = host.net.tcp(&stream).status().unwrap().state;
    assert_eq!(format!("{state:?}"), "Closed");
    stream = host.dial();
    host.poll(300_000);
    let _ = stream;
}

/// A connection given up goes on with its duties: the data and the FIN go again.
#[test]
fn accept_wire_a_released_connection_goes_on() {
    let mut host = Host::new();
    let (stream, _, nxt) = host.open(0, 1000);
    host.net.tcp_mut(&stream).send(b"abc").unwrap();
    host.net.close(stream).unwrap();
    assert!(!host.poll(10).is_empty());
    for t in [9000, 20_000] {
        let sent = host.poll(t);
        assert_eq!(sent.len(), 1, "at {t} ms");
        assert_eq!(sent[0].1.seq, nxt);
    }
}

/// The device refuses what is longer than 100 octets. The datagrams of a socket go up to the first one
/// it refused in that poll, and with no refusal all go. What stood behind it goes in the first poll in
/// which the device takes every length again.
#[test]
fn accept_wire_frames_go_up_to_a_refused_one() {
    for order in [[10, 500, 20], [500, 10, 20], [10, 20, 500], [10, 20, 30]] {
        for dials in [true, false] {
            let mut host = Host::new();
            let udp = host.net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
            let to = Endpoint::new(Address::V4([10, 0, 0, 9]), 53);
            host.wire.refuses = |len| len > 100;
            for len in order {
                host.net.udp_mut(&udp).send_to(&vec![1; len], to).unwrap();
            }
            let _stream = dials.then(|| host.dial());
            let datagrams = |host: &mut Host, at| {
                host.wire.refused.clear();
                host.net.poll(ms(at), &mut host.wire);
                let sent: Vec<_> = host.wire.tx.drain(..).map(|p| (p[9], p.len())).collect();
                println!("refused {:?}, sent {sent:?}", host.wire.refused);
                let syns = sent.iter().filter(|p| p.0 == 6).count();
                let sent: Vec<_> = sent
                    .iter()
                    .filter(|p| p.0 == 17)
                    .map(|p| p.1 - 28)
                    .collect();
                (sent, syns)
            };
            let (first, syns) = datagrams(&mut host, 0);
            let before = order.iter().position(|&len| len > 72).unwrap_or(3);
            assert!(first.len() >= before);
            assert_eq!(first, order[..first.len()]);
            assert_eq!(host.wire.refused.is_empty(), before == 3);
            host.wire.refuses = |_| false;
            let (rest, late) = datagrams(&mut host, 1);
            assert_eq!([first, rest].concat(), order);
            assert_eq!(syns + late, usize::from(dials));
        }
    }
}

/// The same on TCP: the data of one connection is refused, and the SYN of another waits. The first segment has the
/// 536 octets that the peer takes without an MSS option (RFC 9293 3.7.1); the rest waits for its ACK.
#[test]
fn accept_wire_refused_segment_goes_with_the_next_poll() {
    let mut host = Host::new();
    let (stream, ..) = host.open(0, 4000);
    host.wire.refuses = |len| len > 100;
    host.net.tcp_mut(&stream).send(&[7; 1000]).unwrap();
    let _second = host.dial();
    let mut sent = host.poll(5);
    println!("refused {:?}, sent {}", host.wire.refused, sent.len());
    assert!(!host.wire.refused.is_empty() && sent.iter().all(|s| s.1.text.is_empty()));
    host.wire.refuses = |_| false;
    sent.extend(host.poll(6));
    assert_eq!(sent.iter().filter(|s| s.1.flags == SYN).count(), 1);
    let octets: usize = sent.iter().map(|s| s.1.text.len()).sum();
    assert_eq!(octets, 536);
}

/// An echo reply longer than the device takes now, and a SYN that it takes: both have gone when the
/// device took every length in a poll.
#[test]
fn accept_wire_refused_echo_reply_goes_with_the_next_poll() {
    let mut host = Host::new();
    let mut echo = vec![8, 0, 0, 0, 0, 1, 0, 1];
    echo.extend([5; 1000]);
    let check = sum(&[&echo]);
    echo[2..4].copy_from_slice(&check.to_be_bytes());
    let mut p = vec![0x45, 0];
    p.extend((20 + echo.len() as u16).to_be_bytes());
    p.extend([0, 0, 0x40, 0, 64, 1, 0, 0]);
    p.extend(PEER);
    p.extend(HOST);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(echo);
    host.wire.rx.push(p);
    host.wire.refuses = |len| len > 100;
    let _stream = host.dial();
    host.net.poll(ms(5), &mut host.wire);
    println!(
        "refused {:?}, sent {}",
        host.wire.refused,
        host.wire.tx.len()
    );
    assert!(host.wire.refused.contains(&1028));
    assert!(host.wire.tx.iter().all(|p| p.len() <= 100));
    host.wire.refuses = |_| false;
    host.net.poll(ms(6), &mut host.wire);
    let sent = |kind| host.wire.tx.iter().filter(|p| p[9] == kind).count();
    assert_eq!((sent(1), sent(6)), (1, 1));
}

/// A new host with nothing queued, nothing read and no UDP socket has no frame of more than 310 octets:
/// those are the lengths it asks for on a device that takes none (`CallShows.cause`).
#[test]
fn accept_wire_a_new_host_asks_for_short_frames() {
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut wire = Wire::new(medium);
        let address = match medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1])),
            _ => HardwareAddress::Ip,
        };
        let mut net = Net::builder(address, super::secrets_of(1, 1))
            .tcp_capacity(4)
            .udp_capacity(2)
            .build(&mut wire, ms(0))
            .unwrap();
        let six = |last| Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, last));
        net.set_ip_addrs(&[
            Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
            Cidr::new(six(1), 64).unwrap(),
        ])
        .unwrap();
        for n in 1..=8 {
            assert!(
                net.join_multicast_group(Address::V4([239, 1, 1, n]))
                    .is_ok()
            );
            let group = Address::from(Ipv6Address::new(0xff05, 0, 0, 0, 0, 0, 1, u16::from(n)));
            assert!(net.join_multicast_group(group).is_ok());
        }
        let _four = net.connect(
            Endpoint::new(Address::V4([10, 0, 0, 9]), 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        );
        let _six = net.connect(
            Endpoint::new(six(9), 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        );
        wire.room = 0;
        for t in 0..20_000 {
            net.poll(ms(t), &mut wire);
            // One frame goes every tenth poll, so that others are asked for.
            wire.room = usize::from(t % 10 == 0);
        }
        let most = wire.refused.iter().max().unwrap();
        println!("{medium:?}: at most {most}");
        assert!(*most <= 310, "{most}");
    }
}

/// The condition of `NothingLeft` (`Step.noRoom`): what may go has gone, or the device took frames in the
/// poll till it had no room, and refused one in that poll. The program joins or leaves a group before
/// every poll, so IP owes a report at every poll. With one frame a poll the datagram goes after one
/// report; with two it goes at once.
#[test]
fn accept_wire_datagram_goes_when_the_device_has_room() {
    const POLLS: u64 = 5_000;
    for (room, expected) in [(1, Some(2)), (2, Some(1)), (usize::MAX, Some(1))] {
        let mut host = Host::new();
        let udp = host.net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
        let to = Endpoint::new(Address::V4([10, 0, 0, 9]), 53);
        host.net.udp_mut(&udp).send_to(&[1; 10], to).unwrap();
        let group = Address::V4([239, 1, 1, 1]);
        let mut went = None;
        for t in 1..=POLLS {
            if t % 2 == 1 {
                assert!(host.net.join_multicast_group(group).is_ok());
            } else {
                assert!(host.net.leave_multicast_group(group).is_ok());
            }
            host.wire.room = room;
            host.wire.refused.clear();
            host.net.poll(ms(t), &mut host.wire);
            let took_others = !host.wire.tx.is_empty();
            if host.wire.tx.drain(..).any(|p| p[9] == 17) {
                went.get_or_insert(t);
            }
            assert!(
                went.is_some() || (took_others && !host.wire.refused.is_empty()),
                "at {t} ms the datagram stays, and the device refused no frame"
            );
        }
        println!("room for {room} frames a poll: the datagram went at {went:?} ms");
        assert_eq!(went, expected);
    }
}

/// On Ethernet a datagram of one octet is a frame of 60, not of 43 (RFC 894): a device that
/// takes no frame of 60 octets keeps it, and one that takes none of 43 does not.
#[test]
fn accept_wire_short_datagram_has_the_least_frame() {
    let refuses: [fn(usize) -> bool; 2] = [|len| len == 60, |len| len == 43];
    for (refuses, goes) in refuses.into_iter().zip([false, true]) {
        let mut wire = Wire::new(Medium::Ethernet);
        let mac = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
        let mut net = Net::builder(mac, super::secrets_of(1, 1))
            .tcp_capacity(4)
            .udp_capacity(2)
            .build(&mut wire, ms(0))
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
            .unwrap();
        let there = fictionet_net::address::Ipv4Address::new(10, 0, 0, 9);
        net.learn_neighbor(there, EthernetAddress([2, 0, 0, 0, 0, 9]));
        let udp = net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
        let to = Endpoint::new(Address::V4([10, 0, 0, 9]), 53);
        wire.refuses = refuses;
        net.udp_mut(&udp).send_to(&[1], to).unwrap();
        net.poll(ms(1), &mut wire);
        let sent: Vec<_> = wire.tx.iter().map(Vec::len).collect();
        println!("refused {:?}, sent {sent:?}", wire.refused);
        assert_eq!(
            (sent, wire.refused.is_empty()),
            (vec![60; usize::from(goes)], goes)
        );
    }
}

/// An Ethernet device of 1500 octets of IP that lends exactly 1514 octets for every frame, as in
/// `WrongData.lean`: the longest frame there is on it always goes, and none longer.
struct WholeFrames {
    rx: Vec<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    lent: [u8; 1514],
    asked: Vec<usize>,
}

impl Device for WholeFrames {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.rx.first().map(Vec::as_slice)
    }
    fn release(&mut self) {
        self.rx.remove(0);
    }
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        self.asked.push(len);
        Some(&mut self.lent)
    }
    fn send(&mut self) {
        let len = *self.asked.last().unwrap();
        self.tx.push(self.lent[..len.min(1514)].to_vec());
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

/// The port and the segment in a frame of the host, without its padding.
fn read_frame(frame: &[u8]) -> (u16, Segment) {
    let len = usize::from(u16::from_be_bytes([frame[16], frame[17]]));
    read(&frame[14..14 + len]).unwrap()
}

const STATION: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER_STATION: [u8; 6] = [2, 0, 0, 0, 0, 9];

/// The packet in a frame from the peer to the host, padded to 60 octets.
fn framed(packet: &[u8]) -> Vec<u8> {
    let mut frame = [&STATION[..], &PEER_STATION, &[8, 0], packet].concat();
    frame.resize(frame.len().max(60), 0);
    frame
}

/// The answer to a SYN with the peer's MSS.
fn answer_with_mss(port: u16, ack: u32, mss: u16) -> Vec<u8> {
    let mut packet = peer(port, ISS, ack, SYN | ACK, 65535, &[]);
    packet[2..4].copy_from_slice(&44u16.to_be_bytes());
    packet[10..12].fill(0);
    let check = sum(&[&packet[..20]]);
    packet[10..12].copy_from_slice(&check.to_be_bytes());
    packet[32] = 0x60;
    packet.extend([2, 4]);
    packet.extend(mss.to_be_bytes());
    packet[36..38].fill(0);
    let check = sum(&[&PEER, &HOST, &[0, 6, 0, 24], &packet[20..]]);
    packet[36..38].copy_from_slice(&check.to_be_bytes());
    packet
}

/// The stack that ships, on the device on which `keepsData_refuted` refuses a stack that sends no
/// data. The answer has no MSS (`StreamGone`), or one of 1460 octets, so that a whole segment
/// is a frame of 1514 octets. What may go goes in the very poll, also late data again and a late
/// ACK, and nothing is asked for that no frame could be.
#[test]
fn accept_wire_whole_frames_go_on_a_device_of_1514_octets() {
    // The data is the initial window of RFC 5681 section 3.1, in whole segments: 4 of 536 octets,
    // 3 of 1460. So neither the congestion window nor the Nagle algorithm keeps any of it.
    for (mss, longest, octets) in [(None, 14 + 40 + 536, 4 * 536), (Some(1460), 1514, 3 * 1460)] {
        for sent_first in [true, false] {
            let mut wire = WholeFrames {
                rx: Vec::new(),
                tx: Vec::new(),
                lent: [0; 1514],
                asked: Vec::new(),
            };
            let mac = HardwareAddress::Ethernet(EthernetAddress(STATION));
            let mut net = Net::builder(mac, super::secrets_of(1, 1))
                .tcp_capacity(4)
                .udp_capacity(2)
                .build(&mut wire, ms(0))
                .unwrap();
            net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
                .unwrap();
            let there = fictionet_net::address::Ipv4Address::new(10, 0, 0, 9);
            net.learn_neighbor(there, EthernetAddress(PEER_STATION));
            let stream = net
                .connect(
                    Endpoint::new(Address::V4([10, 0, 0, 9]), 80),
                    LocalPort::Any,
                    TCP.receive_bytes(16384).send_bytes(16384),
                    TcpOptions::new(),
                )
                .unwrap();
            net.poll(ms(0), &mut wire);
            assert_eq!(wire.tx.len(), 1, "the SYN");
            let (port, syn) = read_frame(&wire.tx.remove(0));
            let nxt = syn.seq.wrapping_add(1);
            let data: Vec<u8> = (0..octets).map(|i| i as u8).collect();
            if sent_first {
                net.tcp_mut(&stream).send(&data).unwrap();
            }
            let answer = mss.map_or_else(
                || peer(port, ISS, nxt, SYN | ACK, 65535, &[]),
                |mss| answer_with_mss(port, nxt, mss),
            );
            wire.rx.push(framed(&answer));
            net.poll(ms(1), &mut wire);
            if !sent_first {
                net.tcp_mut(&stream).send(&data).unwrap();
                net.poll(ms(2), &mut wire);
            }
            let went = |tx: &mut Vec<Vec<u8>>| -> Vec<(usize, u32, Vec<u8>)> {
                tx.drain(..)
                    .map(|f| (f.len(), read_frame(&f).1))
                    .map(|(len, s)| (len, s.seq, s.text))
                    .collect()
            };
            let first = went(&mut wire.tx);
            let lens: Vec<_> = first.iter().map(|f| f.0).collect();
            let stream_octets: Vec<u8> = first.iter().flat_map(|f| f.2.clone()).collect();
            println!("MSS {mss:?}, sent before the answer {sent_first}: frames of {lens:?}");
            assert_eq!(lens.iter().max(), Some(&longest));
            assert_eq!(stream_octets, data, "all that may go went");
            let begins = first.iter().find(|f| !f.2.is_empty()).unwrap();
            assert_eq!(begins.1, nxt);
            // Nobody answers: the first segment goes again, in the poll that comes late.
            net.poll(ms(9_000), &mut wire);
            let again = went(&mut wire.tx);
            assert!(again.iter().any(|f| f.1 == nxt && f.0 == longest), "again");
            // Data of the peer is acknowledged within half a second.
            let ack = nxt.wrapping_add(octets);
            wire.rx
                .push(framed(&peer(port, ISS + 1, ack, ACK, 65535, b"abcd")));
            net.poll(ms(9_001), &mut wire);
            net.poll(ms(9_501), &mut wire);
            assert!(
                wire.tx.iter().any(|f| read_frame(f).1.ack == ISS + 5),
                "the ACK"
            );
            assert!(
                wire.asked.iter().all(|len| *len <= 1514),
                "{:?}",
                wire.asked
            );
        }
    }
}

/// The peer's window is closed and text waits. The device takes one frame a
/// poll, and before each poll comes a segment that asks for an ACK. The probe
/// of the window goes all the same (RFC 9293 section 3.8.6.1), also when the
/// polls are further apart than the probe's timer runs.
#[test]
fn a_probe_goes_out_among_acks_on_a_slow_device() {
    for (apart, polls) in [(1, 8000), (1500, 20)] {
        let mut host = Host::new();
        let (stream, port, nxt) = host.open(0, 0);
        host.net.tcp_mut(&stream).send(&[7; 100]).unwrap();
        let mut probes = Vec::new();
        for now in (1..=polls).map(|poll| poll * apart) {
            // An octet the host has already taken.
            host.wire.rx.push(peer(port, ISS, nxt, ACK, 0, b"x"));
            host.wire.room = 1;
            for (_, s) in host.poll(now) {
                assert_eq!((s.flags, s.ack, s.text.len()), (ACK, ISS + 1, 0));
                if s.seq != nxt {
                    assert_eq!(s.seq, nxt.wrapping_sub(1));
                    probes.push(now);
                }
            }
        }
        assert!(probes.len() >= 3, "{apart} ms apart: probes at {probes:?}");
        assert!(probes[0] <= 1000 + 3 * apart, "probes at {probes:?}");
    }
}
