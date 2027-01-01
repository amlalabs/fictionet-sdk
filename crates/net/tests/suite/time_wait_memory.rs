//! On a heap, a connection that the program has closed gives its memory back
//! when it comes to TIME-WAIT, and then does what one does that keeps it.

use core::mem::MaybeUninit;

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::Medium;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{BorrowedNet, Limits, Net, OwnedNet, TcpStream};

use super::accept_wire::{
    ACK, FIN, Host, ISS as FIRST, RST, SYN, Segment, Wire, from_peer, peer, read, sum,
};
use super::allocator::Ledger;
use super::memory::octets_for;
use super::pair::ipv4;

const PEER: [u8; 4] = [10, 0, 0, 9];
const HOST: [u8; 4] = [10, 0, 0, 1];

/// The port of the host's end.
const PORT: u16 = 5000;

/// The peer's first number. The text passes the largest one.
const ISS: u32 = u32::MAX - 700;

const BUFFERS: TcpBuffers = TcpBuffers::new().receive_bytes(100_000).send_bytes(5000);

/// Two hosts that see the same: one on a heap, and one on memory lent, whose
/// sockets keep the memory they came with.
struct Both<'a> {
    heap: OwnedNet<&'a Ledger>,
    lent: BorrowedNet<'a>,
    wires: [Wire; 2],
    ms: u64,
}

impl<'a> Both<'a> {
    fn new(ledger: &'a Ledger, limits: Limits<'_>, memory: &'a mut [MaybeUninit<u8>]) -> Self {
        let mut wires = [Wire::new(Medium::Ip), Wire::new(Medium::Ip)];
        let secrets = || super::secrets_of(1, 1);
        let mut heap = Net::builder(HardwareAddress::Ip, secrets())
            .tcp_capacity(2)
            .allocator(ledger)
            .build(&mut wires[0], Time::ZERO)
            .unwrap();
        let mut lent = Net::builder_in(HardwareAddress::Ip, secrets(), limits)
            .build_in(memory, &mut wires[1], Time::ZERO)
            .unwrap();
        let own = [Cidr::new(Address::V4(HOST), 24).unwrap()];
        heap.set_ip_addrs(&own).unwrap();
        lent.set_ip_addrs(&own).unwrap();
        Self {
            heap,
            lent,
            wires,
            ms: 0,
        }
    }

    /// What the hosts send, after the packet `arrives`, in a poll that may do no
    /// more than take that `one`. Both send the same, and have work next at the
    /// same time.
    fn poll_with(&mut self, arrives: Option<Vec<u8>>, one: bool) -> Vec<Vec<u8>> {
        let now = Time::from_millis(self.ms);
        let [heap, lent] = &mut self.wires;
        heap.rx.extend(arrives.clone());
        lent.rx.extend(arrives);
        if one {
            let took = self.heap.poll_ingress_single(now, heap);
            assert_eq!(took, self.lent.poll_ingress_single(now, lent));
        } else {
            assert_eq!(self.heap.poll(now, heap), self.lent.poll(now, lent));
        }
        assert_eq!(self.heap.poll_at(now), self.lent.poll_at(now));
        let sent = std::mem::take(&mut heap.tx);
        assert_eq!(sent, std::mem::take(&mut lent.tx));
        sent
    }

    fn poll(&mut self, arrives: Option<Vec<u8>>) -> Vec<Vec<u8>> {
        self.poll_with(arrives, false)
    }

    fn dial(&mut self) -> [TcpStream; 2] {
        let peer = Endpoint::new(Address::V4(PEER), 80);
        let options = TcpOptions::new().timestamps(true);
        [
            self.heap.connect(peer, PORT, BUFFERS, options).unwrap(),
            self.lent.connect(peer, PORT, BUFFERS, options).unwrap(),
        ]
    }

    fn read(&mut self, [heap, lent]: &[TcpStream; 2], octets: u32) {
        let mut into = vec![0; octets as usize];
        if octets > 0 {
            assert_eq!(self.heap.tcp_mut(heap).recv(&mut into), Ok(into.len()));
            assert_eq!(self.lent.tcp_mut(lent).recv(&mut into), Ok(into.len()));
        }
    }

    fn close(&mut self, [heap, lent]: [TcpStream; 2]) {
        self.heap.close(heap).unwrap();
        self.lent.close(lent).unwrap();
    }
}

/// Numbers that are the same for the same seed.
struct Draws(u64);

impl Draws {
    fn below(&mut self, limit: u32) -> u32 {
        self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
        ((self.0 >> 33) % u64::from(limit)) as u32
    }

    fn of<T: Copy>(&mut self, choices: &[T]) -> T {
        choices[self.below(choices.len() as u32) as usize]
    }

    /// A number at `at` or around it.
    fn near(&mut self, at: u32) -> u32 {
        let far = self.of(&[1, 1, 3, 1000, 90_000, u32::MAX]);
        at.wrapping_add(self.below(far))
            .wrapping_sub(self.below(far))
    }
}

/// The peer's segment with the numbers `seq` and `ack`.
fn segment([seq, ack]: [u32; 2], flags: u8, text: &[u8], options: &[u8]) -> Vec<u8> {
    let segment = Segment {
        seq,
        ack,
        flags,
        window: 5000,
        text: text.to_vec(),
    };
    from_peer(PORT, &segment, options)
}

/// A router's word that the host's segment with the number `seq` was too long.
fn too_long(seq: u32) -> Vec<u8> {
    let mut message = vec![3, 4, 0, 0, 0, 0, 2, 100];
    message.extend(ipv4(6, 1, 0, HOST, PEER, 1000));
    message.extend(PORT.to_be_bytes());
    message.extend(80u16.to_be_bytes());
    message.extend(seq.to_be_bytes());
    let check = sum(&[&message]);
    message[2..4].copy_from_slice(&check.to_be_bytes());
    let mut packet = ipv4(1, 1, 0, PEER, HOST, 20 + message.len());
    packet.extend(message);
    packet
}

/// The peer's side of the connection of a run.
struct Peer {
    draws: Draws,
    /// Its next number, and that of the host.
    numbers: [u32; 2],
    /// Whether it offered Timestamps.
    timed: bool,
    /// How many octets of its text the program did not read.
    unread: u32,
}

impl Peer {
    /// Its Timestamps option.
    fn stamp(&self, value: u32) -> Vec<u8> {
        let mut option = vec![1, 1, 8, 10];
        option.extend(value.to_be_bytes());
        option.extend([0; 4]);
        if self.timed { option } else { Vec::new() }
    }

    /// Answers the host's SYN.
    fn opens(seed: u64, both: &mut Both<'_>) -> Self {
        let (_, syn) = read(&both.poll(None)[0]).unwrap();
        let mut draws = Draws(seed);
        let mut peer = Self {
            timed: draws.below(2) == 0,
            draws,
            numbers: [ISS, syn.seq.wrapping_add(1)],
            unread: 0,
        };
        let mut options = vec![1, 3, 3, peer.draws.below(5) as u8, 1, 1, 4, 2];
        options.extend(peer.stamp(100));
        let answer = segment(peer.numbers, SYN | ACK, &[], &options);
        both.poll(Some(answer));
        peer.numbers[0] = ISS.wrapping_add(1);
        peer
    }

    /// Sends text, of which the program reads some.
    fn sends(&mut self, both: &mut Both<'_>, streams: &[TcpStream; 2]) {
        for _ in 0..self.draws.below(60) {
            let len = self.draws.below(1000);
            let text = vec![7; len as usize];
            let packet = segment(self.numbers, ACK, &text, &self.stamp(101));
            both.poll(Some(packet));
            self.numbers[0] = self.numbers[0].wrapping_add(len);
            self.unread += len;
            let reads = self.draws.below(2000).min(self.unread);
            both.read(streams, reads);
            self.unread -= reads;
        }
    }

    /// The host's FIN goes, its acknowledgment comes, then the peer's FIN. The
    /// program closes its end after one of the three, and may read the rest
    /// before. The host has no memory to give when the last one comes.
    fn ends(&mut self, both: &mut Both<'_>, streams: [TcpStream; 2], ledger: &Ledger) {
        let closes = self.draws.below(3);
        let rest = self.draws.of(&[0, self.unread]);
        let mut open = Some(streams);
        let mut comes = |moment, both: &mut Both<'_>| {
            if moment == closes
                && let Some(streams) = open.take()
            {
                both.read(&streams, rest);
                both.close(streams);
            }
        };
        both.poll(None);
        self.numbers[1] = self.numbers[1].wrapping_add(1);
        comes(0, both);
        both.poll(Some(segment(self.numbers, ACK, &[], &self.stamp(102))));
        comes(1, both);
        ledger.grant(0);
        let fin = segment(self.numbers, FIN | ACK, &[], &self.stamp(103));
        both.poll_with(Some(fin), self.draws.below(2) == 0);
        self.numbers[0] = self.numbers[0].wrapping_add(1);
        comes(2, both);
    }

    /// A packet that is right for the connection or near to it.
    fn packet(&mut self) -> Option<Vec<u8>> {
        let [next, own] = self.numbers;
        let numbers = [self.draws.near(next), self.draws.near(own)];
        let all = [ACK, ACK | FIN, SYN, SYN | ACK, RST, RST | ACK, FIN, 0];
        let flags = self.draws.of(&all);
        let text = vec![9; self.draws.of(&[0, 0, 1, 700])];
        let value = self.draws.near(103);
        match self.draws.below(8) {
            0 => None,
            1 => Some(too_long(numbers[1])),
            _ => Some(segment(numbers, flags, &text, &self.stamp(value))),
        }
    }
}

/// A connection comes to TIME-WAIT, closed by the program, and then a hundred
/// packets for it arrive.
fn run(seed: u64) {
    let limits = Limits::new().tcp(&[(2, BUFFERS)]);
    let ledger = Ledger::new(usize::MAX);
    let mut memory = octets_for(&limits);
    let mut both = Both::new(&ledger, limits, &mut memory);
    let empty = ledger.live();

    let streams = both.dial();
    let mut peer = Peer::opens(seed, &mut both);
    peer.sends(&mut both, &streams);
    both.heap.tcp_mut(&streams[0]).shutdown().unwrap();
    both.lent.tcp_mut(&streams[1]).shutdown().unwrap();
    peer.ends(&mut both, streams, &ledger);
    assert_eq!(ledger.live(), empty, "a closed connection keeps memory");

    ledger.grant(usize::MAX);
    if peer.draws.below(2) == 0 {
        let options = TcpOptions::new();
        let _ = both.heap.listen(PORT, 1, BUFFERS, options).unwrap();
        let _ = both.lent.listen(PORT, 1, BUFFERS, options).unwrap();
    }
    for _ in 0..100 {
        let packet = peer.packet();
        both.poll(packet);
        if peer.draws.below(10) == 0 {
            both.heap = both.heap.clone();
        }
        both.ms += peer.draws.of(&[0, 0, 1, 600, 20_000]);
    }
}

#[test]
fn it_goes_back_at_once_and_every_answer_is_as_with_it() {
    for seed in 0..500 {
        run(seed);
    }
}

/// A peer that connects again from the same port, before the time is over,
/// gets its connection at its second SYN, or a reset where there is no
/// listener.
#[test]
fn a_peer_that_connects_again_gets_an_answer() {
    for listens in [true, false] {
        let mut host = Host::new();
        let (stream, port, own) = host.open(0, 5000);
        host.net.close(stream).unwrap();
        assert_eq!(host.poll(0)[0].1.flags, FIN | ACK);
        let own = own.wrapping_add(1);
        let fin = peer(port, FIRST + 1, own, FIN | ACK, 5000, b"");
        host.wire.rx.push(fin);
        assert_eq!(host.poll(0)[0].1.flags, ACK);
        let _listener = listens.then(|| host.net.listen(port, 1, BUFFERS, TcpOptions::new()));
        let syn = || peer(port, FIRST + 90_000, 0, SYN, 5000, b"");
        host.wire.rx.push(syn());
        let (_, old) = &host.poll(0)[0];
        assert_eq!((old.flags, old.ack), (ACK, FIRST + 2));
        host.wire.rx.push(peer(port, old.ack, 0, RST, 0, b""));
        assert!(host.poll(0).is_empty());
        host.wire.rx.push(syn());
        let answer = if listens { SYN } else { RST };
        assert_eq!(host.poll(1000)[0].1.flags, answer | ACK);
    }
}
