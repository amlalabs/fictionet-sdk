//! On memory lent to the network, a socket holds as many separate pieces of
//! early data as it asked for, in any order of the groups of `Limits`.

use std::mem::MaybeUninit;

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::ListenError;
use fictionet_net::phy::Medium;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{BorrowedNet, Limits, Net, TcpStream};

use super::accept_wire::{ACK, ISS, RST, SYN, Wire, peer, read};
use super::memory::octets_for;

const PORT: u16 = 5000;

/// The octets of one segment.
const TEXT: [u8; 1000] = [7; 1000];

/// A program that names no number of runs asks for these.
const BUFFERS: TcpBuffers = TcpBuffers::new().receive_bytes(16_384).send_bytes(16_384);

const fn holding(runs: usize) -> TcpBuffers {
    BUFFERS.early_runs(runs)
}

struct Host<'m> {
    net: BorrowedNet<'m>,
    wire: Wire,
}

impl<'m> Host<'m> {
    /// A host with one socket for each number in `runs`.
    fn new(runs: &[usize], memory: &'m mut Vec<MaybeUninit<u8>>) -> Self {
        let groups: Vec<_> = runs.iter().map(|&runs| (1, holding(runs))).collect();
        let limits = Limits::new().tcp(&groups);
        *memory = octets_for(&limits);
        let mut wire = Wire::new(Medium::Ip);
        let mut net = Net::builder_in(HardwareAddress::Ip, super::secrets_of(1, 1), limits)
            .build_in(memory, &mut wire, Time::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
            .unwrap();
        Self { net, wire }
    }

    /// The flags and the number of each segment the host sends when `packets`
    /// have come.
    fn poll(&mut self, packets: impl IntoIterator<Item = Vec<u8>>) -> Vec<(u8, u32)> {
        self.wire.rx.extend(packets);
        self.net.poll(Time::ZERO, &mut self.wire);
        let sent = self
            .wire
            .tx
            .drain(..)
            .map(|packet| read(&packet).unwrap().1);
        sent.map(|segment| (segment.flags, segment.seq)).collect()
    }

    /// The peer's SYN.
    fn dial(&mut self) -> Vec<(u8, u32)> {
        self.poll([peer(PORT, ISS, 0, SYN, 65_535, b"")])
    }

    /// Two segments come to `stream`, the second one first. Gives how many
    /// octets the program reads, and then resets the connection.
    fn reads(&mut self, stream: &TcpStream, next: u32) -> usize {
        let segment = |at: u32| peer(PORT, ISS + 1 + at, next, ACK, 65_535, &TEXT);
        self.poll([segment(1000), segment(0)]);
        let octets = self.net.tcp_mut(stream).recv(&mut [0; 4096]).unwrap();
        self.poll([peer(PORT, ISS + 2001, next, RST, 0, b"")]);
        octets
    }
}

#[test]
fn a_listener_takes_only_sockets_that_hold_as_many_runs_as_it_asks() {
    for runs in [[0, 8, 8], [8, 0, 8], [8, 8, 0]] {
        let mut memory = Vec::new();
        let mut host = Host::new(&runs, &mut memory);
        let options = TcpOptions::new();
        let mut listener = host.net.listen(PORT, 1, holding(8), options).unwrap();

        // The second client comes to the socket taken in place of the first one.
        for client in 0..2 {
            let [(flags, first)] = host.dial()[..] else {
                panic!("one answer to client {client} with {runs:?}");
            };
            assert_eq!(flags, SYN | ACK);
            let next = first.wrapping_add(1);
            host.poll([peer(PORT, ISS + 1, next, ACK, 65_535, b"")]);
            let stream = host.net.accept(&mut listener).unwrap().unwrap();
            assert_eq!(host.reads(&stream, next), 2000, "{client} with {runs:?}");
        }

        // The one left holds no run.
        assert!(host.dial().iter().all(|(flags, _)| flags & SYN == 0));
        let refused = host.net.listen(PORT + 1, 1, holding(8), options);
        assert_eq!(refused.err(), Some(ListenError::Full), "{runs:?}");
        assert!(host.net.listen(PORT + 1, 1, holding(0), options).is_ok());
    }
}

#[test]
fn a_program_that_names_no_number_of_runs_gets_any_socket() {
    let mut memory = Vec::new();
    let mut host = Host::new(&[300, 0, 8, 256], &mut memory);
    let options = TcpOptions::new();
    for port in 0..2 {
        let to = (Address::V4([10, 0, 0, 9]), 80);
        assert!(host.net.connect(to, PORT + port, BUFFERS, options).is_ok());
        assert!(
            host.net
                .listen(PORT + 2 + port, 1, BUFFERS, options)
                .is_ok()
        );
    }
    let refused = host.net.listen(PORT + 4, 1, BUFFERS, options);
    assert_eq!(refused.err(), Some(ListenError::Full));
}

/// Of sockets with as many octets a program gets the one with the fewest runs
/// that are enough, so the others stay free for those who need more.
#[test]
fn of_sockets_as_large_the_one_with_the_fewest_runs_is_taken() {
    let mut memory = Vec::new();
    let mut host = Host::new(&[32, 8, 16], &mut memory);
    for (port, runs) in [(0, 4), (1, 9), (2, 32)] {
        let listener = host
            .net
            .listen(PORT + port, 1, holding(runs), TcpOptions::new());
        assert!(listener.is_ok(), "{runs}");
    }
}
