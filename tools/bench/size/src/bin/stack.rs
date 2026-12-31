//! How much call stack the echo program's `poll` takes, and making the
//! network. A Fictionet network at the other end of a pretend cable talks to
//! it over IPv4 and IPv6: TCP and UDP echoes and a closed port, without loss
//! and with one frame in nine lost, then a long ping, whole and in fragments.
#![no_std]
#![no_main]

use core::fmt::Write as _;
use core::mem::MaybeUninit;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{BorrowedNet, Limits, Net, Secrets};
use fictionet_size_bench::host::{Out, exit, stack_of};
use fictionet_size_bench::{Card, Echo, Memory, Peaks, Receive, Run, Transmit};

#[panic_handler]
fn panic(why: &core::panic::PanicInfo<'_>) -> ! {
    let _ = writeln!(Out, "{why}");
    exit(false)
}

const FRAMES: usize = 8;

/// One direction of the cable.
struct Cable {
    frames: [[u8; 1514]; FRAMES],
    lens: [usize; FRAMES],
    head: usize,
    len: usize,
    sent: usize,
    lossy: bool,
}

impl Cable {
    const NEW: Self = Self {
        frames: [[0; 1514]; FRAMES],
        lens: [0; FRAMES],
        head: 0,
        len: 0,
        sent: 0,
        lossy: false,
    };
}

impl Receive for Cable {
    fn first(&self) -> Option<&[u8]> {
        (self.len > 0).then(|| &self.frames[self.head][..self.lens[self.head]])
    }
    fn release(&mut self) {
        self.head = (self.head + 1) % FRAMES;
        self.len -= 1;
    }
}

impl Transmit for Cable {
    fn room(&mut self, len: usize) -> Option<&mut [u8]> {
        if self.len == FRAMES {
            return None;
        }
        let at = (self.head + self.len) % FRAMES;
        self.lens[at] = len;
        Some(&mut self.frames[at][..len])
    }
    fn send(&mut self) {
        self.sent += 1;
        if !self.lossy || !self.sent.is_multiple_of(9) {
            self.len += 1;
        }
    }
}

/// Keeps the most stack a call took, of `below` bytes painted before it.
struct Measured {
    below: usize,
}

impl Run for Measured {
    fn run<T>(&self, peak: &mut usize, f: impl FnOnce() -> T) -> T {
        let (out, used) = stack_of(self.below, f);
        *peak = used.max(*peak);
        out
    }
}

fn link_local(last: u8) -> Address {
    let mut octets = [0; 16];
    (octets[0], octets[1], octets[15]) = (0xfe, 0x80, last);
    Address::V6(octets)
}

/// Lays a piece of a ping of `body` from 10.0.0.9 on the cable.
fn ping(to: &mut Cable, id: u8, flags_offset: u16, body: &[u8]) {
    let len = (20 + body.len()) as u16;
    let mut frame = [0; 34];
    frame[..14].copy_from_slice(&[2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 9, 8, 0]);
    let header = &mut frame[14..];
    header.copy_from_slice(&[
        0x45, 0, 0, 0, 0, id, 0, 0, 64, 1, 0, 0, 10, 0, 0, 9, 10, 0, 0, 1,
    ]);
    header[2..4].copy_from_slice(&len.to_be_bytes());
    header[6..8].copy_from_slice(&flags_offset.to_be_bytes());
    let mut sum: u32 = header
        .chunks(2)
        .map(|c| u32::from(u16::from_be_bytes([c[0], c[1]])))
        .sum();
    sum = (sum & 0xffff) + (sum >> 16);
    header[10..12].copy_from_slice(&(!(sum as u16)).to_be_bytes());
    let Some(room) = to.room(34 + body.len()) else {
        panic!("the cable is full");
    };
    room[..34].copy_from_slice(&frame);
    room[34..].copy_from_slice(body);
    to.send();
}

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(2).bytes(1500);
const OTHER: Limits<'_> = Limits::new()
    .tcp(&[(3, TCP)])
    .udp(&[(1, UDP)])
    .neighbors(8);

/// Both ends, the cable and the time.
struct World<'a> {
    echo: Echo<'a>,
    other: BorrowedNet<'a>,
    up: &'a mut Cable,
    down: &'a mut Cable,
    peaks: Peaks,
    ms: i64,
}

impl<'a> World<'a> {
    fn new(
        memory: &'a mut Memory<'a>,
        other: &'a mut [MaybeUninit<u8>],
        up: &'a mut Cable,
        down: &'a mut Cable,
    ) -> Self {
        let mut peaks = Peaks::default();
        let mut card = Card { rx: down, tx: up };
        let run = Measured { below: 400 * 1024 };
        let echo = Echo::new(memory, &run, &mut peaks, || [1; 32], 0, &mut card)
            .expect("the echo program");
        let secrets = Secrets {
            tcp_sequence_numbers: [2; 32],
            tcp_ports: [3; 32],
            udp_ports: [4; 32],
            ipv4_identifications: [5; 32],
            neighbor_times: [6; 32],
            duplicate_address_nonces: [7; 32],
        };
        let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 2]));
        let mut card = Card { rx: up, tx: down };
        let mut other = Net::builder_in(hardware, secrets, OTHER)
            .build_in(other, &mut card, Instant::ZERO)
            .expect("the other end");
        let four = Cidr::new(Address::V4([10, 0, 0, 2]), 24).expect("an address");
        let six = Cidr::new(link_local(2), 64).expect("an address");
        other.set_ip_addrs(&[four, six]).expect("two addresses");
        Self {
            echo,
            other,
            up,
            down,
            peaks,
            ms: 0,
        }
    }

    /// Runs both ends once, and lets `ms` milliseconds pass.
    fn turn(&mut self, ms: i64) {
        let (up, down) = (&mut *self.up, &mut *self.down);
        let now = Instant::from_millis(self.ms);
        self.other.poll(now, &mut Card { rx: up, tx: down });
        let run = Measured { below: 16 * 1024 };
        let mut card = Card { rx: down, tx: up };
        self.echo.turn(&run, &mut self.peaks, self.ms, &mut card);
        self.ms += ms;
    }

    /// 20,000 octets over TCP and some datagrams to `address` and back.
    fn echoes(&mut self, address: Address, lossy: bool) {
        const TOTAL: usize = 20_000;
        (self.up.lossy, self.down.lossy) = (lossy, lossy);
        let udp = self.other.bind_udp(1000, UDP, UdpOptions::new()).expect("a UDP socket");
        let connect = |net: &mut BorrowedNet<'_>, port| {
            net.connect(Endpoint::new(address, port), LocalPort::Any, TCP, TcpOptions::new())
                .expect("a TCP socket")
        };
        let stream = connect(&mut self.other, 7);
        let refused = connect(&mut self.other, 81);
        let (mut sent, mut got, mut datagrams) = (0, 0, 0);
        let end = self.ms + 600_000;
        while got < TOTAL {
            assert!(self.ms < end, "{got} octets came back in ten minutes");
            let mut buffer = [7; 256];
            let mut tcp = self.other.tcp_mut(&stream);
            sent += tcp.send(&buffer[..(TOTAL - sent).min(256)]).unwrap_or(0);
            got += tcp.recv(&mut buffer).unwrap_or(0);
            let mut udp = self.other.udp_mut(&udp);
            if self.ms % 100 == 0 {
                let _ = udp.send_to(&[1; 200], Endpoint::new(address, 7));
            }
            datagrams += usize::from(udp.recv_from(&mut buffer).is_ok());
            self.turn(1);
        }
        assert!(datagrams > 0, "no datagram came back");
        let _ = self.other.close(stream);
        let _ = self.other.close(refused);
        let _ = self.other.close(udp);
        for _ in 0..800 {
            self.turn(500);
        }
        (self.up.lossy, self.down.lossy) = (false, false);
    }
}

#[unsafe(no_mangle)]
extern "C" fn app() {
    let (mut up, mut down) = (Cable::NEW, Cable::NEW);
    let mut other = [MaybeUninit::uninit(); OTHER.memory_bytes()];
    let mut memory = Memory::NEW;
    let mut world = World::new(&mut memory, &mut other, &mut up, &mut down);
    // The tests of the addresses for duplicates.
    for _ in 0..500 {
        world.turn(10);
    }
    for address in [Address::V4([10, 0, 0, 1]), link_local(1)] {
        for lossy in [false, true] {
            world.echoes(address, lossy);
        }
    }
    // An echo request with a checksum of its own: 8 in the type, 0xf7ff.
    let mut body = [0; 1480];
    (body[0], body[2], body[3]) = (8, 0xf7, 0xff);
    ping(world.down, 1, 0, &body);
    ping(world.down, 2, 0x2000, &body[..744]);
    ping(world.down, 2, 744 / 8, &body[744..]);
    let before = world.up.sent;
    for _ in 0..20 {
        world.turn(10);
    }
    assert!(world.up.sent > before, "no answer to the ping");
    let _ = writeln!(
        Out,
        "bytes: stack of a poll {}, stack to make the network {}, memory {}",
        world.peaks.poll,
        world.peaks.new,
        size_of::<Memory<'_>>()
    );
    exit(true)
}
