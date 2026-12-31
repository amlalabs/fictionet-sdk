//! The echo program on Fictionet.

use core::mem::MaybeUninit;

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{BorrowedNet, Limits, Net, Secrets, TcpListener, TcpStream, UdpSocket};

use crate::{Card, MAC, Peaks, Receive, Run, Transmit};

const TCP: TcpBuffers = TcpBuffers::new()
    .receive_bytes(2048)
    .send_bytes(2048)
    .early_runs(8);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(2).bytes(1500);
const MAX: Limits<'_> = Limits::new()
    .tcp(&[(1, TCP)])
    .udp(&[(1, UDP)])
    .neighbors(8);

/// What the stack keeps, in memory of the caller's.
pub struct Memory<'a> {
    bytes: [MaybeUninit<u8>; MAX.memory_bytes()],
    net: MaybeUninit<BorrowedNet<'a>>,
}

impl Memory<'_> {
    pub const NEW: Self = Self {
        bytes: [MaybeUninit::uninit(); MAX.memory_bytes()],
        net: MaybeUninit::uninit(),
    };
}

pub struct Echo<'a> {
    net: &'a mut BorrowedNet<'a>,
    listener: TcpListener,
    stream: Option<TcpStream>,
    udp: UdpSocket,
}

impl<'a> Echo<'a> {
    /// Port 7 of TCP and UDP on 10.0.0.1 and fe80::1. Called once.
    pub fn new<R: Receive, T: Transmit>(
        memory: &'a mut Memory<'a>,
        run: &impl Run,
        peaks: &mut Peaks,
        random: impl Fn() -> [u8; 32],
        ms: i64,
        card: &mut Card<'_, R, T>,
    ) -> Option<Self> {
        let secrets = Secrets {
            tcp_sequence_numbers: random(),
            tcp_ports: random(),
            udp_ports: random(),
            ipv4_identifications: random(),
            neighbor_times: random(),
            duplicate_address_nonces: random(),
        };
        let net = run.run(&mut peaks.new, || {
            let hardware = HardwareAddress::Ethernet(EthernetAddress(MAC));
            Some(
                memory.net.write(
                    Net::builder_in(hardware, secrets, MAX)
                        .build_in(&mut memory.bytes, card, Instant::from_millis(ms))
                        .ok()?,
                ),
            )
        })?;
        let mut link_local = [0; 16];
        (link_local[0], link_local[1], link_local[15]) = (0xfe, 0x80, 1);
        net.set_ip_addrs(&[
            Cidr::new(Address::V4([10, 0, 0, 1]), 24).ok()?,
            Cidr::new(Address::V6(link_local), 64).ok()?,
        ])
        .ok()?;
        let listener = net.listen(7, 1, TCP, TcpOptions::new()).ok()?;
        let udp = net.bind_udp(7, UDP, UdpOptions::new()).ok()?;
        Some(Self {
            net,
            listener,
            stream: None,
            udp,
        })
    }

    pub fn turn<R: Receive, T: Transmit>(
        &mut self,
        run: &impl Run,
        peaks: &mut Peaks,
        ms: i64,
        card: &mut Card<'_, R, T>,
    ) {
        let net = &mut *self.net;
        run.run(&mut peaks.poll, || {
            net.poll(Instant::from_millis(ms), card);
        });
        let mut chunk = [0; 256];
        if self.stream.is_none()
            && let Ok(stream) = net.accept(&mut self.listener)
        {
            self.stream = stream;
        }
        if let Some(stream) = self.stream.take() {
            let mut tcp = net.tcp_mut(&stream);
            let room = tcp.reserve().map_or(0, |r| r.len()).min(chunk.len());
            if room > 0
                && let Ok(n) = tcp.recv(&mut chunk[..room])
            {
                let _ = tcp.send(&chunk[..n]);
            }
            if tcp.status().is_ok_and(|s| s.may_recv) {
                self.stream = Some(stream);
            } else {
                let _ = net.close(stream);
            }
        }
        if let Ok((n, from)) = net.udp_mut(&self.udp).recv_from(&mut chunk) {
            let _ = net.udp_mut(&self.udp).send_to(&chunk[..n], from);
        }
    }
}
