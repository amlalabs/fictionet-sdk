//! The echo program on smoltcp 0.14.0.

use core::mem::MaybeUninit;

use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet, SocketStorage};
use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::{tcp, udp};
use smoltcp::time::Instant;
use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

use crate::{Card, MAC, Peaks, Receive, Run, Transmit};

pub struct Rx<'a, R>(&'a mut R);
pub struct Tx<'a, T>(&'a mut T);

impl<R: Receive> RxToken for Rx<'_, R> {
    fn consume<O, F: FnOnce(&[u8]) -> O>(self, f: F) -> O {
        let out = f(self.0.first().unwrap_or_default());
        self.0.release();
        out
    }
}

impl<T: Transmit> TxToken for Tx<'_, T> {
    fn consume<O, F: FnOnce(&mut [u8]) -> O>(self, len: usize, f: F) -> O {
        let out = f(self.0.room(len).unwrap_or_default());
        self.0.send();
        out
    }
}

impl<R: Receive, T: Transmit> Device for Card<'_, R, T> {
    type RxToken<'a>
        = Rx<'a, R>
    where
        Self: 'a;
    type TxToken<'a>
        = Tx<'a, T>
    where
        Self: 'a;
    fn receive(&mut self, _: Instant) -> Option<(Rx<'_, R>, Tx<'_, T>)> {
        (self.rx.first().is_some() && self.tx.room(1514).is_some())
            .then_some((Rx(self.rx), Tx(self.tx)))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx<'_, T>> {
        self.tx.room(1514).is_some().then_some(Tx(self.tx))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = 1514;
        caps
    }
}

/// What the stack keeps, in memory of the caller's.
pub struct Memory<'a> {
    tcp: MaybeUninit<[[u8; 2048]; 2]>,
    udp: MaybeUninit<[[u8; 1500]; 2]>,
    datagrams: MaybeUninit<[[udp::PacketMetadata; 2]; 2]>,
    sockets: MaybeUninit<[SocketStorage<'a>; 2]>,
    iface: MaybeUninit<Interface>,
}

impl Memory<'_> {
    /// `Echo::new` fills it, so that no first value of it takes flash.
    pub const NEW: Self = Self {
        tcp: MaybeUninit::uninit(),
        udp: MaybeUninit::uninit(),
        datagrams: MaybeUninit::uninit(),
        sockets: MaybeUninit::uninit(),
        iface: MaybeUninit::uninit(),
    };
}

pub struct Echo<'a> {
    iface: &'a mut Interface,
    sockets: SocketSet<'a>,
    tcp: SocketHandle,
    udp: SocketHandle,
}

impl<'a> Echo<'a> {
    /// Port 7 of TCP and UDP on 10.0.0.1 and fe80::1. Called once.
    pub fn new<R: Receive, T: Transmit>(
        memory: &'a mut Memory<'a>,
        run: &impl Run,
        peaks: &mut Peaks,
        random: impl Fn() -> [u8; 32],
        ms: u32,
        card: &mut Card<'_, R, T>,
    ) -> Option<Self> {
        let iface = run.run(&mut peaks.new, || {
            let mut config = Config::new(HardwareAddress::Ethernet(EthernetAddress(MAC)));
            config.random_seed = u64::from_le_bytes(*random().first_chunk().unwrap_or(&[0; 8]));
            config.slaac = true;
            let place = &mut memory.iface;
            place.write(Interface::new(config, card, Instant::from_millis(ms)))
        });
        iface.update_ip_addrs(|addresses| {
            let _ = addresses.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24));
            let _ = addresses.push(IpCidr::new(IpAddress::v6(0xfe80, 0, 0, 0, 0, 0, 0, 1), 64));
        });
        let [tr, ts] = memory.tcp.write([[0; 2048]; 2]);
        let [ur, us] = memory.udp.write([[0; 1500]; 2]);
        let datagrams = [[udp::PacketMetadata::EMPTY; 2]; 2];
        let [mr, ms] = memory.datagrams.write(datagrams);
        let storage = memory.sockets.write([SocketStorage::EMPTY; 2]);
        let mut sockets = SocketSet::new(&mut storage[..]);
        let tcp = sockets.add(tcp::Socket::new(
            tcp::SocketBuffer::new(&mut tr[..]),
            tcp::SocketBuffer::new(&mut ts[..]),
        ));
        let udp = sockets.add(udp::Socket::new(
            udp::PacketBuffer::new(&mut mr[..], &mut ur[..]),
            udp::PacketBuffer::new(&mut ms[..], &mut us[..]),
        ));
        sockets.get_mut::<udp::Socket<'_>>(udp).bind(7).ok()?;
        Some(Self {
            iface,
            sockets,
            tcp,
            udp,
        })
    }

    pub fn turn<R: Receive, T: Transmit>(
        &mut self,
        run: &impl Run,
        peaks: &mut Peaks,
        ms: u32,
        card: &mut Card<'_, R, T>,
    ) {
        let (iface, sockets) = (&mut *self.iface, &mut self.sockets);
        run.run(&mut peaks.poll, || {
            iface.poll(Instant::from_millis(ms), card, sockets);
        });
        let mut chunk = [0; 256];
        let tcp = sockets.get_mut::<tcp::Socket<'_>>(self.tcp);
        if !tcp.is_open() {
            let _ = tcp.listen(7);
        }
        let room = (tcp.send_capacity() - tcp.send_queue()).min(chunk.len());
        if room > 0
            && tcp.can_recv()
            && let Ok(n) = tcp.recv_slice(&mut chunk[..room])
        {
            let _ = tcp.send_slice(&chunk[..n]);
        }
        if tcp.state() == tcp::State::CloseWait {
            tcp.close();
        }
        let udp = sockets.get_mut::<udp::Socket<'_>>(self.udp);
        if let Ok((n, from)) = udp.recv_slice(&mut chunk) {
            let _ = udp.send_slice(&chunk[..n], from);
        }
    }
}
