//! Socket-set memory for tests: one vector per arena, of the lengths the
//! layout gives, and a pair of interfaces joined in memory.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{
    Interface, InterfaceOf, OwnedSocketSet, SocketArenas, SocketConfig, SocketLayout, SocketSet,
    TcpEntry, TcpRow, UdpEntry, UdpPortSource, UdpRow, owned_socket_set, socket_layout, socket_set,
    tcp_row, udp_row,
};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};

/// One vector per arena.
pub struct Memory<'a> {
    rows: Vec<TcpRow<'a>>,
    entries: Vec<TcpEntry>,
    bytes: Vec<u8>,
    runs: Vec<fictionet_layer_tcp::Run>,
    owed: Vec<fictionet_layer_tcp::Owed>,
    udp_rows: Vec<UdpRow<'a>>,
    udp_entries: Vec<UdpEntry>,
    meta: Vec<fictionet_layer_udp::Meta>,
    udp_bytes: Vec<u8>,
}

impl<'a> Memory<'a> {
    /// Arenas of exactly the lengths `need` gives.
    pub fn new(need: &SocketLayout) -> Self {
        Self {
            rows: (0..need.tcp_rows).map(|_| tcp_row()).collect(),
            entries: vec![TcpEntry::EMPTY; need.tcp_entries],
            bytes: vec![0; need.tcp_bytes],
            runs: vec![fictionet_layer_tcp::Run::EMPTY; need.tcp_runs],
            owed: vec![fictionet_layer_tcp::NO_RESET; need.tcp_owed],
            udp_rows: (0..need.udp_rows).map(|_| udp_row()).collect(),
            udp_entries: vec![UdpEntry::EMPTY; need.udp_entries],
            meta: vec![fictionet_layer_udp::Meta::EMPTY; need.udp_meta],
            udp_bytes: vec![0; need.udp_bytes],
        }
    }

    /// The arenas, borrowed for the set's life.
    pub fn arenas(&'a mut self) -> SocketArenas<'a> {
        SocketArenas {
            tcp_rows: &mut self.rows,
            tcp_entries: &mut self.entries,
            tcp_bytes: &mut self.bytes,
            tcp_runs: &mut self.runs,
            tcp_owed: &mut self.owed,
            udp_rows: &mut self.udp_rows,
            udp_entries: &mut self.udp_entries,
            udp_meta: &mut self.meta,
            udp_bytes: &mut self.udp_bytes,
        }
    }
}

/// Limits of `connections` TCP connections of 4096-octet buffers and
/// `sockets` UDP sockets of 8 datagrams and 4096 octets a queue.
pub const fn limits(id: u32, connections: usize, sockets: usize) -> SocketConfig {
    SocketConfig {
        id,
        tcp: fictionet_layer_tcp::Config {
            connections,
            receive_bytes: 4096,
            send_bytes: 4096,
            runs: fictionet_layer_tcp::runs_for(4096),
            early_runs: 8,
            resets: 4,
        },
        udp: fictionet_layer_udp::Config {
            sockets,
            entries: 8,
            payload_bytes: 4096,
        },
    }
}

/// Limits of `connections` TCP connections of `buffer`-octet buffers each
/// way, and `sockets` UDP sockets of `entries` datagrams and `payload`
/// octets a queue.
pub const fn sized(
    id: u32,
    connections: usize,
    buffer: usize,
    sockets: usize,
    entries: usize,
    payload: usize,
) -> SocketConfig {
    SocketConfig {
        id,
        tcp: fictionet_layer_tcp::Config {
            connections,
            receive_bytes: buffer,
            send_bytes: buffer,
            runs: fictionet_layer_tcp::runs_for(buffer),
            early_runs: 8,
            resets: 4,
        },
        udp: fictionet_layer_udp::Config {
            sockets,
            entries,
            payload_bytes: payload,
        },
    }
}

/// Limits of `connections` TCP connections of `buffer`-octet buffers each
/// way and no UDP socket.
pub const fn tcp_only(id: u32, connections: usize, buffer: usize) -> SocketConfig {
    sized(
        id,
        connections,
        buffer,
        0,
        1,
        fictionet_layer_udp::MIN_RECEIVE_BUFFER,
    )
}

/// `cfg` with TCP receive buffers of `receive` octets and send buffers of
/// `send`.
pub const fn tcp_buffers(cfg: SocketConfig, receive: usize, send: usize) -> SocketConfig {
    let mut cfg = cfg;
    cfg.tcp.receive_bytes = receive;
    cfg.tcp.send_bytes = send;
    cfg.tcp.runs = fictionet_layer_tcp::runs_for(send);
    cfg
}

/// A set for `cfg` on memory it owns, for sockets on `iface`.
pub fn owned<const R: usize, const MB: usize>(
    cfg: &SocketConfig,
    iface: &InterfaceOf<R, MB>,
) -> OwnedSocketSet {
    owned_socket_set(cfg, iface, UdpPortSource::new([cfg.id as u8; 32])).expect("a set")
}

/// A set for `cfg` on memory it owns whose UDP sockets may acquire IPv4.
pub fn acquiring_owned<const R: usize, const MB: usize>(
    cfg: &SocketConfig,
    iface: &InterfaceOf<R, MB>,
) -> fictionet_net::iface::AcquiringOwnedSocketSet {
    fictionet_net::iface::acquiring_owned_socket_set(
        cfg,
        iface,
        UdpPortSource::new([cfg.id as u8; 32]),
    )
    .expect("a set")
}

/// Changes the settings of the TCP socket `h` with `f`.
pub fn tcp_options<TM: fictionet_stack::sockets::TcpMemory>(
    tcp: &mut fictionet_net::socket::tcp::TcpSockets<TM>,
    h: fictionet_net::iface::TcpHandle,
    f: impl FnOnce(&mut fictionet_net::socket::tcp::TcpOptions),
) {
    let mut options = tcp.options(h).expect("a live socket");
    f(&mut options);
    tcp.set_options(h, &options).expect("settings taken");
}

/// Changes the settings of the UDP socket `h` with `f`.
pub fn udp_options<UM: fictionet_stack::sockets::UdpMemory>(
    udp: &mut fictionet_net::socket::udp::UdpSockets<UM>,
    h: fictionet_net::iface::UdpHandle,
    f: impl FnOnce(&mut fictionet_net::socket::udp::UdpOptions),
) {
    let mut options = udp.options(h).expect("a live socket");
    f(&mut options);
    udp.set_options(h, &options).expect("settings taken");
}

/// The layout of `cfg`.
pub fn layout(cfg: &SocketConfig) -> SocketLayout {
    socket_layout(cfg).expect("a layout")
}

/// A set for `cfg` on `memory`, for sockets on `iface`.
pub fn set<'a>(cfg: &SocketConfig, memory: &'a mut Memory<'a>, iface: &Interface) -> SocketSet<'a> {
    socket_set(
        cfg,
        memory.arenas(),
        iface,
        UdpPortSource::new([cfg.id as u8; 32]),
    )
    .expect("the arenas fit")
}

type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of a bare-IP link in memory; `short` lends one octet fewer
/// than asked, as a faulty device might.
pub struct Link {
    rx: Queue,
    tx: Queue,
    frame: Vec<u8>,
    pub short: bool,
    pub sent: usize,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        let len = if self.short {
            len.saturating_sub(1)
        } else {
            len
        };
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent += 1;
        let frame = std::mem::take(&mut self.frame);
        self.tx.borrow_mut().push_back(frame);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }
}

/// Two links joined in memory.
pub fn links() -> (Link, Link) {
    let (ab, ba): (Queue, Queue) = Default::default();
    let a = Link {
        rx: ba.clone(),
        tx: ab.clone(),
        frame: Vec::new(),
        short: false,
        sent: 0,
    };
    let b = Link {
        rx: ab,
        tx: ba,
        frame: Vec::new(),
        short: false,
        sent: 0,
    };
    (a, b)
}

/// An interface at 10.0.0.`host` on `device`.
pub fn interface(device: &mut Link, host: u8) -> Interface {
    let mut iface = Interface::new(
        super::config_of(HardwareAddress::Ip, u64::from(host)),
        device,
        Instant::from_millis(0),
    )
    .unwrap();
    iface
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, host), 24).unwrap())
                .expect("room");
        })
        .unwrap();
    iface
}

/// A set for `cfg` on `memory` whose UDP sockets may acquire IPv4.
pub fn acquiring_set<'a>(
    cfg: &SocketConfig,
    memory: &'a mut Memory<'a>,
    iface: &Interface,
) -> fictionet_net::iface::AcquiringSocketSet<'a> {
    fictionet_net::iface::acquiring_socket_set(
        cfg,
        memory.arenas(),
        iface,
        UdpPortSource::new([cfg.id as u8; 32]),
    )
    .expect("the arenas fit")
}
