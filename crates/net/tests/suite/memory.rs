//! Memory to lend a network; the limits the tests use; and a pair of
//! networks joined in memory.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::mem::MaybeUninit;
use std::rc::Rc;

use fictionet_core::{Address, Cidr};
use fictionet_net::Limits;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;

/// As many octets as a network with `limits` needs, with something in them.
pub fn octets_for(limits: &Limits) -> Vec<MaybeUninit<u8>> {
    vec![MaybeUninit::new(0xa5); limits.memory_bytes()]
}

type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of a link in memory, bare IP unless a test sets another
/// `medium`; `short` lends one octet fewer than asked, as a faulty device
/// might; `loopback` says that it gives the host its own packets back.
pub struct Link {
    rx: Queue,
    tx: Queue,
    frame: Vec<u8>,
    pub medium: Medium,
    pub short: bool,
    pub loopback: bool,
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
            medium: self.medium,
            max_transmission_unit: 1500,
            loopback: self.loopback,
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
        medium: Medium::Ip,
        short: false,
        loopback: false,
        sent: 0,
    };
    let b = Link {
        rx: ab,
        tx: ba,
        frame: Vec::new(),
        medium: Medium::Ip,
        short: false,
        loopback: false,
        sent: 0,
    };
    (a, b)
}

/// Limits of `connections` TCP connections of 4096-octet buffers and
/// `sockets` UDP sockets of 8 datagrams and 4096 octets a queue, with the
/// eight early runs and four resets.
pub const fn net_limits(connections: usize, sockets: usize) -> Limits {
    net_sized(connections, 4096, sockets, 8, 4096)
}

/// The limits with the numbers of `t` and `u`.
pub const fn limits_of(t: &fictionet_layer_tcp::Config, u: &fictionet_layer_udp::Config) -> Limits {
    Limits::new()
        .tcp_sockets(t.connections)
        .tcp_receive_bytes(t.receive_bytes)
        .tcp_send_bytes(t.send_bytes)
        .tcp_early_runs(t.early_runs)
        .tcp_resets(t.resets)
        .udp_sockets(u.sockets)
        .udp_datagrams(u.entries)
        .udp_queue_bytes(u.payload_bytes)
}

/// Limits of `connections` TCP connections of `buffer`-octet buffers each
/// way, and `sockets` UDP sockets of `entries` datagrams and `payload`
/// octets a queue.
pub const fn net_sized(
    connections: usize,
    buffer: usize,
    sockets: usize,
    entries: usize,
    payload: usize,
) -> Limits {
    Limits::new()
        .tcp_sockets(connections)
        .tcp_receive_bytes(buffer)
        .tcp_send_bytes(buffer)
        .udp_sockets(sockets)
        .udp_datagrams(entries)
        .udp_queue_bytes(payload)
        .tcp_early_runs(8)
}

/// Limits of `connections` TCP connections of `buffer`-octet buffers each
/// way and no UDP socket.
pub const fn net_tcp_only(connections: usize, buffer: usize) -> Limits {
    net_sized(
        connections,
        buffer,
        0,
        1,
        fictionet_layer_udp::MIN_RECEIVE_BUFFER,
    )
}

/// `limits` with TCP receive buffers of `receive` octets and send buffers
/// of `send`.
pub const fn net_tcp_buffers(limits: Limits, receive: usize, send: usize) -> Limits {
    limits.tcp_receive_bytes(receive).tcp_send_bytes(send)
}

/// A network at 10.0.0.`host` on `device` holding `limits`, its UDP ports
/// drawn from `[udp; 32]`.
pub fn net_at(device: &mut Link, host: u8, udp: u8, limits: Limits) -> fictionet_net::OwnedNet {
    let mut net = fictionet_net::Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(u64::from(host), udp),
        limits,
    )
    .build(device, Instant::from_millis(0))
    .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, host]), 24).unwrap()])
        .unwrap();
    net
}
