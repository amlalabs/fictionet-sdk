//! Memory to lend a network; the sizes of sockets the tests use; and a pair of
//! networks joined in memory.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::mem::MaybeUninit;
use std::rc::Rc;

use fictionet_core::{Address, Cidr};
use fictionet_net::Limits;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::TcpBuffers;
use fictionet_net::socket::udp::UdpBuffers;
use fictionet_net::time::Instant;

/// As many octets as a network with `limits` needs, with something in them.
pub fn octets_for(limits: &Limits<'_>) -> Vec<MaybeUninit<u8>> {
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

/// Buffers of `bytes` octets each way, with room for eight early runs.
pub const fn tcp_of(bytes: usize) -> TcpBuffers {
    TcpBuffers::new()
        .receive_bytes(bytes)
        .send_bytes(bytes)
        .early_runs(8)
}

/// Queues of `datagrams` datagrams and `bytes` octets.
pub const fn udp_of(datagrams: usize, bytes: usize) -> UdpBuffers {
    UdpBuffers::new().datagrams(datagrams).bytes(bytes)
}

/// A network at 10.0.0.`host` on `device`, its UDP ports drawn from `[udp; 32]`.
pub fn net_at(device: &mut Link, host: u8, udp: u8) -> fictionet_net::OwnedNet {
    let mut net =
        fictionet_net::Net::builder(HardwareAddress::Ip, super::secrets_of(u64::from(host), udp))
            .build(device, Instant::from_millis(0))
            .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, host]), 24).unwrap()])
        .unwrap();
    net
}
