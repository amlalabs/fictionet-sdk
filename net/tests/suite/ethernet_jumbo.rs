//! Send UDP datagrams across an Ethernet device with a jumbo MTU.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{OwnedTcp, OwnedUdp, message_arena, reassembly_arena};
use fictionet_net::{Net, UdpSocket};

/// A network whose interface is configured for a 9000-octet link.
type JumboNet = Net<OwnedTcp, OwnedUdp<false>, { reassembly_arena(MTU) }, { message_arena(MTU) }>;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

use super::memory::net_sized;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// The device MTU: an IP datagram of up to 9000 octets.
const MTU: usize = 9000;

struct Pipe {
    rx: Shared,
    tx: Shared,
    frame: Vec<u8>,
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let packet = core::mem::take(&mut self.frame);
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            // smoltcp's convention: the Ethernet frame without its FCS.
            max_transmission_unit: MTU + 14,
            ..DeviceCapabilities::default()
        }
    }
}

/// A network at 10.0.0.`last` on `device`, its sockets' memory `limits`.
fn net(device: &mut Pipe, last: u8, seed: u64, limits: fictionet_net::Limits) -> JumboNet {
    let config = super::net_config_of(
        HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        seed,
        last,
    );
    let mut net = Net::builder(config)
        .limits(limits)
        .ip_arenas()
        .build(device, Instant::from_millis(0))
        .unwrap();
    net.iface_mut()
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap())
                .unwrap();
        })
        .unwrap();
    net
}

struct World {
    a: JumboNet,
    b: JumboNet,
    da: Pipe,
    db: Pipe,
    ua: UdpSocket,
    ub: UdpSocket,
    /// Frames A put on the link, by length.
    a_sent: Vec<usize>,
}

impl World {
    fn new() -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = Pipe {
            frame: Vec::new(),
            rx: x.clone(),
            tx: y.clone(),
        };
        let mut db = Pipe {
            frame: Vec::new(),
            rx: y,
            tx: x,
        };
        // Queues of 8 datagrams and 4 MTUs of octets.
        let mut a = net(&mut da, 1, 1, net_sized(0, 4096, 1, 8, 4 * MTU));
        let mut b = net(&mut db, 2, 2, net_sized(0, 4096, 1, 8, 4 * MTU));
        let ua = a.bind_udp(5000).unwrap();
        let ub = b.bind_udp(5001).unwrap();
        Self {
            a,
            b,
            da,
            db,
            ua,
            ub,
            a_sent: Vec::new(),
        }
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(0);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da);
            self.a_sent.extend(self.da.tx.borrow().iter().map(Vec::len));
            self.b.poll(now, &mut self.db);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }
}

/// Sends `len` octets from A to B; what B got and the lengths of the
/// frames A put on the link.
fn send(len: usize) -> (Option<Vec<u8>>, Vec<usize>) {
    let mut w = World::new();
    let data: Vec<u8> = (0..len).map(|i| i as u8).collect();
    let to = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 5001);
    w.a.udp_mut(&w.ua)
        .send_to(&data, to)
        .expect("the socket takes a datagram that fits the device MTU");
    for _ in 0..4 {
        w.settle();
    }
    let got = w.b.udp_mut(&w.ub).recv_from_with(|d, _| d.to_vec()).ok();
    assert!(
        got.as_ref().is_none_or(|g| *g == data),
        "the data arrives intact"
    );
    (got, w.a_sent)
}

/// The same path with a datagram under 1500 octets: it arrives.
#[test]
fn a_datagram_under_1500_octets_crosses_a_9000_octet_link() {
    let (got, sent) = send(1400);
    assert_eq!(got.map(|g| g.len()), Some(1400), "frames A sent: {sent:?}");
}

/// The jumbo datagram: 1504 octets from 10.0.0.1 to 10.0.0.2 on a
/// 9000-octet link, a 1532-octet IP datagram. It must arrive, in one frame.
#[test]
fn a_datagram_over_1500_octets_crosses_a_9000_octet_link() {
    let (got, sent) = send(1504);
    assert_eq!(
        got.map(|g| g.len()),
        Some(1504),
        "the 1504-octet datagram reaches the other host (frames A sent, by length: {sent:?})"
    );
    assert!(
        sent.contains(&(14 + 20 + 8 + 1504)),
        "it went as one 1546-octet frame (frames A sent, by length: {sent:?})"
    );
}
