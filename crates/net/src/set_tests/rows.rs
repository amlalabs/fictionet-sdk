//! A row and the handles that name it, and what the interface prints.

use std::alloc::Global;
use std::collections::VecDeque;
use std::format;
use std::vec::Vec;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_stack::sockets::{BindError, InvalidHandle, ListenEndpoint};

use crate::address::HardwareAddress;
use crate::iface::{HeapOf, NoHeap};
use crate::memory::{DefaultAllocator, OwnedIp, OwnedLink, OwnedTcp, OwnedUdp};
use crate::phy::{Device, DeviceCapabilities, Medium};
use crate::socket::LocalPort;
use crate::socket::tcp::{State, TcpBuffers, TcpOptions};
use crate::socket::udp::{UdpBuffers, UdpOptions};
use crate::time::Instant;
use crate::{Limits, Net, Secrets};

pub(super) const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(2).bytes(2048);

/// One end of a bare-IP link: the frames it received and the frames it
/// sent.
#[derive(Default)]
pub(super) struct Port {
    pub(super) rx: VecDeque<Vec<u8>>,
    pub(super) tx: VecDeque<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = std::vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.tx.push_back(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }
}

/// A network with the rows of its limits only: its tables do not grow.
pub(super) type FixedNet = Net<
    OwnedTcp<DefaultAllocator, NoHeap>,
    OwnedUdp<false, DefaultAllocator, NoHeap>,
    OwnedLink<DefaultAllocator>,
    OwnedIp<DefaultAllocator>,
>;

/// A network at 10.0.0.`last` of `tcp` and `udp` rows, its ISN key `isn`.
pub(super) fn net(port: &mut Port, last: u8, isn: [u8; 32], tcp: usize, udp: usize) -> FixedNet {
    let secrets = Secrets {
        tcp_sequence_numbers: isn,
        tcp_ports: [last ^ 1; 32],
        udp_ports: [last ^ 4; 32],
        ipv4_identifications: [last ^ 5; 32],
        neighbor_times: [last ^ 2; 32],
        duplicate_address_nonces: [last ^ 3; 32],
    };
    let (tcp, udp) = ([(tcp, TCP)], [(udp, UDP)]);
    let limits = Limits::new().tcp(&tcp).udp(&udp);
    let mut net = Net::builder_in(HardwareAddress::Ip, secrets, limits)
        .build_on(
            &limits,
            None,
            &mut HeapOf(Global),
            (NoHeap, NoHeap),
            port,
            Instant::ZERO,
        )
        .unwrap();
    let own = Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap();
    net.set_ip_addrs(&[own]).unwrap();
    net
}

/// Polls both at `ms` until the link is quiet.
pub(super) fn settle(
    (a, pa): (&mut FixedNet, &mut Port),
    (b, pb): (&mut FixedNet, &mut Port),
    ms: i64,
) {
    let now = Instant::from_millis(ms);
    for _ in 0..64 {
        a.poll(now, pa);
        pb.rx.append(&mut pa.tx);
        b.poll(now, pb);
        pa.rx.append(&mut pb.tx);
        if pa.rx.is_empty() {
            return;
        }
    }
    panic!("the link never went quiet");
}

#[test]
fn a_rows_next_socket_is_not_named_by_the_old_handle() {
    let mut one = net(&mut Port::default(), 7, [7; 32], 0, 1);
    let old = one.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    // Remove it through the set, keeping the handle.
    let (_, set) = one.split();
    let raw = set.udp_at(0).unwrap();
    set.remove_udp(raw).unwrap();
    let new = one.bind_udp(54, UDP, UdpOptions::new()).unwrap();
    assert_ne!(old, new);
    assert_eq!(one.udp(&old).status().err(), Some(InvalidHandle));
    assert!(one.close(old).is_err());
    assert_eq!(one.udp(&new).status().unwrap().endpoint.port, 54, "kept");
    one.close(new).unwrap();
}

#[test]
fn releasing_an_unopened_socket_frees_its_row_at_once() {
    let mut n = net(&mut Port::default(), 1, [1; 32], 2, 0);
    let (_, set) = n.split();
    let spare = set.add_tcp(&TCP).unwrap();
    let row = set.tcp_row(spare).unwrap();
    set.release_tcp(spare).unwrap();
    let again = set.add_tcp(&TCP).unwrap();
    assert_eq!(set.tcp_row(again), Ok(row));
    assert_eq!(set.tcp().status(again).unwrap().state, State::Closed);
}

#[test]
fn a_removed_socket_frees_its_only_row_and_its_handle_names_nothing() {
    let (mut pa, mut pb) = (Port::default(), Port::default());
    let mut na = net(&mut pa, 1, [1; 32], 1, 0);
    let mut nb = net(&mut pb, 2, [2; 32], 1, 0);
    let (_, sb) = nb.split();
    let server = sb.add_tcp(&TCP).unwrap();
    assert!(sb.add_tcp(&TCP).is_err(), "one row only");
    sb.tcp_mut().listen(server, 80.into()).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let client = na
        .connect(remote, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 1);
    let state = na.tcp(&client).status().unwrap().state;
    assert_eq!(state, State::Established);
    let (_, sb) = nb.split();
    let state = sb.tcp().status(server).unwrap().state;
    assert_eq!(state, State::Established);
    sb.remove_tcp(server).unwrap();
    assert!(matches!(sb.tcp().status(server), Err(InvalidHandle)));
    assert_eq!(sb.remove_tcp(server), Err(InvalidHandle));
    let reused = sb.add_tcp(&TCP).expect("the reset went to the ring");
    settle((&mut na, &mut pa), (&mut nb, &mut pb), 2);
    assert_eq!(na.tcp(&client).status().unwrap().state, State::Closed);
    let (_, sb) = nb.split();
    assert_eq!(sb.tcp_at(0), Some(reused), "the row is named again");
    assert_ne!(reused, server, "a new generation");
    assert!(matches!(sb.tcp().status(server), Err(InvalidHandle)));
    assert!(sb.tcp().status(reused).is_ok());
}

/// The bind updates the row named by the raw handle.
#[test]
fn a_bind_is_made_on_the_socket_named() {
    let mut n = net(&mut Port::default(), 1, [1; 32], 0, 2);
    let (iface, set) = n.split();
    let (first, second) = (set.add_udp(&UDP).unwrap(), set.add_udp(&UDP).unwrap());
    assert_eq!(iface.core().bind_udp(set, second, 1.into()), Ok(()));
    assert!(!set.udp().status(first).unwrap().is_open);
    assert_eq!(
        iface.core().bind_udp(set, first, 1.into()),
        Err(BindError::InUse)
    );
    assert!(!set.udp().status(first).unwrap().is_open);
    assert_eq!(iface.core().bind_udp(set, first, 2.into()), Ok(()));
}

/// An address the interface was just given may be bound to at once, with no
/// poll in between, and one it was just told to drop may not.
#[test]
fn a_bind_reads_the_addresses_the_interface_holds_now() {
    let mut n = net(&mut Port::default(), 1, [1; 32], 0, 1);
    let to = |last| ListenEndpoint {
        address: Some(Address::V4([10, 0, 9, last])),
        port: 53,
    };
    let (iface, set) = n.split();
    let u = set.add_udp(&UDP).unwrap();
    // `set` does not hear of the addresses.
    let mut other = net(&mut Port::default(), 1, [1; 32], 0, 1);
    for last in [1, 2] {
        let own = Cidr::new(Address::V4([10, 0, 9, last]), 24).unwrap();
        iface.set_ip_addrs(&[own], other.split().1).unwrap();
    }
    assert_eq!(
        iface.core().bind_udp(set, u, to(1)),
        Err(BindError::NotLocal)
    );
    assert_eq!(iface.core().bind_udp(set, u, to(2)), Ok(()));
}

/// Add, find each socket by its row, remove and add again in the freed
/// place, where the new handle is not the old one.
#[test]
fn a_set_is_walked_by_its_rows() {
    let mut n = net(&mut Port::default(), 1, [1; 32], 1, 1);
    let (iface, set) = n.split();
    let t = set.add_tcp(&TCP).unwrap();
    let u = set.add_udp(&UDP).unwrap();
    assert_eq!((set.tcp_at(0), set.tcp_at(1)), (Some(t), None));
    assert_eq!((set.udp_at(0), set.udp_at(1)), (Some(u), None));
    iface.core().bind_udp(set, u, 53.into()).unwrap();
    set.tcp_mut().listen(t, 80.into()).unwrap();
    assert!(set.tcp().status(t).unwrap().is_listening);
    assert!(set.udp().status(u).unwrap().is_open);
    set.remove_tcp(t).unwrap();
    assert_eq!(set.tcp_at(0), None);
    assert!(matches!(set.tcp().status(t), Err(InvalidHandle)));
    let again = set.add_tcp(&TCP).unwrap();
    assert_eq!(set.tcp_row(again), Ok(0));
    assert_ne!(again, t);
    assert_eq!(set.tcp_at(0), Some(again));
}

/// The ISN key is secret, so the interface's debug output must not show
/// it.
#[test]
fn debug_output_does_not_show_the_isn_key() {
    let mut n = net(&mut Port::default(), 1, [0xef; 32], 1, 0);
    let (iface, _) = n.split();
    let shown = [format!("{iface:?}"), format!("{iface:#?}")];
    for text in shown {
        assert!(!text.contains("239"), "the key's octets in {text}");
    }
}
