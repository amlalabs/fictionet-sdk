//! Deliver reassembled IPv4 datagrams independently of the link MTU.

mod support;

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, IpLimits, REASSEMBLY_DATA, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::udp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};

/// Linux's reassembly memory, `ipfrag_high_thresh` (4 MiB), in pages of
/// 512 data octets, one slot each.
const LINUX_REASSEMBLY_PAGES: usize = 4 * 1024 * 1024 / fictionet_layer_ip::PAGE;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Rx(Vec<u8>);
struct Tx(Shared);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        self.0.borrow_mut().push_back(packet);
        r
    }
}

/// A bare-IP device (no link header) with MTU `mtu`.
struct Bare {
    rx: Shared,
    tx: Shared,
    mtu: usize,
}

impl Device for Bare {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = self.mtu;
        caps
    }
}

fn ones(octets: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    for pair in octets.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], *pair.get(1).unwrap_or(&0)]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An IPv4 fragment from 10.0.0.2 to 10.0.0.1: UDP octets `data` at octet
/// `offset` of the whole datagram's data.
fn fragment(offset: usize, more: bool, data: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + data.len()];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + data.len()) as u16).to_be_bytes());
    p[4..6].copy_from_slice(&2932u16.to_be_bytes());
    let flags = (offset / 8) as u16 | if more { 0x2000 } else { 0 };
    p[6..8].copy_from_slice(&flags.to_be_bytes());
    p[8] = 64;
    p[9] = 17;
    p[12..16].copy_from_slice(&[10, 0, 0, 2]);
    p[16..20].copy_from_slice(&[10, 0, 0, 1]);
    let sum = ones(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[20..].copy_from_slice(data);
    p
}

/// A `payload`-octet UDP datagram (checksum zero, RFC 768: none) to port
/// 5001 of a host on a bare-IP device of MTU `mtu`, in 64-octet fragments
/// delivered in reverse order.
fn reassembled_on(mtu: usize, payload: usize) -> bool {
    reassembled_with_limit(mtu, payload, None)
}

fn reassembled_with_limit(mtu: usize, payload: usize, limit: Option<usize>) -> bool {
    let rx: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let tx: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let mut device = Bare {
        rx: rx.clone(),
        tx,
        mtu,
    };
    let mut config = Config::new(HardwareAddress::Ip);
    config.reassembly_limit = limit;
    support::seed_sources(&mut config, 3);
    let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap());
    let meta = || vec![udp::PacketMetadata::EMPTY; 8];
    let buffer = || udp::PacketBuffer::new(meta(), vec![0; 8192]);
    let mut socket = udp::Socket::new(buffer(), buffer());
    socket.bind(5001).unwrap();
    let mut set = SocketSet::new(vec![]);
    let handle = set.add(socket);
    let mut udp = vec![0x13, 0x89, 0x13, 0x89];
    udp.extend_from_slice(&((8 + payload) as u16).to_be_bytes());
    udp.extend_from_slice(&[0, 0]);
    udp.extend((0..payload).map(|i| i as u8));
    let total = udp.len();
    let mut offset = total.div_ceil(64) * 64;
    while offset > 0 {
        offset -= 64;
        let end = (offset + 64).min(total);
        rx.borrow_mut()
            .push_back(fragment(offset, end < total, &udp[offset..end]));
    }
    let _ = iface.poll(Instant::from_millis(10), &mut device, &mut set);
    let _ = iface.poll(Instant::from_millis(11), &mut device, &mut set);
    set.get_mut::<udp::Socket<'_>>(handle)
        .recv()
        .is_ok_and(|(d, _)| d.len() == payload)
}

/// The control: a datagram that fits the device MTU whole is delivered.
#[test]
fn a_reassembled_datagram_within_the_device_mtu_is_delivered() {
    assert!(reassembled_on(1500, 1400));
    assert!(reassembled_on(576, 548));
}

/// A datagram just over a small device MTU is delivered.
#[test]
fn a_reassembled_datagram_longer_than_a_576_octet_device_mtu_is_delivered() {
    assert!(
        reassembled_on(576, 556),
        "the 584-octet datagram is delivered"
    );
}

/// The stack's reassembly room, 1504 data octets (`REASSEMBLY_DATA`), on a
/// 1500-octet device: 1496 octets of UDP data, 1524 octets whole.
#[test]
fn a_reassembled_datagram_of_1524_octets_is_delivered_on_a_1500_octet_device() {
    assert!(
        reassembled_on(1500, 1496),
        "the 1524-octet datagram is delivered"
    );
}

#[test]
fn a_jumbo_device_reassembles_datagrams_larger_than_the_standard_mtu() {
    assert!(reassembled_on(9000, 3000));
}

#[test]
fn the_reassembly_limit_is_independent_of_the_device_mtu() {
    assert!(reassembled_with_limit(1500, 3000, Some(4096)));
    assert!(!reassembled_with_limit(9000, 3000, Some(2048)));
}

/// DST round 12 (N26), seeds 12013942 (ours>ours) and 12008196 (ours>smol):
/// on a 9000-octet link the host reports `MMS_R` 8980 (RFC 1122 3.4) and
/// advertises an MSS of 8960, but its reassembly holds 8976 data octets
/// (8980 rounded down to a multiple of eight): a 9000-octet datagram that
/// a router cut into fragments on its way is dropped, and the TCP segment
/// it carried is acknowledged only after it is sent again whole. RFC 1122
/// 3.3.2: the host reassembles datagrams up to `EMTU_R`; RFC 791 3.2 asks a
/// multiple of eight of every fragment but the last, not of the datagram.
#[test]
fn a_datagram_of_the_full_link_mtu_is_reassembled_whatever_its_length_mod_eight() {
    // 8976 octets of IP data, a multiple of eight, as the control; 8980, a
    // 9000-octet datagram.
    for data in [8976, 8980] {
        assert_eq!(
            full_size_reassembled(data),
            Ok(data - 8),
            "a datagram of {} octets in 1480-octet fragments on a 9000-octet link",
            data + 20
        );
    }
}

/// A UDP datagram of `data` octets of IP data to port 5001 of a host on a
/// bare-IP device of MTU 9000, in fragments of 1480 octets as a
/// 1500-octet hop cuts it: the length the socket received.
fn full_size_reassembled(data: usize) -> Result<usize, udp::RecvError> {
    let rx: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let tx: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let mut device = Bare {
        rx: rx.clone(),
        tx,
        mtu: 9000,
    };
    let mut config = Config::new(HardwareAddress::Ip);
    support::seed_sources(&mut config, 3);
    let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap());
    let meta = || vec![udp::PacketMetadata::EMPTY; 8];
    let buffer = || udp::PacketBuffer::new(meta(), vec![0; 16384]);
    let mut socket = udp::Socket::new(buffer(), buffer());
    socket.bind(5001).unwrap();
    let mut set = SocketSet::new(vec![]);
    let handle = set.add(socket);
    let payload = data - 8;
    let mut udp = vec![0x13, 0x89, 0x13, 0x89];
    udp.extend_from_slice(&((8 + payload) as u16).to_be_bytes());
    udp.extend_from_slice(&[0, 0]);
    udp.extend((0..payload).map(|i| i as u8));
    let total = udp.len();
    let mut offset = 0;
    while offset < total {
        let end = (offset + 1480).min(total);
        rx.borrow_mut()
            .push_back(fragment(offset, end < total, &udp[offset..end]));
        offset = end;
    }
    let _ = iface.poll(Instant::from_millis(10), &mut device, &mut set);
    let _ = iface.poll(Instant::from_millis(11), &mut device, &mut set);
    set.get_mut::<udp::Socket<'_>>(handle)
        .recv()
        .map(|(d, _)| d.len())
}

/// An IPv4 fragment from 10.0.0.2 to 10.0.0.1 with identification `id`:
/// UDP octets `data` at octet `offset` of the whole datagram's data.
fn fragment_with_id(id: u16, offset: usize, more: bool, data: &[u8]) -> Vec<u8> {
    let mut p = fragment(offset, more, data);
    p[4..6].copy_from_slice(&id.to_be_bytes());
    p[10..12].copy_from_slice(&[0, 0]);
    let sum = ones(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p
}

/// DST round 13 (N28), seeds 18003614 (ours>ours, IPv4: a 511-octet
/// segment in 128-octet fragments refused for 31 s), 18100239 (ours>smol,
/// IPv6: 63 s) and 18001841 (1 s): after a lossy spell, datagrams that lost
/// a fragment wait in reassembly until the timeout, and while a dozen of
/// them wait, a datagram whose every fragment arrives is refused. RFC 791
/// 3.2 reassembles per buffer identifier (source, destination, protocol,
/// identification), and RFC 1122 3.3.2 has the host reassemble datagrams up
/// to `EMTU_R` (576 at least): one datagram's fragments decide whether it is
/// delivered (`Ipv4ReassemblyContract.delivers_576`). Linux evicts nothing
/// since 4.17: a fragment is dropped while reassembly holds more than
/// `ipfrag_high_thresh` (4 MiB per namespace), so a dozen waiting
/// datagrams leave room for a whole one. The host here is given Linux's
/// 4 MiB of reassembly memory; the default is smaller, since a simulation
/// runs many hosts, and the size is a configuration value.
#[test]
fn a_complete_datagram_is_reassembled_while_others_wait_for_a_fragment() {
    for waiting in [3u16, 13, 40] {
        let rx: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let tx: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut device = Bare {
            rx: rx.clone(),
            tx,
            mtu: 1500,
        };
        let mut config = Config::new(HardwareAddress::Ip);
        support::seed_sources(&mut config, 3);
        config.ip_limits = Some(IpLimits {
            slots: LINUX_REASSEMBLY_PAGES,
            pages: LINUX_REASSEMBLY_PAGES,
            ..IpLimits::new(1500, REASSEMBLY_DATA)
        });
        let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
        iface.update_ip_addrs(|a| a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap());
        let meta = || vec![udp::PacketMetadata::EMPTY; 8];
        let buffer = || udp::PacketBuffer::new(meta(), vec![0; 8192]);
        let mut socket = udp::Socket::new(buffer(), buffer());
        socket.bind(5001).unwrap();
        let mut set = SocketSet::new(vec![]);
        let handle = set.add(socket);
        let mut udp = vec![0x13, 0x89, 0x13, 0x89];
        udp.extend_from_slice(&((8 + 483) as u16).to_be_bytes());
        udp.extend_from_slice(&[0, 0]);
        udp.extend((0..483).map(|i| i as u8));
        // 491 octets of UDP in 128-octet fragments: 0, 128, 256, 384.
        let pieces = |id: u16, whole: bool| {
            let mut out = Vec::new();
            for offset in (0..udp.len()).step_by(128) {
                let end = (offset + 128).min(udp.len());
                if end == udp.len() && !whole {
                    break;
                }
                out.push(fragment_with_id(
                    id,
                    offset,
                    end < udp.len(),
                    &udp[offset..end],
                ));
            }
            out
        };
        for k in 0..waiting {
            rx.borrow_mut().extend(pieces(0x9000 + k, false));
            let _ = iface.poll(
                Instant::from_millis(10 + i64::from(k)),
                &mut device,
                &mut set,
            );
        }
        rx.borrow_mut().extend(pieces(0x7000, true));
        let _ = iface.poll(Instant::from_millis(1000), &mut device, &mut set);
        let _ = iface.poll(Instant::from_millis(1001), &mut device, &mut set);
        let got = set
            .get_mut::<udp::Socket<'_>>(handle)
            .recv()
            .map(|(d, _)| d.len());
        assert_eq!(
            got,
            Ok(483),
            "a whole 511-octet datagram while {waiting} others wait for their last fragment"
        );
    }
}
