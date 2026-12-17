//! smoltcp 0.14's UDP socket tests (`socket::udp::test`), ported. smoltcp's
//! call its socket's `process` and `dispatch` directly; here a datagram
//! comes up through the interface's IP layer from an IPv4 packet on the
//! device, and goes out as one, so a test also sees what IP does with it.
//!
//! Differences:
//! - `test_doesnt_accept_wrong_ip`: a datagram to an address the interface
//!   does not hold never reaches UDP (RFC 1122 section 3.2.1.3: a host
//!   discards a datagram not addressed to it); the test gives the interface
//!   a second address and checks that a socket bound to the first does not
//!   take a datagram to the second.
//! - `test_doesnt_accept_wrong_port`: the datagram for no socket is answered
//!   with ICMP Port Unreachable (RFC 1122 section 4.1.3.1), which smoltcp's
//!   socket test does not see.
//! - The hop limit is kept but datagrams go with the interface's.
//! - `test_set_hop_limit_zero`: smoltcp panics on a hop limit of zero; the
//!   set refuses it with `InvalidOption`.
//! - The queues: smoltcp's `buffer(n)` holds `n` datagrams of 16 octets
//!   each; a set's queues hold the same `n` datagrams (one at least) and
//!   at least `MIN_RECEIVE_BUFFER` octets, the least a UDP queue may hold.
//!   `test_send_large_packet` fills that many octets, not 64.
//! - A socket lives in a network from its start, so the tests smoltcp runs
//!   on a bare socket run on a socket of a host's `Net`. A `Net` socket is
//!   bound when it is made (`bind_udp`): smoltcp's send before `bind` and
//!   its second `bind` have no call here, and its `close` is `net.close`,
//!   which gives the handle up.
//!   Datagrams already queued for sending stay queued for later polls.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_layer_udp::MIN_RECEIVE_BUFFER;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::UdpStatus;
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    HardwareAddress, IpAddress, IpCidr, IpEndpoint, IpListenEndpoint, Ipv4Address,
};
use fictionet_net::{Error, Limits, Net, OwnedNet, UdpMetadata, UdpSocket};

use super::memory::net_sized;

const LOCAL_PORT: u16 = 53;
const REMOTE_PORT: u16 = 49500;
const LOCAL_ADDR: Ipv4Address = Ipv4Address::new(192, 168, 1, 1);
const REMOTE_ADDR: Ipv4Address = Ipv4Address::new(192, 168, 1, 2);
const OTHER_ADDR: Ipv4Address = Ipv4Address::new(192, 168, 1, 3);
const LOCAL_END: IpEndpoint = IpEndpoint {
    addr: IpAddress::Ipv4(LOCAL_ADDR),
    port: LOCAL_PORT,
};
const REMOTE_END: IpEndpoint = IpEndpoint {
    addr: IpAddress::Ipv4(REMOTE_ADDR),
    port: REMOTE_PORT,
};
const PAYLOAD: &[u8] = b"abcdef";

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Wire {
    rx: Shared,
    tx: Shared,
    frame: Vec<u8>,
}

impl Device for Wire {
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
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// A network whose UDP queues hold `packets` datagrams, smoltcp's
/// `buffer(packets)`, and `MIN_RECEIVE_BUFFER` octets, with room for two UDP
/// sockets and one TCP connection of 64-octet buffers.
const fn limits(packets: usize) -> Limits {
    let packets = if packets == 0 { 1 } else { packets };
    net_sized(1, 64, 2, packets, MIN_RECEIVE_BUFFER)
}

struct Host {
    net: OwnedNet,
    wire: Wire,
    inbound: Shared,
    outbound: Shared,
}

impl Host {
    /// A host at `addresses` whose queues hold `packets` datagrams.
    fn new(addresses: &[Ipv4Address], packets: usize) -> Self {
        Self::with(addresses, limits(packets))
    }

    fn with(addresses: &[Ipv4Address], limits: Limits) -> Self {
        let inbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let outbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut wire = Wire {
            frame: Vec::new(),
            rx: inbound.clone(),
            tx: outbound.clone(),
        };
        let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
            .limits(limits)
            .build(&mut wire, Instant::from_millis(0))
            .unwrap();
        net.iface_mut()
            .update_ip_addrs(|a| {
                for &address in addresses {
                    a.push(IpCidr::new(IpAddress::Ipv4(address), 24).unwrap())
                        .unwrap();
                }
            })
            .unwrap();
        Self {
            net,
            wire,
            inbound,
            outbound,
        }
    }

    fn poll(&mut self) {
        let _ = self.net.poll(Instant::from_millis(0), &mut self.wire);
    }

    /// A datagram from `REMOTE_END` to `destination`:`port` arrives.
    fn deliver(&mut self, destination: Ipv4Address, port: u16, payload: &[u8]) {
        let packet = ipv4_udp(REMOTE_ADDR, destination, REMOTE_PORT, port, payload);
        self.inbound.borrow_mut().push_back(packet);
        self.poll();
    }

    /// smoltcp's `add` and `bind`: a UDP socket bound to `local`.
    fn bind(&mut self, local: impl Into<IpListenEndpoint>) -> Result<UdpSocket, Error> {
        self.net.bind_udp(local)
    }

    fn send_slice(
        &mut self,
        h: &UdpSocket,
        data: &[u8],
        to: impl Into<UdpMetadata>,
    ) -> Result<(), Error> {
        self.net.udp_mut(h).send_to(data, to)
    }

    fn recv(&mut self, h: &UdpSocket) -> Result<(Vec<u8>, UdpMetadata), Error> {
        self.net.udp_mut(h).recv_from_with(|d, m| (d.to_vec(), m))
    }

    fn status(&mut self, h: &UdpSocket) -> UdpStatus {
        self.net.udp(h).status().unwrap()
    }

    fn sent(&self) -> Vec<Vec<u8>> {
        self.outbound.borrow_mut().drain(..).collect()
    }
}

fn sum(octets: &[u8], mut acc: u32) -> u32 {
    let mut i = 0;
    while i + 1 < octets.len() {
        acc += u32::from(u16::from_be_bytes([octets[i], octets[i + 1]]));
        i += 2;
    }
    if i < octets.len() {
        acc += u32::from(octets[i]) << 8;
    }
    acc
}

fn fold(mut acc: u32) -> u16 {
    while acc > 0xffff {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    !(acc as u16)
}

/// An IPv4 packet carrying a UDP datagram, both checksums written.
fn ipv4_udp(src: Ipv4Address, dst: Ipv4Address, sport: u16, dport: u16, payload: &[u8]) -> Vec<u8> {
    let udp_len = 8 + payload.len();
    let total = 20 + udp_len;
    let mut p = vec![0u8; total];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&(total as u16).to_be_bytes());
    p[8] = 64;
    p[9] = 17;
    p[12..16].copy_from_slice(&src.octets());
    p[16..20].copy_from_slice(&dst.octets());
    let h = fold(sum(&p[..20], 0));
    p[10..12].copy_from_slice(&h.to_be_bytes());
    p[20..22].copy_from_slice(&sport.to_be_bytes());
    p[22..24].copy_from_slice(&dport.to_be_bytes());
    p[24..26].copy_from_slice(&(udp_len as u16).to_be_bytes());
    p[28..].copy_from_slice(payload);
    let mut pseudo = Vec::new();
    pseudo.extend_from_slice(&src.octets());
    pseudo.extend_from_slice(&dst.octets());
    pseudo.extend_from_slice(&[0, 17]);
    pseudo.extend_from_slice(&(udp_len as u16).to_be_bytes());
    let mut c = fold(sum(&p[20..], sum(&pseudo, 0)));
    if c == 0 {
        c = 0xffff;
    }
    p[26..28].copy_from_slice(&c.to_be_bytes());
    p
}

/// The addresses smoltcp's tests expect of a datagram from `REMOTE_END` to
/// `LOCAL_ADDR`.
fn remote_metadata_with_local() -> UdpMetadata {
    UdpMetadata::new(REMOTE_END, Some(IpAddress::Ipv4(LOCAL_ADDR)))
}

/// smoltcp refuses a bind to port 0 with `Unaddressable`; as on Linux, it
/// takes an ephemeral port here (RFC 6056), and an address the interface
/// does not hold is refused.
#[test]
fn test_bind_unaddressable() {
    let mut host = Host::new(&[LOCAL_ADDR], 0);
    assert_eq!(host.bind(REMOTE_END).err(), Some(Error::NotLocal));
    let socket = host.bind(0).unwrap();
    assert!(host.status(&socket).endpoint.port >= 1024);
}

/// The bind updates the row named by the raw handle.
#[test]
fn a_bind_is_made_on_the_socket_named() {
    use fictionet_net::socket::udp::BindError;

    let mut host = Host::new(&[LOCAL_ADDR], 0);
    let (iface, set) = host.net.split();
    iface.core().sync_sockets(set);
    let (first, second) = (set.add_udp().unwrap(), set.add_udp().unwrap());
    assert_eq!(set.udp_mut().bind(second, 1.into()), Ok(()));
    assert!(!set.udp().status(first).unwrap().is_open);
    assert_eq!(set.udp_mut().bind(first, 1.into()), Err(BindError::InUse));
    assert!(!set.udp().status(first).unwrap().is_open);
    assert_eq!(set.udp_mut().bind(first, 2.into()), Ok(()));
}

/// smoltcp's second `bind` of a bound socket is refused with
/// `InvalidState`; a `Net` socket is bound once, when it is made, and has
/// no call to bind it again. What stays: the bind is taken, and the
/// refused bind of another socket to that port leaves its row free.
#[test]
fn test_bind_twice() {
    let mut host = Host::new(&[LOCAL_ADDR], 0);
    let socket = host.bind(1);
    assert!(socket.is_ok());
    assert_eq!(host.bind(1).err(), Some(Error::InUse));
    assert!(host.bind(2).is_ok());
}

#[test]
fn test_set_hop_limit_zero() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    assert_eq!(
        host.net
            .bind_udp_with(LOCAL_PORT, |o| o.hop_limit = Some(0))
            .err(),
        Some(Error::InvalidOption)
    );
    let s = host.bind(LOCAL_PORT).unwrap();
    let mut udp = host.net.udp_mut(&s);
    let mut options = udp.options().unwrap();
    options.hop_limit = Some(0);
    assert_eq!(udp.set_options(&options), Err(Error::InvalidOption));
}

/// smoltcp's send on a socket not yet bound is refused with
/// `Unaddressable`; a `Net` socket is bound from its start, so the test
/// begins after the bind.
#[test]
fn test_send_unaddressable() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let socket = host.bind(LOCAL_PORT).unwrap();
    assert_eq!(
        host.send_slice(
            &socket,
            b"abcdef",
            IpEndpoint {
                addr: Ipv4Address::UNSPECIFIED.into(),
                ..REMOTE_END
            }
        ),
        Err(Error::Unaddressable)
    );
    assert_eq!(
        host.send_slice(
            &socket,
            b"abcdef",
            IpEndpoint {
                port: 0,
                ..REMOTE_END
            }
        ),
        Err(Error::Unaddressable)
    );
    assert_eq!(host.send_slice(&socket, b"abcdef", REMOTE_END), Ok(()));
}

#[test]
fn test_send_with_source() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let socket = host.bind(LOCAL_PORT).unwrap();
    assert_eq!(
        host.send_slice(&socket, b"abcdef", remote_metadata_with_local()),
        Ok(())
    );
}

#[test]
fn test_send_dispatch() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let h = host.bind(LOCAL_END).unwrap();
    assert!(host.status(&h).can_send);
    host.poll();
    assert!(host.sent().is_empty());
    assert_eq!(host.send_slice(&h, b"abcdef", REMOTE_END), Ok(()));
    assert_eq!(
        host.send_slice(&h, b"123456", REMOTE_END),
        Err(Error::WouldBlock)
    );
    assert!(!host.status(&h).can_send);
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(&sent[0][12..16], &LOCAL_ADDR.octets());
    assert_eq!(&sent[0][16..20], &REMOTE_ADDR.octets());
    assert_eq!(&sent[0][20..22], &LOCAL_PORT.to_be_bytes());
    assert_eq!(&sent[0][22..24], &REMOTE_PORT.to_be_bytes());
    assert_eq!(&sent[0][28..], PAYLOAD);
    // The UDP checksum is the one RFC 768 gives.
    assert_eq!(
        &sent[0][26..28],
        &ipv4_udp(LOCAL_ADDR, REMOTE_ADDR, LOCAL_PORT, REMOTE_PORT, PAYLOAD)[26..28]
    );
    assert!(host.status(&h).can_send);
}

#[test]
fn test_recv_process() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let h = host.bind(LOCAL_PORT).unwrap();
    assert!(!host.status(&h).can_recv);
    assert_eq!(host.recv(&h), Err(Error::WouldBlock));
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert!(host.status(&h).can_recv);
    // A second does not fit the one entry: dropped.
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert_eq!(
        host.recv(&h),
        Ok((b"abcdef".to_vec(), remote_metadata_with_local()))
    );
    assert!(!host.status(&h).can_recv);
}

#[test]
fn test_peek_process() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let h = host.bind(LOCAL_PORT).unwrap();
    assert_eq!(host.net.udp(&h).peek(), Err(Error::WouldBlock));
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert_eq!(
        host.net.udp(&h).peek(),
        Ok((&b"abcdef"[..], remote_metadata_with_local()))
    );
    assert_eq!(
        host.recv(&h),
        Ok((b"abcdef".to_vec(), remote_metadata_with_local()))
    );
    assert_eq!(host.net.udp(&h).peek(), Err(Error::WouldBlock));
}

#[test]
fn test_recv_truncated_slice() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let h = host.bind(LOCAL_PORT).unwrap();
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    let mut slice = [0; 4];
    assert_eq!(
        host.net.udp_mut(&h).recv_from(&mut slice[..]),
        Err(Error::Truncated)
    );
}

#[test]
fn test_peek_truncated_slice() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let h = host.bind(LOCAL_PORT).unwrap();
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    let mut slice = [0; 4];
    assert!(matches!(
        host.net.udp(&h).peek_slice(&mut slice[..]),
        Err(Error::Truncated)
    ));
    assert_eq!(
        host.net.udp_mut(&h).recv_from(&mut slice[..]),
        Err(Error::Truncated)
    );
    // smoltcp's `recv_slice` drops the datagram here; ours leaves it.
    assert!(matches!(
        host.net.udp(&h).peek_slice(&mut slice[..]),
        Err(Error::Truncated)
    ));
}

#[test]
fn test_set_hop_limit() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let s = host.bind(LOCAL_END).unwrap();
    let mut udp = host.net.udp_mut(&s);
    let mut options = udp.options().unwrap();
    options.hop_limit = Some(0x2a);
    udp.set_options(&options).unwrap();
    assert_eq!(host.net.udp(&s).options().unwrap().hop_limit, Some(0x2a));
    assert_eq!(host.send_slice(&s, b"abcdef", REMOTE_END), Ok(()));
}

#[test]
fn test_doesnt_accept_wrong_port() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let h = host.bind(LOCAL_PORT).unwrap();
    host.deliver(LOCAL_ADDR, LOCAL_PORT + 1, PAYLOAD);
    assert!(!host.status(&h).can_recv);
    // IP answers it: ICMP (protocol 1) Destination Unreachable, Port
    // Unreachable (type 3, code 3).
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0][9], 1);
    assert_eq!((sent[0][20], sent[0][21]), (3, 3));
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert!(host.status(&h).can_recv);
}

/// smoltcp binds a second socket to the port of the first on every address;
/// as on Linux that bind is refused here, so a datagram to the interface's
/// other address finds no socket.
#[test]
fn test_doesnt_accept_wrong_ip() {
    let mut host = Host::new(&[LOCAL_ADDR, OTHER_ADDR], 1);
    let ip = host.bind(LOCAL_END).unwrap();
    assert_eq!(host.bind(LOCAL_PORT).err(), Some(Error::InUse));
    host.deliver(OTHER_ADDR, LOCAL_PORT, PAYLOAD);
    assert!(!host.status(&ip).can_recv);
}

#[test]
fn test_send_large_packet() {
    let mut host = Host::new(&[LOCAL_ADDR], 4);
    let socket = host.bind(LOCAL_END).unwrap();
    let too_large = vec![7; MIN_RECEIVE_BUFFER + 1];
    assert_eq!(
        host.send_slice(&socket, &too_large, REMOTE_END),
        Err(Error::WouldBlock)
    );
    assert_eq!(
        host.send_slice(&socket, &too_large[..MIN_RECEIVE_BUFFER], REMOTE_END),
        Ok(())
    );
}

#[test]
fn test_process_empty_payload() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let h = host.bind(LOCAL_PORT).unwrap();
    host.deliver(LOCAL_ADDR, LOCAL_PORT, &[]);
    assert_eq!(
        host.recv(&h),
        Ok((Vec::new(), remote_metadata_with_local()))
    );
}

/// smoltcp's `close` unbinds and keeps the socket (`is_open` false);
/// `net.close` gives the socket up with its handle, so `is_open` has no
/// socket to ask. The port is closed after: a datagram to it is answered
/// with ICMP Port Unreachable, as for any port no socket holds.
#[test]
fn test_closing() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let socket = host.bind(LOCAL_PORT).unwrap();
    assert!(host.status(&socket).is_open);
    host.net.close(socket).unwrap();
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0][9], 1);
    assert_eq!((sent[0][20], sent[0][21]), (3, 3));
}

/// The set's own calls smoltcp's users make, reached through `net.split()`:
/// add, find each socket by its row, remove and add again in the freed
/// place, where the new handle is not the old one.
#[test]
fn test_socket_set_iterate_remove_readd() {
    use fictionet_net::iface::InvalidHandle;
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let (_, set) = host.net.split();
    let t = set.add_tcp().unwrap();
    let u = set.add_udp().unwrap();
    assert_eq!(set.tcp_at(0), Some(t));
    assert_eq!(set.udp_at(0), Some(u));
    assert_eq!(set.tcp_at(1), None);
    assert_eq!(set.udp_at(1), None);
    set.udp_mut().bind(u, 53.into()).unwrap();
    set.tcp_mut().listen(t, 80.into()).unwrap();
    assert!(set.tcp().status(t).unwrap().is_listening);
    assert!(set.udp().status(u).unwrap().is_open);
    set.remove_tcp(t).unwrap();
    assert_eq!(set.tcp_at(0), None);
    assert!(matches!(set.tcp().status(t), Err(InvalidHandle)));
    let again = set.add_tcp().unwrap();
    assert_eq!(set.tcp_row(again), Ok(0));
    assert_ne!(again, t);
    assert_eq!(set.tcp_at(0), Some(again));
}

/// `poll_at` and `poll_delay` are the layers' next deadline exactly: a
/// SYN owed is due now; once it went, the retransmission timer's second
/// (RFC 6298 section 2.1), counted from the poll that sent it.
#[test]
fn test_poll_at_is_the_next_deadline() {
    use fictionet_net::time::Duration;
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    assert_eq!(host.net.poll_at(Instant::from_millis(0)), None);
    let _h = host.net.connect(REMOTE_END, 1234).unwrap();
    let t = Instant::from_millis(5);
    assert_eq!(host.net.poll_at(t), Some(t));
    assert_eq!(host.net.poll_delay(t), Some(Duration::ZERO));
    let _ = host.net.poll(t, &mut host.wire);
    assert_eq!(host.sent().len(), 1);
    assert_eq!(host.net.poll_at(t), Some(Instant::from_millis(1005)));
    assert_eq!(host.net.poll_delay(t), Some(Duration::from_millis(1000)));
}

/// An empty datagram held in the receive buffer leaves the rest of the
/// buffer usable, as in smoltcp's packet buffer: the datagram after it is
/// queued, not dropped.
#[test]
fn test_empty_datagram_does_not_block_the_next() {
    let mut host = Host::new(&[LOCAL_ADDR], 4);
    let h = host.bind(LOCAL_PORT).unwrap();
    host.deliver(LOCAL_ADDR, LOCAL_PORT, &[]);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert_eq!(
        host.recv(&h),
        Ok((Vec::new(), remote_metadata_with_local()))
    );
    assert_eq!(
        host.recv(&h),
        Ok((b"abcdef".to_vec(), remote_metadata_with_local()))
    );
}

/// The same on the send side: an empty datagram queued does not make the
/// next `send_to` report a full buffer.
#[test]
fn test_send_after_empty_datagram() {
    let mut host = Host::new(&[LOCAL_ADDR], 4);
    let socket = host.bind(LOCAL_END).unwrap();
    assert_eq!(host.send_slice(&socket, &[], REMOTE_END), Ok(()));
    assert_eq!(host.send_slice(&socket, PAYLOAD, REMOTE_END), Ok(()));
}

/// An empty datagram left at the front of the receive buffer, once the
/// datagram before it is read, does not block the next arrival.
#[test]
fn test_empty_datagram_behind_read_data() {
    let mut host = Host::new(&[LOCAL_ADDR], 4);
    let h = host.bind(LOCAL_PORT).unwrap();
    host.deliver(LOCAL_ADDR, LOCAL_PORT, &[7; 40]);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, &[]);
    assert_eq!(host.recv(&h).map(|(d, _)| d.len()), Ok(40));
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert_eq!(host.recv(&h).map(|(d, _)| d.len()), Ok(0));
    assert_eq!(
        host.recv(&h),
        Ok((b"abcdef".to_vec(), remote_metadata_with_local()))
    );
}

/// A datagram queued before close goes at the next poll. smoltcp drops it
/// with the rest of the send buffer during close.
#[test]
fn test_close_keeps_queued_datagrams() {
    let mut host = Host::new(&[LOCAL_ADDR], 1);
    let h = host.bind(LOCAL_PORT).unwrap();
    assert_eq!(host.send_slice(&h, PAYLOAD, REMOTE_END), Ok(()));
    host.net.close(h).unwrap();
    assert!(host.sent().is_empty(), "close sends nothing");
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(&sent[0][28..], PAYLOAD);
}

/// A socket bound to the interface's second address answers from it, as
/// smoltcp's does: the datagram goes with that source address (RFC 1122
/// section 3.3.4.2: the source is one of the host's addresses).
#[test]
fn test_send_from_second_address() {
    let mut host = Host::new(&[LOCAL_ADDR, OTHER_ADDR], 1);
    let other_end = IpEndpoint::new(OTHER_ADDR.into(), LOCAL_PORT);
    let h = host.bind(other_end).unwrap();
    host.deliver(OTHER_ADDR, LOCAL_PORT, PAYLOAD);
    let (_, from) = host.recv(&h).unwrap();
    assert_eq!(host.send_slice(&h, PAYLOAD, from), Ok(()));
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(&sent[0][12..16], &OTHER_ADDR.octets());
    assert_eq!(&sent[0][16..20], &REMOTE_ADDR.octets());
    assert_eq!(&sent[0][28..], PAYLOAD);
}

/// An ICMP Port Unreachable about a datagram a socket sent from the
/// interface's second address reaches that socket (RFC 1122 section
/// 4.1.3.3; the quoted source is one of the host's addresses).
#[test]
fn test_icmp_error_about_second_address_reaches_socket() {
    let mut host = Host::new(&[LOCAL_ADDR, OTHER_ADDR], 1);
    let other_end = IpEndpoint::new(OTHER_ADDR.into(), LOCAL_PORT);
    let h = host.bind(other_end).unwrap();
    host.poll();
    let quoted = ipv4_udp(OTHER_ADDR, REMOTE_ADDR, LOCAL_PORT, REMOTE_PORT, PAYLOAD);
    let mut icmp = vec![3u8, 3, 0, 0, 0, 0, 0, 0];
    icmp.extend_from_slice(&quoted[..28]);
    let c = fold(sum(&icmp, 0));
    icmp[2..4].copy_from_slice(&c.to_be_bytes());
    let total = 20 + icmp.len();
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&(total as u16).to_be_bytes());
    p[8] = 64;
    p[9] = 1;
    p[12..16].copy_from_slice(&REMOTE_ADDR.octets());
    p[16..20].copy_from_slice(&OTHER_ADDR.octets());
    let hc = fold(sum(&p[..20], 0));
    p[10..12].copy_from_slice(&hc.to_be_bytes());
    p.extend_from_slice(&icmp);
    host.inbound.borrow_mut().push_back(p);
    host.poll();
    assert!(host.net.udp_mut(&h).take_error().unwrap().is_some());
}

/// A socket bound to the interface's second address sends from it until
/// the interface no longer holds it; what it sends after is dropped, never
/// sent from the removed address (RFC 1122 section 3.3.4.2).
#[test]
fn test_removing_an_address_invalidates_a_socket_bound_to_it() {
    let mut host = Host::new(&[LOCAL_ADDR, OTHER_ADDR], 2);
    let other_end = IpEndpoint::new(OTHER_ADDR.into(), LOCAL_PORT);
    let h = host.bind(other_end).unwrap();
    host.poll();
    assert_eq!(host.send_slice(&h, PAYLOAD, REMOTE_END), Ok(()));
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(&sent[0][12..16], &OTHER_ADDR.octets());

    host.net
        .iface_mut()
        .update_ip_addrs(|a| {
            a.clear();
            a.push(IpCidr::new(IpAddress::Ipv4(LOCAL_ADDR), 24).unwrap())
                .unwrap();
        })
        .unwrap();
    assert_eq!(host.send_slice(&h, PAYLOAD, REMOTE_END), Ok(()));
    host.poll();
    host.poll();
    assert!(host.sent().is_empty());
    assert_eq!(host.status(&h).send_queue, 0);
}

/// A datagram from a source the host does not hold is dropped, never
/// sent (RFC 1122 section 3.3.4.2), and does not hold up the datagram
/// queued after it.
#[test]
fn test_send_from_foreign_address_is_dropped() {
    let mut host = Host::new(&[LOCAL_ADDR], 2);
    let h = host.bind(LOCAL_PORT).unwrap();
    let foreign = UdpMetadata::new(REMOTE_END, Some(IpAddress::Ipv4(OTHER_ADDR)));
    assert_eq!(host.send_slice(&h, PAYLOAD, foreign), Ok(()));
    assert_eq!(host.send_slice(&h, PAYLOAD, REMOTE_END), Ok(()));
    host.poll();
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(&sent[0][12..16], &LOCAL_ADDR.octets());
}

/// A datagram larger than the interface's MTU allows is refused at
/// `send_to`, not queued and dropped at the poll: the interface does
/// not fragment (RFC 1122 section 3.3.3: no datagram larger than
/// `MMS_S`). One that fits exactly goes.
#[test]
fn test_send_larger_than_mtu_is_refused() {
    // Queues of two datagrams and 4096 octets.
    let mut host = Host::with(&[LOCAL_ADDR], net_sized(0, 64, 1, 2, 4096));
    let h = host.bind(LOCAL_PORT).unwrap();
    host.poll();
    let most = 1500 - 20 - 8;
    assert_eq!(
        host.send_slice(&h, &vec![7; most + 1], REMOTE_END),
        Err(Error::TooLarge)
    );
    assert_eq!(host.status(&h).send_queue, 0);
    assert_eq!(host.send_slice(&h, &vec![7; most], REMOTE_END), Ok(()));
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].len(), 1500);
}
