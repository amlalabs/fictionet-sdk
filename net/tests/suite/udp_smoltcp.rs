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
//!   take a datagram to the second, and one bound to a port alone does.
//! - `test_doesnt_accept_wrong_port`: the datagram for no socket is answered
//!   with ICMP Port Unreachable (RFC 1122 section 4.1.3.1), which smoltcp's
//!   socket test does not see.
//! - The hop limit is kept but datagrams go with the interface's.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::udp::{
    BindError, PacketBuffer, PacketMetadata, RecvError, SendError, Socket, UdpMetadata,
};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address};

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
}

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

impl Device for Wire {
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
        caps.max_transmission_unit = 1500;
        caps
    }
}

/// smoltcp's `buffer`: `packets` entries and 16 octets each.
fn buffer(packets: usize) -> PacketBuffer<'static> {
    PacketBuffer::new(
        (0..packets)
            .map(|_| PacketMetadata::EMPTY)
            .collect::<Vec<_>>(),
        vec![0; 16 * packets],
    )
}

struct Host {
    iface: Interface,
    wire: Wire,
    set: SocketSet<'static>,
    inbound: Shared,
    outbound: Shared,
}

impl Host {
    fn new(addresses: &[Ipv4Address]) -> Self {
        let inbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let outbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut wire = Wire {
            rx: inbound.clone(),
            tx: outbound.clone(),
        };
        let mut iface = Interface::new(
            super::config_of(HardwareAddress::Ip, 1),
            &mut wire,
            Instant::from_millis(0),
        );
        iface.update_ip_addrs(|a| {
            for &address in addresses {
                a.push(IpCidr::new(IpAddress::Ipv4(address), 24)).unwrap();
            }
        });
        Self {
            iface,
            wire,
            set: SocketSet::new(vec![]),
            inbound,
            outbound,
        }
    }

    fn poll(&mut self) {
        let _ = self
            .iface
            .poll(Instant::from_millis(0), &mut self.wire, &mut self.set);
    }

    /// A datagram from `REMOTE_END` to `destination`:`port` arrives.
    fn deliver(&mut self, destination: Ipv4Address, port: u16, payload: &[u8]) {
        let packet = ipv4_udp(REMOTE_ADDR, destination, REMOTE_PORT, port, payload);
        self.inbound.borrow_mut().push_back(packet);
        self.poll();
    }

    fn socket(&mut self, handle: SocketHandle) -> &mut Socket<'static> {
        self.set.get_mut::<Socket<'static>>(handle)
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

/// The local-addressed metadata smoltcp's tests expect of a datagram from
/// `REMOTE_END` to `LOCAL_ADDR`.
fn remote_metadata_with_local() -> UdpMetadata {
    UdpMetadata {
        local_address: Some(LOCAL_ADDR.into()),
        ..REMOTE_END.into()
    }
}

#[test]
fn test_bind_unaddressable() {
    let mut socket = Socket::new(buffer(0), buffer(0));
    assert_eq!(socket.bind(0), Err(BindError::Unaddressable));
}

#[test]
fn test_bind_twice() {
    let mut socket = Socket::new(buffer(0), buffer(0));
    assert_eq!(socket.bind(1), Ok(()));
    assert_eq!(socket.bind(2), Err(BindError::InvalidState));
}

#[test]
#[should_panic(expected = "the time-to-live value of a packet must not be zero")]
fn test_set_hop_limit_zero() {
    let mut s = Socket::new(buffer(0), buffer(1));
    s.set_hop_limit(Some(0));
}

#[test]
fn test_send_unaddressable() {
    let mut socket = Socket::new(buffer(0), buffer(1));
    assert_eq!(
        socket.send_slice(b"abcdef", REMOTE_END),
        Err(SendError::Unaddressable)
    );
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    assert_eq!(
        socket.send_slice(
            b"abcdef",
            IpEndpoint {
                addr: Ipv4Address::UNSPECIFIED.into(),
                ..REMOTE_END
            }
        ),
        Err(SendError::Unaddressable)
    );
    assert_eq!(
        socket.send_slice(
            b"abcdef",
            IpEndpoint {
                port: 0,
                ..REMOTE_END
            }
        ),
        Err(SendError::Unaddressable)
    );
    assert_eq!(socket.send_slice(b"abcdef", REMOTE_END), Ok(()));
}

#[test]
fn test_send_with_source() {
    let mut socket = Socket::new(buffer(0), buffer(1));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    assert_eq!(
        socket.send_slice(b"abcdef", remote_metadata_with_local()),
        Ok(())
    );
}

#[test]
fn test_send_dispatch() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(0), buffer(1));
    assert_eq!(socket.bind(LOCAL_END), Ok(()));
    let h = host.set.add(socket);
    assert!(host.socket(h).can_send());
    host.poll();
    assert!(host.sent().is_empty());
    assert_eq!(host.socket(h).send_slice(b"abcdef", REMOTE_END), Ok(()));
    assert_eq!(
        host.socket(h).send_slice(b"123456", REMOTE_END),
        Err(SendError::BufferFull)
    );
    assert!(!host.socket(h).can_send());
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
    assert!(host.socket(h).can_send());
}

#[test]
fn test_recv_process() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(1), buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    assert!(!host.socket(h).can_recv());
    assert_eq!(host.socket(h).recv(), Err(RecvError::Exhausted));
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert!(host.socket(h).can_recv());
    // A second does not fit the one entry: dropped.
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert_eq!(
        host.socket(h).recv(),
        Ok((&b"abcdef"[..], remote_metadata_with_local()))
    );
    assert!(!host.socket(h).can_recv());
}

#[test]
fn test_peek_process() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(1), buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    assert_eq!(host.socket(h).peek(), Err(RecvError::Exhausted));
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert_eq!(
        host.socket(h).peek(),
        Ok((&b"abcdef"[..], &remote_metadata_with_local()))
    );
    assert_eq!(
        host.socket(h).recv(),
        Ok((&b"abcdef"[..], remote_metadata_with_local()))
    );
    assert_eq!(host.socket(h).peek(), Err(RecvError::Exhausted));
}

#[test]
fn test_recv_truncated_slice() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(1), buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    let mut slice = [0; 4];
    assert_eq!(
        host.socket(h).recv_slice(&mut slice[..]),
        Err(RecvError::Truncated)
    );
}

#[test]
fn test_peek_truncated_slice() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(1), buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    let mut slice = [0; 4];
    assert!(matches!(
        host.socket(h).peek_slice(&mut slice[..]),
        Err(RecvError::Truncated)
    ));
    assert_eq!(
        host.socket(h).recv_slice(&mut slice[..]),
        Err(RecvError::Truncated)
    );
    assert!(matches!(
        host.socket(h).peek_slice(&mut slice[..]),
        Err(RecvError::Exhausted)
    ));
}

#[test]
fn test_set_hop_limit() {
    let mut s = Socket::new(buffer(0), buffer(1));
    assert_eq!(s.bind(LOCAL_END), Ok(()));
    s.set_hop_limit(Some(0x2a));
    assert_eq!(s.hop_limit(), Some(0x2a));
    assert_eq!(s.send_slice(b"abcdef", REMOTE_END), Ok(()));
}

#[test]
fn test_doesnt_accept_wrong_port() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(1), buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    host.deliver(LOCAL_ADDR, LOCAL_PORT + 1, PAYLOAD);
    assert!(!host.socket(h).can_recv());
    // IP answers it: ICMP (protocol 1) Destination Unreachable, Port
    // Unreachable (type 3, code 3).
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0][9], 1);
    assert_eq!((sent[0][20], sent[0][21]), (3, 3));
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert!(host.socket(h).can_recv());
}

#[test]
fn test_doesnt_accept_wrong_ip() {
    let mut host = Host::new(&[LOCAL_ADDR, OTHER_ADDR]);
    let mut port_bound = Socket::new(buffer(1), buffer(0));
    assert_eq!(port_bound.bind(LOCAL_PORT), Ok(()));
    let mut ip_bound = Socket::new(buffer(1), buffer(0));
    assert_eq!(ip_bound.bind(LOCAL_END), Ok(()));
    let ip = host.set.add(ip_bound);
    let port = host.set.add(port_bound);
    host.deliver(OTHER_ADDR, LOCAL_PORT, PAYLOAD);
    assert!(!host.socket(ip).can_recv());
    assert!(host.socket(port).can_recv());
}

#[test]
fn test_send_large_packet() {
    let mut socket = Socket::new(buffer(0), buffer(4));
    assert_eq!(socket.bind(LOCAL_END), Ok(()));
    let too_large = b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdefx";
    assert_eq!(
        socket.send_slice(too_large, REMOTE_END),
        Err(SendError::BufferFull)
    );
    assert_eq!(socket.send_slice(&too_large[..16 * 4], REMOTE_END), Ok(()));
}

#[test]
fn test_process_empty_payload() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let meta = Box::leak(Box::new([PacketMetadata::EMPTY]));
    let recv_buffer = PacketBuffer::new(&mut meta[..], vec![]);
    let mut socket = Socket::new(recv_buffer, buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, &[]);
    assert_eq!(
        host.socket(h).recv(),
        Ok((&[][..], remote_metadata_with_local()))
    );
}

#[test]
fn test_closing() {
    let meta = Box::leak(Box::new([PacketMetadata::EMPTY]));
    let recv_buffer = PacketBuffer::new(&mut meta[..], vec![]);
    let mut socket = Socket::new(recv_buffer, buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    assert!(socket.is_open());
    socket.close();
    assert!(!socket.is_open());
}

/// The set's own calls smoltcp's users make: add, iterate in handle
/// order, remove and add again in the freed place.
#[test]
fn test_socket_set_iterate_remove_readd() {
    use fictionet_net::socket::{Socket as Any, tcp};
    let mut set = SocketSet::new(vec![]);
    let t = set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 64]),
        tcp::SocketBuffer::new(vec![0; 64]),
    ));
    let u = set.add(Socket::new(buffer(1), buffer(1)));
    let handles: Vec<_> = set.iter().map(|(h, _)| h).collect();
    assert_eq!(handles, vec![t, u]);
    for (_, socket) in set.iter_mut() {
        match socket {
            Any::Tcp(_) => unreachable!("iter_mut gives no TCP socket"),
            Any::Udp(s) => s.bind(53).unwrap(),
            #[cfg(feature = "socket-dhcpv4")]
            Any::Dhcpv4(_) => {}
            #[cfg(feature = "socket-dns")]
            Any::Dns(_) => {}
        }
    }
    set.get_mut::<tcp::Socket<'_>>(t).listen(80).unwrap();
    assert!(set.get::<tcp::Socket<'_>>(t).is_listening());
    assert!(set.get::<Socket<'_>>(u).is_open());
    let removed = set.remove(t);
    assert!(matches!(removed, Any::Tcp(_)));
    assert_eq!(set.iter().count(), 1);
    let again = set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 64]),
        tcp::SocketBuffer::new(vec![0; 64]),
    ));
    assert_eq!(again, t);
    assert_eq!(set.iter().count(), 2);
}

/// `poll_at` and `poll_delay` are the layers' next deadline exactly: a
/// SYN owed is due now; once it went, the retransmission timer's second
/// (RFC 6298 section 2.1), counted from the poll that sent it.
#[test]
fn test_poll_at_is_the_next_deadline() {
    use fictionet_net::socket::tcp;
    use fictionet_net::time::Duration;
    let mut host = Host::new(&[LOCAL_ADDR]);
    let h = host.set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 64]),
        tcp::SocketBuffer::new(vec![0; 64]),
    ));
    assert_eq!(host.iface.poll_at(Instant::from_millis(0), &host.set), None);
    let cx = host.iface.context();
    host.set
        .get_mut::<tcp::Socket<'_>>(h)
        .connect(cx, REMOTE_END, 1234)
        .unwrap();
    let t = Instant::from_millis(5);
    assert_eq!(host.iface.poll_at(t, &host.set), Some(t));
    assert_eq!(host.iface.poll_delay(t, &host.set), Some(Duration::ZERO));
    let _ = host.iface.poll(t, &mut host.wire, &mut host.set);
    assert_eq!(host.sent().len(), 1);
    assert_eq!(
        host.iface.poll_at(t, &host.set),
        Some(Instant::from_millis(1005))
    );
    assert_eq!(
        host.iface.poll_delay(t, &host.set),
        Some(Duration::from_millis(1000))
    );
}

/// An empty datagram held in the receive buffer leaves the rest of the
/// buffer usable, as in smoltcp's packet buffer: the datagram after it is
/// queued, not dropped.
#[test]
fn test_empty_datagram_does_not_block_the_next() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(4), buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, &[]);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert_eq!(
        host.socket(h).recv(),
        Ok((&[][..], remote_metadata_with_local()))
    );
    assert_eq!(
        host.socket(h).recv(),
        Ok((&b"abcdef"[..], remote_metadata_with_local()))
    );
}

/// The same on the send side: an empty datagram queued does not make the
/// next `send_slice` report a full buffer.
#[test]
fn test_send_after_empty_datagram() {
    let mut socket = Socket::new(buffer(0), buffer(4));
    assert_eq!(socket.bind(LOCAL_END), Ok(()));
    assert_eq!(socket.send_slice(&[], REMOTE_END), Ok(()));
    assert_eq!(socket.send_slice(PAYLOAD, REMOTE_END), Ok(()));
}

/// An empty datagram left at the front of the receive buffer, once the
/// datagram before it is read, does not block the next arrival.
#[test]
fn test_empty_datagram_behind_read_data() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(4), buffer(0));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, &[7; 40]);
    host.deliver(LOCAL_ADDR, LOCAL_PORT, &[]);
    assert_eq!(host.socket(h).recv().map(|(d, _)| d.len()), Ok(40));
    host.deliver(LOCAL_ADDR, LOCAL_PORT, PAYLOAD);
    assert_eq!(host.socket(h).recv().map(|(d, _)| d.len()), Ok(0));
    assert_eq!(
        host.socket(h).recv(),
        Ok((&b"abcdef"[..], remote_metadata_with_local()))
    );
}

/// `close` empties both buffers, as smoltcp's does: a datagram queued and
/// not yet sent never goes after it.
#[test]
fn test_close_drops_queued_datagrams() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(1), buffer(1));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    assert_eq!(host.socket(h).send_slice(PAYLOAD, REMOTE_END), Ok(()));
    host.socket(h).close();
    assert_eq!(host.socket(h).send_queue(), 0);
    host.poll();
    assert!(host.sent().is_empty());
}

/// A socket bound to the interface's second address answers from it, as
/// smoltcp's does: the datagram goes with that source address (RFC 1122
/// section 3.3.4.2: the source is one of the host's addresses).
#[test]
fn test_send_from_second_address() {
    let mut host = Host::new(&[LOCAL_ADDR, OTHER_ADDR]);
    let mut socket = Socket::new(buffer(1), buffer(1));
    let other_end = IpEndpoint::new(OTHER_ADDR.into(), LOCAL_PORT);
    assert_eq!(socket.bind(other_end), Ok(()));
    let h = host.set.add(socket);
    host.deliver(OTHER_ADDR, LOCAL_PORT, PAYLOAD);
    let (_, from) = host.socket(h).recv().map(|(d, m)| (d.to_vec(), m)).unwrap();
    assert_eq!(host.socket(h).send_slice(PAYLOAD, from), Ok(()));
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
    let mut host = Host::new(&[LOCAL_ADDR, OTHER_ADDR]);
    let mut socket = Socket::new(buffer(1), buffer(1));
    let other_end = IpEndpoint::new(OTHER_ADDR.into(), LOCAL_PORT);
    assert_eq!(socket.bind(other_end), Ok(()));
    let h = host.set.add(socket);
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
    assert!(host.socket(h).take_icmp_error().is_some());
}

/// A socket bound to the interface's second address sends from it until
/// the interface no longer holds it; what it sends after is dropped, never
/// sent from the removed address (RFC 1122 section 3.3.4.2).
#[test]
fn test_removing_an_address_invalidates_a_socket_bound_to_it() {
    let mut host = Host::new(&[LOCAL_ADDR, OTHER_ADDR]);
    let mut socket = Socket::new(buffer(0), buffer(2));
    let other_end = IpEndpoint::new(OTHER_ADDR.into(), LOCAL_PORT);
    assert_eq!(socket.bind(other_end), Ok(()));
    let h = host.set.add(socket);
    host.poll();
    assert_eq!(host.socket(h).send_slice(PAYLOAD, REMOTE_END), Ok(()));
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(&sent[0][12..16], &OTHER_ADDR.octets());

    host.iface.update_ip_addrs(|a| {
        a.clear();
        a.push(IpCidr::new(IpAddress::Ipv4(LOCAL_ADDR), 24))
            .unwrap();
    });
    assert_eq!(host.socket(h).send_slice(PAYLOAD, REMOTE_END), Ok(()));
    host.poll();
    host.poll();
    assert!(host.sent().is_empty());
    assert_eq!(host.socket(h).send_queue(), 0);
}

/// A datagram from a source the host does not hold is dropped, never
/// sent (RFC 1122 section 3.3.4.2), and does not hold up the datagram
/// queued after it.
#[test]
fn test_send_from_foreign_address_is_dropped() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let mut socket = Socket::new(buffer(0), buffer(2));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    let foreign = UdpMetadata {
        local_address: Some(OTHER_ADDR.into()),
        ..REMOTE_END.into()
    };
    assert_eq!(host.socket(h).send_slice(PAYLOAD, foreign), Ok(()));
    assert_eq!(host.socket(h).send_slice(PAYLOAD, REMOTE_END), Ok(()));
    host.poll();
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(&sent[0][12..16], &LOCAL_ADDR.octets());
}

/// A datagram larger than the interface's MTU allows is refused at
/// `send_slice`, not queued and dropped at the poll: the interface does
/// not fragment (RFC 1122 section 3.3.3: no datagram larger than
/// `MMS_S`). One that fits exactly goes.
#[test]
fn test_send_larger_than_mtu_is_refused() {
    let mut host = Host::new(&[LOCAL_ADDR]);
    let big = |n| PacketBuffer::new(vec![PacketMetadata::EMPTY; n], vec![0; 4096]);
    let mut socket = Socket::new(big(1), big(2));
    assert_eq!(socket.bind(LOCAL_PORT), Ok(()));
    let h = host.set.add(socket);
    host.poll();
    let most = 1500 - 20 - 8;
    assert_eq!(
        host.socket(h).send_slice(&vec![7; most + 1], REMOTE_END),
        Err(SendError::TooLarge)
    );
    assert_eq!(host.socket(h).send_queue(), 0);
    assert_eq!(
        host.socket(h).send_slice(&vec![7; most], REMOTE_END),
        Ok(())
    );
    host.poll();
    let sent = host.sent();
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].len(), 1500);
}
