//! Security checks of the interface's secrets. Each consumer of
//! randomness has a source of its own, so what one shows the link (DHCP's
//! transaction ids and jitter, TCP's ephemeral ports) does not determine
//! the key of TCP's ISNs, and debug output shows no key.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_net::iface::{Config, Interface, SocketSet, SocketStorage};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::dhcpv4::Socket as DhcpSocket;
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

const CLIENT_MAC: EthernetAddress = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x10]);
const SERVER_MAC: [u8; 6] = [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0xee];
const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
const CLIENT_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 50);

struct QueueDevice {
    rx: VecDeque<Vec<u8>>,
    tx: VecDeque<Vec<u8>>,
}

struct VecRx(Vec<u8>);
impl RxToken for VecRx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

struct VecTx<'a>(&'a mut VecDeque<Vec<u8>>);
impl TxToken for VecTx<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut buf = vec![0u8; len];
        let res = f(&mut buf);
        self.0.push_back(buf);
        res
    }
}

impl Device for QueueDevice {
    type RxToken<'a>
        = VecRx
    where
        Self: 'a;
    type TxToken<'a>
        = VecTx<'a>
    where
        Self: 'a;

    fn receive(&mut self, _timestamp: Instant) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
        let frame = self.rx.pop_front()?;
        Some((VecRx(frame), VecTx(&mut self.tx)))
    }

    fn transmit(&mut self, _timestamp: Instant) -> Option<Self::TxToken<'_>> {
        Some(VecTx(&mut self.tx))
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = 1514;
        caps
    }
}

/// The DHCP payload of `frame` when it is an IPv4 UDP datagram to port 67.
fn dhcp_payload(frame: &[u8]) -> Option<Vec<u8>> {
    if frame.len() < 42 || frame[12..14] != [0x08, 0x00] {
        return None;
    }
    let ip = &frame[14..];
    let ihl = usize::from(ip[0] & 0x0f) * 4;
    if ip[9] != 17 {
        return None;
    }
    let udp = &ip[ihl..];
    if u16::from_be_bytes([udp[2], udp[3]]) != 67 {
        return None;
    }
    let ulen = usize::from(u16::from_be_bytes([udp[4], udp[5]]));
    Some(udp[8..ulen].to_vec())
}

/// The ARP reply of `mac` at `ip` to the ARP request `request`.
fn arp_reply(request: &[u8], mac: [u8; 6], ip: Ipv4Address) -> Vec<u8> {
    let mut f = vec![0u8; 42];
    f[0..6].copy_from_slice(&request[6..12]);
    f[6..12].copy_from_slice(&mac);
    f[12..14].copy_from_slice(&[0x08, 0x06]);
    let arp = &mut f[14..];
    arp[0..2].copy_from_slice(&[0, 1]);
    arp[2..4].copy_from_slice(&[0x08, 0x00]);
    arp[4] = 6;
    arp[5] = 4;
    arp[6..8].copy_from_slice(&[0, 2]);
    arp[8..14].copy_from_slice(&mac);
    arp[14..18].copy_from_slice(&ip.octets());
    arp[18..24].copy_from_slice(&request[22..28]);
    arp[24..28].copy_from_slice(&request[28..32]);
    f
}

/// The TCP sequence number of `frame` when it is a TCP SYN.
fn syn_sequence(frame: &[u8]) -> Option<u32> {
    if frame.len() < 54 || frame[12..14] != [0x08, 0x00] {
        return None;
    }
    let ip = &frame[14..];
    let ihl = usize::from(ip[0] & 0x0f) * 4;
    if ip[9] != 6 {
        return None;
    }
    let tcp = &ip[ihl..];
    if tcp[13] & 0x02 == 0 {
        return None;
    }
    Some(u32::from_be_bytes([tcp[4], tcp[5], tcp[6], tcp[7]]))
}

/// What an observer on the link sees of an interface built from `cfg`: the
/// transaction id of each of its first four DHCPDISCOVERs and when it went,
/// then the sequence number of the SYN it sends once it has an address.
fn dhcp_then_syn(cfg: Config) -> (Vec<(i64, u32)>, u32) {
    let mut device = QueueDevice {
        rx: VecDeque::new(),
        tx: VecDeque::new(),
    };
    let mut iface = Interface::new(cfg, &mut device, Instant::ZERO);
    let mut storage: [SocketStorage<'_>; 2] = Default::default();
    let mut sockets = SocketSet::new(&mut storage[..]);
    let dhcp = sockets.add(DhcpSocket::new());
    let mut now = Instant::ZERO;

    let mut sends: Vec<(i64, u32)> = Vec::new();
    for _ in 0..200 {
        let _ = iface.poll(now, &mut device, &mut sockets);
        for f in device.tx.drain(..) {
            if let Some(p) = dhcp_payload(&f) {
                let xid = u32::from_be_bytes([p[4], p[5], p[6], p[7]]);
                sends.push((now.total_millis(), xid));
            }
        }
        if sends.len() >= 4 {
            break;
        }
        match iface.poll_at(now, &sockets) {
            Some(at) if at > now => now = at,
            _ => now += fictionet_net::time::Duration::from_millis(1),
        }
    }
    assert!(sends.len() >= 4, "four DHCPDISCOVERs: {sends:?}");

    let _ = sockets.remove(dhcp);
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(CLIENT_IP), 24)).unwrap();
    });
    let rx = tcp::SocketBuffer::new(vec![0u8; 4096]);
    let tx = tcp::SocketBuffer::new(vec![0u8; 4096]);
    let handle = sockets.add(tcp::Socket::new(rx, tx));
    now += fictionet_net::time::Duration::from_millis(5000);
    sockets
        .get_mut::<tcp::Socket<'_>>(handle)
        .connect(iface.context(), (IpAddress::Ipv4(SERVER_IP), 80), 40000)
        .unwrap();
    for _ in 0..4 {
        let _ = iface.poll(now, &mut device, &mut sockets);
        let sent: Vec<Vec<u8>> = device.tx.drain(..).collect();
        for f in &sent {
            if f[12..14] == [0x08, 0x06] {
                device.rx.push_back(arp_reply(f, SERVER_MAC, SERVER_IP));
            }
            if let Some(isn) = syn_sequence(f) {
                return (sends, isn);
            }
        }
    }
    panic!("the SYN went")
}

/// The DHCP client broadcasts its transaction ids and, in when it
/// retransmits, its jitter to the whole link. They come from the DHCP
/// source alone, so they must not determine the key of TCP's ISNs (RFC
/// 6528 section 3: F() is no more secure than its secret key). Two hosts
/// with one DHCP source send the same DHCPDISCOVERs at the same times,
/// and different ISNs when their keys differ, even in the key's last
/// octet alone.
#[test]
fn dhcp_broadcasts_do_not_determine_the_isn_key() {
    let key = [0x11; 32];
    let mut last_octet = key;
    last_octet[31] ^= 1;
    let (sends_a, isn_a) = dhcp_then_syn(sources([0x5a; 32], key));
    let (sends_b, isn_b) = dhcp_then_syn(sources([0x5a; 32], last_octet));
    assert_eq!(sends_a, sends_b, "one DHCP source sends one way");
    assert_ne!(
        isn_a, isn_b,
        "keys that differ in their last octet gave one ISN {isn_a:#010x}"
    );
}

/// The source port and sequence number of the SYN an interface built from
/// `cfg` sends for a connection whose local port it picks itself.
fn first_syn(cfg: Config) -> (u16, u32) {
    let mut device = QueueDevice {
        rx: VecDeque::new(),
        tx: VecDeque::new(),
    };
    let mut iface = Interface::new(cfg, &mut device, Instant::ZERO);
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(CLIENT_IP), 24)).unwrap();
    });
    let mut storage: [SocketStorage<'_>; 1] = Default::default();
    let mut sockets = SocketSet::new(&mut storage[..]);
    let rx = tcp::SocketBuffer::new(vec![0u8; 4096]);
    let tx = tcp::SocketBuffer::new(vec![0u8; 4096]);
    let handle = sockets.add(tcp::Socket::new(rx, tx));
    sockets
        .get_mut::<tcp::Socket<'_>>(handle)
        .connect(iface.context(), (IpAddress::Ipv4(SERVER_IP), 80), 0)
        .unwrap();
    let now = Instant::from_millis(1000);
    for _ in 0..4 {
        let _ = iface.poll(now, &mut device, &mut sockets);
        let sent: Vec<Vec<u8>> = device.tx.drain(..).collect();
        for f in &sent {
            if f[12..14] == [0x08, 0x06] {
                device.rx.push_back(arp_reply(f, SERVER_MAC, SERVER_IP));
            }
            if let Some(isn) = syn_sequence(f) {
                let tcp = &f[14 + usize::from(f[14] & 0x0f) * 4..];
                return (u16::from_be_bytes([tcp[0], tcp[1]]), isn);
            }
        }
    }
    panic!("the SYN went")
}

/// Interface settings whose port source is `ports` and whose ISN key is
/// `isn_key`, every other source fixed.
fn sources(ports: [u8; 32], isn_key: [u8; 32]) -> Config {
    Config::new(
        HardwareAddress::Ethernet(CLIENT_MAC),
        fictionet_core::IsnKey::new(isn_key),
        fictionet_core::PortSource::new(ports),
        fictionet_net::iface::LinkSources {
            nd: fictionet_core::NdSource::new([3; 32]),
            dad: fictionet_core::DadSource::new([6; 32]),
        },
        fictionet_core::DhcpSource::new([4; 32]),
        fictionet_core::DnsSource::new([5; 32]),
    )
}

/// The ephemeral ports a host picks are on the wire, so they must not
/// determine the key of its ISNs (RFC 6528 section 3: F() is no more secure
/// than its secret key). Two hosts that pick the same ports send different
/// ISNs when their keys differ, even in the key's last octet alone: every
/// one of the key's 256 bits is the caller's.
#[test]
fn ephemeral_ports_do_not_determine_the_isn_key() {
    let ports = [0x5a; 32];
    let key = [0x11; 32];
    let mut last_octet = key;
    last_octet[31] ^= 1;
    let (port_a, isn_a) = first_syn(sources(ports, key));
    let (port_b, isn_b) = first_syn(sources(ports, last_octet));
    assert_eq!(port_a, port_b, "one port source picks one port");
    assert_ne!(
        isn_a, isn_b,
        "port {port_a}: keys that differ in their last octet gave one ISN {isn_a:#010x}"
    );
}

/// The ISN key is secret, so the interface's debug output must not show
/// it: neither the interface's nor that of the context its sockets read.
#[test]
fn debug_output_does_not_show_the_isn_key() {
    let key = [0xa7; 32];
    let mut device = QueueDevice {
        rx: VecDeque::new(),
        tx: VecDeque::new(),
    };
    let mut iface = Interface::new(sources([0x5a; 32], key), &mut device, Instant::ZERO);
    let shown = [
        format!("{iface:?}"),
        format!("{iface:#?}"),
        format!("{:?}", iface.context()),
        format!("{:#?}", iface.context()),
    ];
    for text in shown {
        assert!(!text.contains("167"), "the key's octets in {text}");
    }
}
