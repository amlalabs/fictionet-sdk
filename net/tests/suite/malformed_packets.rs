//! Crafted packets from the wire through the whole stack: what the RFCs
//! say to drop changes nothing and is answered by nothing.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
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

impl Device for Pipe {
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

const ME4: [u8; 4] = [10, 0, 0, 2];
const ME6: [u8; 16] = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];

/// The ones' complement sum of `parts`, folded.
fn fold(parts: &[&[u8]]) -> u16 {
    let mut sum: u64 = 0;
    for part in parts {
        let mut at = 0;
        while at + 1 < part.len() {
            sum += u64::from(u16::from_be_bytes([part[at], part[at + 1]]));
            at += 2;
        }
        if at < part.len() {
            sum += u64::from(part[at]) << 8;
        }
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// A SYN from port 40000 to port 80, its checksum over `pseudo` and the
/// segment.
fn syn(pseudo_addresses: &[u8]) -> Vec<u8> {
    segment(pseudo_addresses, 0x02)
}

/// A segment with control bits `flags` from port 40000 to port 80, its
/// checksum over `pseudo` and the segment.
fn segment(pseudo_addresses: &[u8], flags: u8) -> Vec<u8> {
    let mut s = vec![0u8; 20];
    s[0..2].copy_from_slice(&40000u16.to_be_bytes());
    s[2..4].copy_from_slice(&80u16.to_be_bytes());
    s[4..8].copy_from_slice(&1000u32.to_be_bytes());
    s[12] = 5 << 4;
    s[13] = flags;
    s[14..16].copy_from_slice(&65535u16.to_be_bytes());
    let mut tail = vec![0u8, 6];
    tail.extend_from_slice(&(s.len() as u16).to_be_bytes());
    let sum = fold(&[pseudo_addresses, &tail, &s]);
    s[16..18].copy_from_slice(&sum.to_be_bytes());
    s
}

fn syn4(source: [u8; 4]) -> Vec<u8> {
    segment4(source, ME4, 0x02)
}

fn segment4(source: [u8; 4], destination: [u8; 4], flags: u8) -> Vec<u8> {
    let mut addresses = source.to_vec();
    addresses.extend_from_slice(&destination);
    let segment = segment(&addresses, flags);
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + segment.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = 6;
    p[12..16].copy_from_slice(&source);
    p[16..20].copy_from_slice(&destination);
    let sum = fold(&[&p]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p.extend_from_slice(&segment);
    p
}

fn syn6(source: [u8; 16]) -> Vec<u8> {
    let mut addresses = source.to_vec();
    addresses.extend_from_slice(&ME6);
    // The IPv6 pseudo-header: addresses, 32-bit length, three zeros and
    // the next header; the same sum as the IPv4 form's tail.
    let segment = syn(&addresses);
    let mut p = vec![0u8; 40];
    p[0] = 0x60;
    p[4..6].copy_from_slice(&(segment.len() as u16).to_be_bytes());
    p[6] = 6;
    p[7] = 64;
    p[8..24].copy_from_slice(&source);
    p[24..40].copy_from_slice(&ME6);
    p.extend_from_slice(&segment);
    p
}

/// A host at 10.0.0.2/24 and fe80::2/64 listening on port 80; `packet`
/// arrives. Answers the listener's state after and what the host sent.
fn listener_takes(packet: Vec<u8>) -> (tcp::State, Vec<Vec<u8>>) {
    let rx: Shared = Rc::default();
    let tx: Shared = Rc::default();
    let mut device = Pipe {
        rx: rx.clone(),
        tx: tx.clone(),
    };
    let mut iface = Interface::new(
        super::config_of(HardwareAddress::Ip, 1),
        &mut device,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24)).unwrap();
        a.push(IpCidr::new(IpAddress::v6(0xfe80, 0, 0, 0, 0, 0, 0, 2), 64))
            .unwrap();
    });
    let mut sockets = SocketSet::new(vec![]);
    let mut socket = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 1024]),
        tcp::SocketBuffer::new(vec![0; 1024]),
    );
    socket.listen(80).unwrap();
    let handle = sockets.add(socket);
    let _ = iface.poll(Instant::from_millis(1), &mut device, &mut sockets);
    tx.borrow_mut().clear();
    rx.borrow_mut().push_back(packet);
    for ms in 2..10 {
        let _ = iface.poll(Instant::from_millis(ms), &mut device, &mut sockets);
    }
    let state = sockets.get::<tcp::Socket<'_>>(handle).state();
    let sent = tx.borrow_mut().drain(..).collect();
    (state, sent)
}

/// The control: a SYN from a unicast source opens the connection.
#[test]
fn a_syn_from_a_unicast_source_is_taken() {
    let (state, sent) = listener_takes(syn4([10, 0, 0, 9]));
    assert_eq!(state, tcp::State::SynReceived);
    assert_eq!(sent.len(), 1, "the SYN,ACK");
    let (state, _) = listener_takes(syn6([0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9]));
    assert_eq!(state, tcp::State::SynReceived);
}

/// RFC 9293 section 3.9.2.3: "An incoming SYN with an invalid source
/// address MUST be ignored either by TCP or by the IP layer (MUST-63)".
/// {0, 0} and {0, <Host-number>} are a source only "as part of an
/// initialization procedure by which the host learns its own IP address"
/// (RFC 1122 section 3.2.1.3 (a), (b)); the IPv6 unspecified address is
/// never the source of a connection (RFC 4291 section 2.5.2: it "indicates
/// the absence of an address").
#[test]
fn a_syn_from_an_unspecified_source_is_ignored() {
    for source in [[0, 0, 0, 0], [0, 0, 0, 9]] {
        let (state, sent) = listener_takes(syn4(source));
        assert_eq!(state, tcp::State::Listen, "from {source:?}");
        assert!(sent.is_empty(), "from {source:?}: {sent:?}");
    }
    let (state, sent) = listener_takes(syn6([0; 16]));
    assert_eq!(state, tcp::State::Listen, "from ::");
    assert!(sent.is_empty(), "from ::: {sent:?}");
}

/// A segment for no connection sent to a broadcast or multicast address
/// gets no reset: the reset would carry that address as its source, which
/// "MUST NOT be used as a source address" (RFC 1122 section 3.2.1.3 (c) to
/// (f); RFC 9293 section 3.9.2.3: the guidance "is applicable to all
/// incoming segments, not just SYNs"). And the host does not spin on it.
#[test]
fn a_segment_to_a_group_address_gets_no_reset() {
    for destination in [[255, 255, 255, 255], [10, 0, 0, 255], [224, 0, 0, 1]] {
        for flags in [0x10, 0x11, 0x18] {
            let (state, sent) = listener_takes(segment4([10, 0, 0, 9], destination, flags));
            assert_eq!(state, tcp::State::Listen);
            assert!(
                sent.is_empty(),
                "to {destination:?}, flags {flags:#x}: {sent:?}"
            );
        }
    }
    // The control: the same segment to this host is answered with a reset.
    let (_, sent) = listener_takes(segment4([10, 0, 0, 9], ME4, 0x10));
    assert_eq!(sent.len(), 1, "a reset");
}

struct MediumPipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
}

impl Device for MediumPipe {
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
        caps.medium = self.medium;
        caps.max_transmission_unit = match self.medium {
            Medium::Ethernet => 1514,
            Medium::Ip => 1500,
        };
        caps
    }
}

fn udp4_frame(
    medium: Medium,
    src_ip: [u8; 4],
    dst_ip: [u8; 4],
    src_port: u16,
    dst_port: u16,
    payload: &[u8],
) -> Vec<u8> {
    let udp_len = (8 + payload.len()) as u16;
    let mut udp = vec![0u8; 8 + payload.len()];
    udp[0..2].copy_from_slice(&src_port.to_be_bytes());
    udp[2..4].copy_from_slice(&dst_port.to_be_bytes());
    udp[4..6].copy_from_slice(&udp_len.to_be_bytes());
    udp[8..].copy_from_slice(payload);
    let mut pseudo = Vec::with_capacity(12);
    pseudo.extend_from_slice(&src_ip);
    pseudo.extend_from_slice(&dst_ip);
    pseudo.push(0);
    pseudo.push(17);
    pseudo.extend_from_slice(&udp_len.to_be_bytes());
    let sum = fold(&[&pseudo, &udp]);
    let sum = if sum == 0 { 0xffff } else { sum };
    udp[6..8].copy_from_slice(&sum.to_be_bytes());

    let ip_len = (20 + udp.len()) as u16;
    let mut ip = vec![0u8; 20];
    ip[0] = 0x45;
    ip[2..4].copy_from_slice(&ip_len.to_be_bytes());
    ip[8] = 64;
    ip[9] = 17;
    ip[12..16].copy_from_slice(&src_ip);
    ip[16..20].copy_from_slice(&dst_ip);
    let hdr = fold(&[&ip]);
    ip[10..12].copy_from_slice(&hdr.to_be_bytes());
    ip.extend_from_slice(&udp);

    match medium {
        Medium::Ip => ip,
        Medium::Ethernet => {
            let mut eth = vec![
                0x02, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x00, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00,
            ];
            eth.extend_from_slice(&ip);
            eth
        }
    }
}

fn malformed_corpus(medium: Medium) -> Vec<Vec<u8>> {
    let mut frames = Vec::new();
    // Empty and short frames of every length 0..=40 (zeros, 0xff, and mixed bytes).
    frames.push(Vec::new());
    for len in 1..=40 {
        frames.push(vec![0u8; len]);
        frames.push(vec![0xffu8; len]);
    }
    // Deterministic pseudo-random frames spanning link, IP, TCP, UDP, ICMP, DHCP, DNS sizes.
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    for len in [
        1, 2, 13, 14, 15, 19, 20, 28, 39, 40, 60, 128, 312, 600, 1514, 1600,
    ] {
        let mut buf = vec![0u8; len];
        for b in &mut buf {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            *b = (state & 0xff) as u8;
        }
        frames.push(buf);
    }
    // Truncated / malformed DHCPv4 replies directed at client port 68.
    for payload in [
        vec![],
        vec![2u8; 10],
        vec![2u8; 239],
        {
            let mut p = vec![0u8; 300];
            p[0] = 2;
            p[1] = 1;
            p[2] = 6;
            p[236..240].copy_from_slice(&[99, 130, 83, 99]);
            p[240..247].copy_from_slice(&[53, 1, 5, 52, 1, 3, 6, 3, 1, 2, 3][..7]);
            p
        },
        vec![0xffu8; 1472],
    ] {
        frames.push(udp4_frame(medium, [10, 0, 0, 1], ME4, 67, 68, &payload));
    }
    // Malformed DNS payloads (truncated header, compression pointer loop, truncated RDATA).
    for payload in [
        vec![],
        vec![0u8; 11],
        vec![
            0x12, 0x34, 0x81, 0x80, 0, 1, 0, 1, 0, 0, 0, 0, 0xc0, 0x0c, 0, 1, 0, 1,
        ],
        vec![0xffu8; 512],
    ] {
        frames.push(udp4_frame(medium, [10, 0, 0, 1], ME4, 53, 5353, &payload));
    }
    frames
}

/// Arbitrary malformed frames arriving on both IP and Ethernet media never
/// panic through `poll`, `poll_ingress_single`, `poll_egress`,
/// `poll_maintenance`, `poll_at`, or `poll_delay`, including with active TCP,
/// UDP, DHCPv4 (even with an invalid parameter request list), and DNS sockets.
#[test]
fn malformed_frames_never_panic_on_ip_or_ethernet() {
    use fictionet_net::socket::{dhcpv4, dns, udp};
    use fictionet_net::wire::{DnsQueryType, EthernetAddress};

    for medium in [Medium::Ip, Medium::Ethernet] {
        let rx: Shared = Rc::default();
        let tx: Shared = Rc::default();
        let mut device = MediumPipe {
            rx: rx.clone(),
            tx: tx.clone(),
            medium,
        };
        let hw = match medium {
            Medium::Ip => HardwareAddress::Ip,
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1])),
        };
        let mut iface = Interface::new(
            super::config_of(hw, 2),
            &mut device,
            Instant::from_millis(0),
        );
        iface.update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24)).unwrap();
            a.push(IpCidr::new(IpAddress::v6(0xfe80, 0, 0, 0, 0, 0, 0, 2), 64))
                .unwrap();
        });

        let mut sockets = SocketSet::new(vec![]);

        let mut tcp_sock = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 1024]),
            tcp::SocketBuffer::new(vec![0; 1024]),
        );
        tcp_sock.listen(80).unwrap();
        let _tcp_h = sockets.add(tcp_sock);

        let mut udp_sock = udp::Socket::new(
            udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 2048]),
            udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 2048]),
        );
        udp_sock.bind(5353).unwrap();
        let _udp_h = sockets.add(udp_sock);

        let mut dhcp_sock = dhcpv4::Socket::new();
        dhcp_sock.set_parameter_request_list(&[]);
        let _dhcp_h = sockets.add(dhcp_sock);

        let dns_tcp = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 1024]),
            tcp::SocketBuffer::new(vec![0; 1024]),
        );
        let dns_tcp_h = sockets.add(dns_tcp);
        let mut dns_sock = dns::Socket::new(&[IpAddress::v4(10, 0, 0, 1)], vec![None, None]);
        dns_sock
            .set_tcp(dns_tcp_h, vec![0; 1024], vec![0; dns::TCP_SENDS_MIN])
            .unwrap();
        let _q = dns_sock
            .start_query(iface.context(), "example.com", DnsQueryType::A)
            .unwrap();
        let _dns_h = sockets.add(dns_sock);

        let mut ms = 1i64;
        for frame in malformed_corpus(medium) {
            rx.borrow_mut().push_back(frame.clone());
            let ts = Instant::from_millis(ms);
            iface.poll_maintenance(ts);
            let _ = iface.poll_ingress_single(ts, &mut device, &mut sockets);
            let _ = iface.poll_egress(ts, &mut device, &mut sockets);
            let _ = iface.poll_at(ts, &sockets);
            let _ = iface.poll_delay(ts, &sockets);

            rx.borrow_mut().push_back(frame);
            let ts2 = Instant::from_millis(ms + 1);
            let _ = iface.poll(ts2, &mut device, &mut sockets);
            let _ = iface.poll_at(ts2, &sockets);
            let _ = iface.poll_delay(ts2, &sockets);
            tx.borrow_mut().clear();
            ms += 2;
        }

        // Extreme timestamps must never overflow or panic.
        for extreme in [
            Instant::from_micros_const(i64::MIN),
            Instant::from_micros_const(-1),
            Instant::ZERO,
            Instant::from_micros_const(i64::MAX - 10),
            Instant::from_micros_const(i64::MAX),
        ] {
            rx.borrow_mut().push_back(vec![0x45; 20]);
            iface.poll_maintenance(extreme);
            let _ = iface.poll(extreme, &mut device, &mut sockets);
            let _ = iface.poll_at(extreme, &sockets);
            let _ = iface.poll_delay(extreme, &sockets);
            tx.borrow_mut().clear();
        }
    }
}
