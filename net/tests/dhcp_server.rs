//! The DHCP server on the stack against clients on the same Ethernet link:
//! the stack's own DHCP client gets an address from it, and the frames the
//! server sends follow RFC 2131 section 4.1: from port 67 to port 68, to the
//! client's hardware address or broadcast as the client's BROADCAST bit
//! asks, and through a relay agent to its 'giaddr' on port 67.
#![cfg(feature = "socket-dhcpv4")]
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod support;

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_engine_dhcp::server::{
    Arenas, Authority, Binding, Config as ServerConfig, Declined, LeaseRequests, Limits, Memory,
    Offer, Param, Place, Pool, Restored, Server, Span, Unicast, VendorItems, layout,
};
use fictionet_engine_dhcp::{Codes, Duration, HostContext};
use fictionet_net::iface::{Config, Interface, SocketSet, SocketStorage};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::dhcpv4::{Event, Socket as DhcpSocket};
use fictionet_net::socket::dhcpv4_server::{Change, DhcpServer};
use fictionet_net::socket::udp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv4Cidr,
};
use fictionet_proto_dhcp::dhcp;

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
        let mut frame = vec![0; len];
        let r = f(&mut frame);
        self.0.borrow_mut().push_back(frame);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let f = self.rx.borrow_mut().pop_front()?;
        Some((Rx(f), Tx(self.tx.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = 1514;
        caps
    }
}

struct Heap;

impl Memory for Heap {
    type Bindings = Vec<Binding>;
    type Offers = Vec<Offer>;
    type Declined = Vec<Declined>;
    type Places = Vec<Place>;
    type Joined = Vec<u8>;
}

const SERVER_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 0x01];
const CLIENT_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 0x02];
const RELAY_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 0xfe];
const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
const RELAY_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 254);
const FIRST: Ipv4Address = Ipv4Address::new(192, 0, 2, 10);

/// Subnet mask 255.255.255.0 and router 192.0.2.1, the values the
/// configuration's parameters point into.
const VALUES: [u8; 8] = [255, 255, 255, 0, 192, 0, 2, 1];
const EXPLICIT: [Param; 2] = [
    Param {
        code: 1,
        value: Span {
            start: 0,
            length: 4,
        },
    },
    Param {
        code: 3,
        value: Span {
            start: 4,
            length: 4,
        },
    },
];

fn pools() -> [Pool; 2] {
    [
        Pool {
            network: u32::from_be_bytes([192, 0, 2, 0]),
            mask: 0xffff_ff00,
            server_address: SERVER_IP.to_bits(),
            first: FIRST.to_bits(),
            last: u32::from_be_bytes([192, 0, 2, 20]),
            authority: Authority::Extends,
            renewal_time: None,
            rebinding_time: None,
        },
        // A subnet behind the relay agent: the server is reached there at
        // its own address on this link.
        Pool {
            network: u32::from_be_bytes([198, 51, 100, 0]),
            mask: 0xffff_ff00,
            server_address: SERVER_IP.to_bits(),
            first: u32::from_be_bytes([198, 51, 100, 10]),
            last: u32::from_be_bytes([198, 51, 100, 20]),
            authority: Authority::Extends,
            renewal_time: None,
            rebinding_time: None,
        },
    ]
}

fn server_config(pools: &[Pool]) -> ServerConfig<'_> {
    ServerConfig {
        pools,
        values: &VALUES,
        explicit: &EXPLICIT,
        clients: &[],
        classes: &[],
        subnets: &[],
        recognized: Codes::NONE,
        host: HostContext::STANDARD,
        default_lease: Duration::Seconds(3600),
        maximum_lease: Duration::Seconds(7200),
        lease_requests: LeaseRequests::Honored,
        offer_hold_ms: 60_000,
        decline_probation_s: None,
        unicast: Unicast::Possible,
        boot_server: 0,
        server_name: b"",
        boot_file: b"",
        client_id_bytes_max: 64,
        hardware_clients_max: 4,
        vendor_items: VendorItems::One,
    }
}

fn engine<'c>(cfg: ServerConfig<'c>) -> Server<'c, Heap> {
    let limits = Limits {
        leases: 8,
        offers: 8,
        declined: 2,
    };
    let l = layout(&limits, cfg.pools).expect("the declined rows fit");
    let arenas = Arenas::<Heap> {
        bindings: vec![Binding::EMPTY; l.bindings],
        offers: vec![Offer::EMPTY; l.offers],
        declined: vec![
            Declined {
                address: 0,
                at_s: 0
            };
            l.declined
        ],
        places: vec![Place::EMPTY; l.places],
        joined: vec![0; l.joined],
    };
    let nothing = Restored {
        bindings: 0,
        declined: 0,
    };
    Server::new(cfg, arenas, 0, nothing).expect("a sound configuration")
}

/// The server's side of the link: its interface, sockets and device.
struct Host<'s> {
    iface: Interface,
    sockets: SocketSet<'s>,
    device: Pipe,
}

fn server_host<'s>(
    storage: &'s mut [SocketStorage<'s>],
    rx: Shared,
    tx: Shared,
) -> (Host<'s>, fictionet_net::iface::SocketHandle) {
    let mut device = Pipe { rx, tx };
    let mut cfg = Config::new(HardwareAddress::Ethernet(EthernetAddress(SERVER_MAC)));
    support::seed_sources(&mut cfg, 7);
    let mut iface = Interface::new(cfg, &mut device, Instant::ZERO);
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(SERVER_IP), 24)).unwrap();
    });
    let mut sockets = SocketSet::new(storage);
    let mut udp = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 8], vec![0; 4096]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 8], vec![0; 4096]),
    );
    udp.bind(67).unwrap();
    let handle = sockets.add(udp);
    (
        Host {
            iface,
            sockets,
            device,
        },
        handle,
    )
}

/// A frame as read back: its Ethernet destination, IPv4 source and
/// destination, UDP ports and payload.
struct Frame {
    mac: [u8; 6],
    src: Ipv4Address,
    dst: Ipv4Address,
    sport: u16,
    dport: u16,
    payload: Vec<u8>,
}

fn read_frame(f: &[u8]) -> Option<Frame> {
    if (f.len() < 42) | (f[12..14] != [0x08, 0x00]) {
        return None;
    }
    let ip = &f[14..];
    if ip[9] != 17 {
        return None;
    }
    let ihl = usize::from(ip[0] & 0x0f) * 4;
    let udp = &ip[ihl..];
    let length = usize::from(u16::from_be_bytes([udp[4], udp[5]]));
    let mut mac = [0; 6];
    mac.copy_from_slice(&f[..6]);
    Some(Frame {
        mac,
        src: Ipv4Address::new(ip[12], ip[13], ip[14], ip[15]),
        dst: Ipv4Address::new(ip[16], ip[17], ip[18], ip[19]),
        sport: u16::from_be_bytes([udp[0], udp[1]]),
        dport: u16::from_be_bytes([udp[2], udp[3]]),
        payload: udp[8..length].to_vec(),
    })
}

fn message_type(payload: &[u8]) -> dhcp::MessageType {
    dhcp::decode(payload).expect("a DHCP message").kind
}

#[test]
fn the_stacks_client_gets_an_address_from_the_server() {
    let to_server: Shared = Rc::default();
    let to_client: Shared = Rc::default();
    let pools = pools();
    let mut server_storage = [SocketStorage::EMPTY; 2];
    let (mut s, handle) = server_host(&mut server_storage, to_server.clone(), to_client.clone());
    let mut server = DhcpServer::new(engine(server_config(&pools)), handle);

    let mut client_device = Pipe {
        rx: to_client.clone(),
        tx: to_server.clone(),
    };
    let mut cfg = Config::new(HardwareAddress::Ethernet(EthernetAddress(CLIENT_MAC)));
    support::seed_sources(&mut cfg, 11);
    let mut client_iface = Interface::new(cfg, &mut client_device, Instant::ZERO);
    let mut client_storage = [SocketStorage::EMPTY; 1];
    let mut client_sockets = SocketSet::new(&mut client_storage[..]);
    let dhcp = client_sockets.add(DhcpSocket::new());

    let mut stored = Vec::new();
    let mut replies = Vec::new();
    let mut configured = None;
    let mut now = Instant::ZERO;
    for _ in 0..400 {
        client_iface.poll(now, &mut client_device, &mut client_sockets);
        s.iface.poll(now, &mut s.device, &mut s.sockets);
        let mut store = |c: Change<'_>| {
            if let Change::Bound { binding, .. } = c {
                stored.push(binding.address);
            }
        };
        server.poll(now, &mut s.iface, &mut s.sockets, &mut store);
        s.iface.poll(now, &mut s.device, &mut s.sockets);
        for f in to_client.borrow().iter() {
            if let Some(r) = read_frame(f)
                && r.sport == 67
            {
                replies.push((r.mac, r.src, r.dst, r.dport, message_type(&r.payload)));
            }
        }
        if let Some(Event::Configured(c)) = client_sockets.get_mut::<DhcpSocket<'_>>(dhcp).poll() {
            configured = Some((c.address, c.router, c.server.identifier));
            break;
        }
        now += fictionet_net::time::Duration::from_millis(100);
    }
    let (address, router, identifier) = configured.expect("the client is configured");
    assert_eq!(address, Ipv4Cidr::new(FIRST, 24));
    assert_eq!(router, Some(SERVER_IP));
    assert_eq!(identifier, SERVER_IP);
    assert_eq!(stored, [FIRST.to_bits()]);
    let kinds: Vec<_> = replies.iter().map(|r| r.4).collect();
    assert_eq!(kinds, [dhcp::MessageType::Offer, dhcp::MessageType::Ack]);
    for (mac, src, dst, dport, _) in &replies {
        assert_eq!(*src, SERVER_IP);
        assert_eq!(*dport, 68);
        // To the client's hardware address and its new address, or a
        // broadcast in both.
        let to_client = (*mac == CLIENT_MAC) & (*dst == FIRST);
        let broadcast = (*mac == [0xff; 6]) & (*dst == Ipv4Address::BROADCAST);
        assert!(to_client | broadcast, "{mac:02x?} {dst}");
    }
}

/// A DHCPDISCOVER of client `CLIENT_MAC` with 'flags' `flags` and 'giaddr'
/// `giaddr`, in a frame from `mac` and `src` to `dst`.
fn discover_frame(
    flags: u16,
    giaddr: Ipv4Address,
    mac: [u8; 6],
    src: Ipv4Address,
    dst: Ipv4Address,
    sport: u16,
) -> Vec<u8> {
    let mut chaddr = [0u8; 16];
    chaddr[..6].copy_from_slice(&CLIENT_MAC);
    let fixed = dhcp::Fixed {
        header: dhcp::Header {
            op: 1,
            htype: 1,
            hlen: 6,
            hops: u8::from(giaddr != Ipv4Address::UNSPECIFIED),
            xid: 0x0102_0304,
            secs: 0,
            flags,
            ciaddr: 0,
            yiaddr: 0,
            siaddr: 0,
            giaddr: giaddr.to_bits(),
        },
        chaddr,
        overload: dhcp::Overload::None,
    };
    let entries = [dhcp::OptionEntry {
        code: 53,
        start: 0,
        len: 1,
    }];
    let mut payload = vec![0u8; 300];
    let n = dhcp::encode_message_padded(&fixed, &[], &[], &entries, &[1], 300, &mut payload)
        .expect("encodes");
    payload.truncate(n);
    udp_frame(mac, [0xff; 6], src, dst, sport, 67, &payload)
}

fn udp_frame(
    src_mac: [u8; 6],
    dst_mac: [u8; 6],
    src: Ipv4Address,
    dst: Ipv4Address,
    sport: u16,
    dport: u16,
    payload: &[u8],
) -> Vec<u8> {
    let udp_len = 8 + payload.len();
    let ip_len = 20 + udp_len;
    let mut f = vec![0u8; 14 + ip_len];
    f[0..6].copy_from_slice(&dst_mac);
    f[6..12].copy_from_slice(&src_mac);
    f[12..14].copy_from_slice(&[0x08, 0x00]);
    let ip = &mut f[14..];
    ip[0] = 0x45;
    ip[2..4].copy_from_slice(&(ip_len as u16).to_be_bytes());
    ip[8] = 64;
    ip[9] = 17;
    ip[12..16].copy_from_slice(&src.octets());
    ip[16..20].copy_from_slice(&dst.octets());
    let sum = checksum(sum16(0, &ip[..20]));
    ip[10..12].copy_from_slice(&sum.to_be_bytes());
    let udp = &mut ip[20..];
    udp[0..2].copy_from_slice(&sport.to_be_bytes());
    udp[2..4].copy_from_slice(&dport.to_be_bytes());
    udp[4..6].copy_from_slice(&(udp_len as u16).to_be_bytes());
    udp[8..].copy_from_slice(payload);
    let mut pseudo = [0u8; 12];
    pseudo[0..4].copy_from_slice(&src.octets());
    pseudo[4..8].copy_from_slice(&dst.octets());
    pseudo[9] = 17;
    pseudo[10..12].copy_from_slice(&(udp_len as u16).to_be_bytes());
    let mut c = checksum(sum16(sum16(0, &pseudo), udp));
    if c == 0 {
        c = 0xffff;
    }
    udp[6..8].copy_from_slice(&c.to_be_bytes());
    f
}

fn sum16(mut acc: u32, data: &[u8]) -> u32 {
    let mut i = 0;
    while i + 1 < data.len() {
        acc += u32::from(u16::from_be_bytes([data[i], data[i + 1]]));
        i += 2;
    }
    if i < data.len() {
        acc += u32::from(data[i]) << 8;
    }
    acc
}

fn checksum(mut acc: u32) -> u16 {
    while (acc >> 16) != 0 {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    !(acc as u16)
}

/// Runs the server's host once at `now`: the interface takes what arrived,
/// the server answers, the interface sends.
fn turn(s: &mut Host<'_>, server: &mut DhcpServer<'_, Heap>, now: Instant) {
    s.iface.poll(now, &mut s.device, &mut s.sockets);
    server.poll(now, &mut s.iface, &mut s.sockets, &mut |_| {});
    s.iface.poll(now, &mut s.device, &mut s.sockets);
}

#[test]
fn a_reply_without_the_broadcast_bit_goes_to_the_clients_hardware_address() {
    // RFC 2131 section 4.1: "If the broadcast bit is not set and 'giaddr'
    // is zero and 'ciaddr' is zero, then the server unicasts DHCPOFFER and
    // DHCPACK messages to the client's hardware address and 'yiaddr'
    // address. If 'giaddr' is zero and 'ciaddr' is zero, and the broadcast
    // bit is set, then the server broadcasts DHCPOFFER and DHCPACK
    // messages to 0xffffffff."
    for (flags, mac, dst) in [
        (0u16, CLIENT_MAC, FIRST),
        (0x8000, [0xff; 6], Ipv4Address::BROADCAST),
    ] {
        let to_server: Shared = Rc::default();
        let to_client: Shared = Rc::default();
        let pools = pools();
        let mut storage = [SocketStorage::EMPTY; 2];
        let (mut s, handle) = server_host(&mut storage, to_server.clone(), to_client.clone());
        let mut server = DhcpServer::new(engine(server_config(&pools)), handle);
        to_server.borrow_mut().push_back(discover_frame(
            flags,
            Ipv4Address::UNSPECIFIED,
            CLIENT_MAC,
            Ipv4Address::UNSPECIFIED,
            Ipv4Address::BROADCAST,
            68,
        ));
        turn(&mut s, &mut server, Instant::ZERO);
        let frames: Vec<_> = to_client
            .borrow()
            .iter()
            .filter_map(|f| read_frame(f))
            .collect();
        assert_eq!(frames.len(), 1);
        let r = &frames[0];
        assert_eq!(message_type(&r.payload), dhcp::MessageType::Offer);
        assert_eq!(
            (r.mac, r.src, r.dst, r.sport, r.dport),
            (mac, SERVER_IP, dst, 67, 68)
        );
    }
}

#[test]
fn a_relayed_discover_is_answered_to_the_relay_agent() {
    // RFC 2131 section 4.1: "If the 'giaddr' field in a DHCP message from a
    // client is non-zero, the server sends any return messages to the
    // 'DHCP server' port on the BOOTP relay agent whose address appears in
    // 'giaddr'." The agent is on the server's link; the stack finds its
    // hardware address with ARP.
    let to_server: Shared = Rc::default();
    let to_client: Shared = Rc::default();
    let pools = [pools()[0]];
    let mut storage = [SocketStorage::EMPTY; 2];
    let (mut s, handle) = server_host(&mut storage, to_server.clone(), to_client.clone());
    let mut server = DhcpServer::new(engine(server_config(&pools)), handle);
    let mut f = discover_frame(0, RELAY_IP, RELAY_MAC, RELAY_IP, SERVER_IP, 67);
    f[0..6].copy_from_slice(&SERVER_MAC);
    to_server.borrow_mut().push_back(f);
    let mut offer = None;
    let mut now = Instant::ZERO;
    for _ in 0..20 {
        turn(&mut s, &mut server, now);
        let out: Vec<_> = to_client.borrow_mut().drain(..).collect();
        for f in &out {
            // Answer the stack's ARP request for the relay agent.
            if (f.len() >= 42) & (f[12..14] == [0x08, 0x06]) {
                to_server.borrow_mut().push_back(arp_reply(f));
            }
            if let Some(r) = read_frame(f)
                && r.sport == 67
            {
                offer = Some(r);
            }
        }
        if offer.is_some() {
            break;
        }
        now += fictionet_net::time::Duration::from_millis(10);
    }
    let r = offer.expect("an offer to the relay agent");
    assert_eq!(message_type(&r.payload), dhcp::MessageType::Offer);
    assert_eq!(
        (r.mac, r.src, r.dst, r.sport, r.dport),
        (RELAY_MAC, SERVER_IP, RELAY_IP, 67, 67)
    );
}

/// The relay agent's ARP reply to `request`.
fn arp_reply(request: &[u8]) -> Vec<u8> {
    let mut f = vec![0u8; 42];
    f[0..6].copy_from_slice(&request[6..12]);
    f[6..12].copy_from_slice(&RELAY_MAC);
    f[12..14].copy_from_slice(&[0x08, 0x06]);
    let arp = &mut f[14..];
    arp[0..2].copy_from_slice(&[0, 1]);
    arp[2..4].copy_from_slice(&[0x08, 0x00]);
    arp[4] = 6;
    arp[5] = 4;
    arp[6..8].copy_from_slice(&[0, 2]);
    arp[8..14].copy_from_slice(&RELAY_MAC);
    arp[14..18].copy_from_slice(&RELAY_IP.octets());
    arp[18..24].copy_from_slice(&request[22..28]);
    arp[24..28].copy_from_slice(&request[28..32]);
    f
}
