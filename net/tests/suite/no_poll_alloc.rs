//! Polling and frame handling make zero heap allocations after construction.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::rc::Rc;

use fictionet_net::iface::{Interface, SocketSet, SocketStorage};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};

const FRAME_CAP: usize = 1536;
const RING_CAP: usize = 32;

struct FixedRing {
    frames: [[u8; FRAME_CAP]; RING_CAP],
    lens: [usize; RING_CAP],
    head: usize,
    len: usize,
}

impl FixedRing {
    fn new_shared() -> Rc<RefCell<Self>> {
        Rc::new(RefCell::new(Self {
            frames: [[0u8; FRAME_CAP]; RING_CAP],
            lens: [0usize; RING_CAP],
            head: 0,
            len: 0,
        }))
    }

    fn push(&mut self, data: &[u8]) {
        assert!(self.len < RING_CAP, "test frame ring overflow");
        assert!(data.len() <= FRAME_CAP, "frame exceeds test buffer");
        let slot = (self.head + self.len) % RING_CAP;
        self.frames[slot][..data.len()].copy_from_slice(data);
        self.lens[slot] = data.len();
        self.len += 1;
    }

    fn pop_into(&mut self, out: &mut [u8; FRAME_CAP]) -> Option<usize> {
        if self.len == 0 {
            return None;
        }
        let slot = self.head;
        let n = self.lens[slot];
        out[..n].copy_from_slice(&self.frames[slot][..n]);
        self.head = (self.head + 1) % RING_CAP;
        self.len -= 1;
        Some(n)
    }
}

struct FixedPipe {
    rx: Rc<RefCell<FixedRing>>,
    tx: Rc<RefCell<FixedRing>>,
    scratch: [u8; FRAME_CAP],
    rx_len: usize,
}

impl FixedPipe {
    fn pair() -> (Self, Self) {
        let a_to_b = FixedRing::new_shared();
        let b_to_a = FixedRing::new_shared();
        let a = Self {
            rx: Rc::clone(&b_to_a),
            tx: Rc::clone(&a_to_b),
            scratch: [0u8; FRAME_CAP],
            rx_len: 0,
        };
        let b = Self {
            rx: a_to_b,
            tx: b_to_a,
            scratch: [0u8; FRAME_CAP],
            rx_len: 0,
        };
        (a, b)
    }
}

struct FixedRx<'a>(&'a [u8]);
struct FixedTx<'a>(&'a RefCell<FixedRing>);

impl RxToken for FixedRx<'_> {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(self.0)
    }
}

impl TxToken for FixedTx<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut buf = [0u8; FRAME_CAP];
        let out = f(&mut buf[..len]);
        self.0.borrow_mut().push(&buf[..len]);
        out
    }
}

impl Device for FixedPipe {
    type RxToken<'a> = FixedRx<'a>;
    type TxToken<'a> = FixedTx<'a>;

    fn receive(&mut self, _: Instant) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
        let n = self.rx.borrow_mut().pop_into(&mut self.scratch)?;
        self.rx_len = n;
        Some((FixedRx(&self.scratch[..self.rx_len]), FixedTx(&self.tx)))
    }

    fn transmit(&mut self, _: Instant) -> Option<Self::TxToken<'_>> {
        Some(FixedTx(&self.tx))
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = 1514;
        caps
    }
}

fn count_allocations<R>(f: impl FnOnce() -> R) -> (R, u64) {
    let before = crate::allocations_made();
    let out = f();
    let after = crate::allocations_made();
    (out, after - before)
}

#[test]
fn counting_allocator_measures_allocations() {
    let (_, allocs) = count_allocations(|| {
        let boxed = std::hint::black_box(Box::new([1u8; 64]));
        assert_eq!(boxed[0], 1);
    });
    assert!(allocs >= 1, "counting allocator must observe Box::new");
}

#[test]
fn poll_allocates_nothing_with_tcp_and_udp_traffic() {
    let server_mac = EthernetAddress([0x02, 0, 0, 0, 0, 0x11]);
    let client_mac = EthernetAddress([0x02, 0, 0, 0, 0, 0x12]);
    let server_ip = Ipv4Address::new(192, 0, 2, 1);
    let client_ip = Ipv4Address::new(192, 0, 2, 2);

    let (mut client_dev, mut server_dev) = FixedPipe::pair();

    let mut server_iface = Interface::new(
        super::config_of(HardwareAddress::Ethernet(server_mac), 101),
        &mut server_dev,
        Instant::from_millis(0),
    );
    server_iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(server_ip), 24)).unwrap();
    });

    let mut client_iface = Interface::new(
        super::config_of(HardwareAddress::Ethernet(client_mac), 102),
        &mut client_dev,
        Instant::from_millis(0),
    );
    client_iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(client_ip), 24)).unwrap();
    });

    let mut s_tcp_rx = [0u8; 2048];
    let mut s_tcp_tx = [0u8; 2048];
    let mut c_tcp_rx = [0u8; 2048];
    let mut c_tcp_tx = [0u8; 2048];

    let mut s_udp_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_udp_rp = [0u8; 1024];
    let mut s_udp_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_udp_tp = [0u8; 1024];
    let mut c_udp_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut c_udp_rp = [0u8; 1024];
    let mut c_udp_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut c_udp_tp = [0u8; 1024];

    let mut server_storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let mut server_set = SocketSet::new(&mut server_storage[..]);
    let s_tcp = server_set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut s_tcp_rx[..]),
        tcp::SocketBuffer::new(&mut s_tcp_tx[..]),
    ));
    let s_udp = server_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut s_udp_rm[..], &mut s_udp_rp[..]),
        udp::PacketBuffer::new(&mut s_udp_tm[..], &mut s_udp_tp[..]),
    ));
    server_set
        .get_mut::<tcp::Socket<'_>>(s_tcp)
        .listen(8080)
        .unwrap();
    server_set
        .get_mut::<udp::Socket<'_>>(s_udp)
        .bind(9090)
        .unwrap();

    let mut client_storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let mut client_set = SocketSet::new(&mut client_storage[..]);
    let c_tcp = client_set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut c_tcp_rx[..]),
        tcp::SocketBuffer::new(&mut c_tcp_tx[..]),
    ));
    let c_udp = client_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut c_udp_rm[..], &mut c_udp_rp[..]),
        udp::PacketBuffer::new(&mut c_udp_tm[..], &mut c_udp_tp[..]),
    ));
    client_set
        .get_mut::<udp::Socket<'_>>(c_udp)
        .bind(40_000)
        .unwrap();

    let ((), allocs) = count_allocations(|| {
        let mut now = Instant::from_millis(10);

        client_set
            .get_mut::<udp::Socket<'_>>(c_udp)
            .send_slice(
                b"udp-ping",
                IpEndpoint::new(IpAddress::Ipv4(server_ip), 9090),
            )
            .unwrap();
        client_set
            .get_mut::<tcp::Socket<'_>>(c_tcp)
            .connect(
                client_iface.context(),
                (IpAddress::Ipv4(server_ip), 8080),
                41_000,
            )
            .unwrap();

        let mut udp_echoed = false;
        let mut tcp_sent = false;
        let mut tcp_echoed = false;
        let mut scratch = [0u8; 64];

        for _ in 0..80 {
            let _ = client_iface.poll(now, &mut client_dev, &mut client_set);
            let _ = server_iface.poll(now, &mut server_dev, &mut server_set);
            let _ = client_iface.poll_at(now, &client_set);
            let _ = server_iface.poll_delay(now, &server_set);

            let su = server_set.get_mut::<udp::Socket<'_>>(s_udp);
            if let Ok((data, meta)) = su.recv() {
                let n = data.len();
                scratch[..n].copy_from_slice(data);
                su.send_slice(&scratch[..n], meta.endpoint).unwrap();
            }
            let cu = client_set.get_mut::<udp::Socket<'_>>(c_udp);
            if let Ok((data, _)) = cu.recv() {
                assert_eq!(data, b"udp-ping");
                udp_echoed = true;
            }

            let ct = client_set.get_mut::<tcp::Socket<'_>>(c_tcp);
            if !tcp_sent && ct.can_send() {
                ct.send_slice(b"tcp-ping").unwrap();
                tcp_sent = true;
            }
            let st = server_set.get_mut::<tcp::Socket<'_>>(s_tcp);
            if st.can_recv() {
                let n = st.recv_slice(&mut scratch).unwrap();
                st.send_slice(&scratch[..n]).unwrap();
            }
            let ct = client_set.get_mut::<tcp::Socket<'_>>(c_tcp);
            if ct.can_recv() {
                let n = ct.recv_slice(&mut scratch).unwrap();
                assert_eq!(&scratch[..n], b"tcp-ping");
                tcp_echoed = true;
                ct.close();
            }

            if udp_echoed && tcp_echoed {
                break;
            }
            now += fictionet_net::time::Duration::from_millis(10);
        }

        assert!(udp_echoed, "UDP echo must complete");
        assert!(tcp_echoed, "TCP echo must complete");
    });

    assert_eq!(
        allocs, 0,
        "TCP/UDP polling must not allocate (allocs={allocs})"
    );
}

#[cfg(all(feature = "socket-dhcpv4", feature = "socket-dns"))]
#[test]
fn poll_allocates_nothing_with_traffic_dhcp_and_dns() {
    use fictionet_engine_dhcp::server::{
        Arenas as DhcpServerArenas, Authority, Binding, Config as DhcpServerConfig, Declined,
        LeaseRequests, Limits as DhcpLimits, Memory as DhcpServerMemory, Offer, Param, Pool,
        Restored, Server as DhcpEngineServer, Span as DhcpSpan, Unicast, VendorItems,
        layout as dhcp_layout,
    };
    use fictionet_engine_dhcp::{Codes, Duration as DhcpDuration, HostContext};
    use fictionet_engine_dns::responder::{
        Arenas as DnsServerArenas, Ask, BlockedRow, Config as DnsServerConfig, Data as DnsData,
        Limits as DnsLimits, Memory as DnsServerMemory, RecordRow, Server as DnsEngineServer,
        ZoneRow, layout as dns_layout,
    };
    use fictionet_net::socket::dhcpv4::{Event as DhcpEvent, Socket as DhcpSocket};
    use fictionet_net::socket::dhcpv4_server::{Change, DhcpServer};
    use fictionet_net::socket::dns::{DnsQuery, Socket as DnsSocket};
    use fictionet_net::socket::dns_server::{
        Buffers as DnsBuffers, Connection as DnsConn, DnsServer,
    };
    use fictionet_net::wire::DnsQueryType;
    use fictionet_proto_dns::dns_message::{Name as ProtoName, Record as ProtoRecord};

    struct DhcpHeap;
    impl DhcpServerMemory for DhcpHeap {
        type Bindings = Vec<Binding>;
        type Offers = Vec<Offer>;
        type Declined = Vec<Declined>;
        type Joined = Vec<u8>;
    }

    struct DnsHeap;
    impl DnsServerMemory for DnsHeap {
        type Zones = Vec<ZoneRow>;
        type Records = Vec<RecordRow>;
        type Blocked = Vec<BlockedRow>;
        type Octets = Vec<u8>;
        type Stage = Vec<u8>;
        type Sections = Vec<ProtoRecord>;
    }

    const SERVER_MAC: EthernetAddress = EthernetAddress([0x02, 0, 0, 0, 0, 0x01]);
    const CLIENT_MAC: EthernetAddress = EthernetAddress([0x02, 0, 0, 0, 0, 0x02]);
    const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
    const LEASE_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 10);
    const ANSWER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 55);

    // Subnet mask (255.255.255.0), router (192.0.2.1), DNS server (192.0.2.1).
    const DHCP_VALUES: [u8; 12] = [255, 255, 255, 0, 192, 0, 2, 1, 192, 0, 2, 1];
    const DHCP_EXPLICIT: [Param; 3] = [
        Param {
            code: 1,
            value: DhcpSpan {
                start: 0,
                length: 4,
            },
        },
        Param {
            code: 3,
            value: DhcpSpan {
                start: 4,
                length: 4,
            },
        },
        Param {
            code: 6,
            value: DhcpSpan {
                start: 8,
                length: 4,
            },
        },
    ];

    let pools = [Pool {
        network: u32::from_be_bytes([192, 0, 2, 0]),
        mask: 0xffff_ff00,
        server_address: SERVER_IP.to_bits(),
        first: LEASE_IP.to_bits(),
        last: u32::from_be_bytes([192, 0, 2, 20]),
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let dhcp_cfg = DhcpServerConfig {
        pools: &pools,
        values: &DHCP_VALUES,
        explicit: &DHCP_EXPLICIT,
        clients: &[],
        classes: &[],
        subnets: &[],
        recognized: Codes::NONE,
        host: HostContext::STANDARD,
        default_lease: DhcpDuration::Seconds(3600),
        maximum_lease: DhcpDuration::Seconds(7200),
        lease_requests: LeaseRequests::Honored,
        offer_hold_ms: 60_000,
        decline_probation_s: None,
        unicast: Unicast::Possible,
        boot_server: 0,
        server_name: b"",
        boot_file: b"",
        client_id_bytes_max: 64,
        vendor_items: VendorItems::One,
    };
    let dhcp_limits = DhcpLimits {
        leases: 8,
        offers: 8,
        declined: 2,
    };
    let dl = dhcp_layout(&dhcp_limits, dhcp_cfg.pools).expect("DHCP server limits fit");
    let dhcp_engine = DhcpEngineServer::<DhcpHeap>::new(
        dhcp_cfg,
        DhcpServerArenas {
            bindings: vec![Binding::EMPTY; dl.bindings],
            offers: vec![Offer::EMPTY; dl.offers],
            declined: vec![
                Declined {
                    address: 0,
                    at_s: 0,
                };
                dl.declined
            ],
            joined: vec![0u8; dl.joined],
        },
        0,
        Restored {
            bindings: 0,
            declined: 0,
        },
    )
    .expect("DHCP server config is sound");

    // DNS server zone: example. with host.example. A 192.0.2.55.
    let dnl = dns_layout(&DnsLimits {
        zones: 2,
        records: 16,
        blocked: 2,
        octets: 1024,
        reply_records: 16,
    });
    let empty_record = ProtoRecord {
        name: ProtoName {
            wire: fictionet_codec::parse::Span::EMPTY,
        },
        kind: 0,
        class: 0,
        ttl: 0,
        data: fictionet_codec::parse::Span::EMPTY,
    };
    let mut dns_engine = DnsEngineServer::<DnsHeap>::new(
        DnsServerConfig { udp_payload: 1232 },
        DnsServerArenas {
            zones: vec![ZoneRow::EMPTY; dnl.zones],
            records: vec![RecordRow::EMPTY; dnl.records],
            blocked: vec![BlockedRow::EMPTY; dnl.blocked],
            octets: vec![0u8; dnl.octets],
            stage: vec![0u8; dnl.stage],
            sections: vec![empty_record; dnl.sections],
        },
    )
    .expect("DNS server config is sound");

    let origin = b"\x07example\0";
    let ns1 = b"\x03ns1\x07example\0";
    let mut soa = Vec::new();
    soa.extend_from_slice(ns1);
    soa.extend_from_slice(b"\x0ahostmaster\x07example\0");
    for v in [1u32, 3600, 600, 86400, 300] {
        soa.extend_from_slice(&v.to_be_bytes());
    }
    let zone = dns_engine
        .add_zone(
            origin,
            1,
            3600,
            &soa,
            DnsData {
                owner: origin,
                kind: 2,
                ttl: 3600,
                data: ns1,
            },
        )
        .unwrap();
    dns_engine
        .add_record(
            zone,
            DnsData {
                owner: b"\x04host\x07example\0",
                kind: 1,
                ttl: 300,
                data: &ANSWER_IP.octets(),
            },
        )
        .unwrap();

    let (mut client_dev, mut server_dev) = FixedPipe::pair();

    let mut server_iface = Interface::new(
        super::config_of(HardwareAddress::Ethernet(SERVER_MAC), 201),
        &mut server_dev,
        Instant::from_millis(0),
    );
    server_iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(SERVER_IP), 24)).unwrap();
    });

    let mut client_iface = Interface::new(
        super::config_of(HardwareAddress::Ethernet(CLIENT_MAC), 202),
        &mut client_dev,
        Instant::from_millis(0),
    );

    // Server sockets: DHCP UDP 67, DNS UDP 53, echo UDP 9090, echo TCP 8080.
    let mut s_dhcp_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_dhcp_rp = [0u8; 4 * 1500];
    let mut s_dhcp_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_dhcp_tp = [0u8; 4 * 1500];

    let mut s_dns_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_dns_rp = [0u8; 4 * 1500];
    let mut s_dns_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_dns_tp = [0u8; 4 * 1500];

    let mut s_udp_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_udp_rp = [0u8; 1024];
    let mut s_udp_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_udp_tp = [0u8; 1024];

    let mut s_tcp_rx = [0u8; 2048];
    let mut s_tcp_tx = [0u8; 2048];

    let mut server_storage = [
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
    ];
    let mut server_set = SocketSet::new(&mut server_storage[..]);

    let s_dhcp_udp = server_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut s_dhcp_rm[..], &mut s_dhcp_rp[..]),
        udp::PacketBuffer::new(&mut s_dhcp_tm[..], &mut s_dhcp_tp[..]),
    ));
    server_set
        .get_mut::<udp::Socket<'_>>(s_dhcp_udp)
        .bind(67)
        .unwrap();
    let mut dhcp_server = DhcpServer::new(dhcp_engine, s_dhcp_udp);

    let s_dns_udp = server_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut s_dns_rm[..], &mut s_dns_rp[..]),
        udp::PacketBuffer::new(&mut s_dns_tm[..], &mut s_dns_tp[..]),
    ));
    server_set
        .get_mut::<udp::Socket<'_>>(s_dns_udp)
        .bind(53)
        .unwrap();
    let mut dns_conns: [DnsConn<'_>; 0] = [];
    let mut dns_server = DnsServer::new(dns_engine, 53, s_dns_udp, &mut dns_conns[..]);
    let mut dns_datagram = vec![0u8; 4096];
    let mut dns_reply = vec![0u8; 4096];
    let mut dns_bufs = DnsBuffers {
        datagram: &mut dns_datagram,
        reply: &mut dns_reply,
    };

    let s_udp = server_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut s_udp_rm[..], &mut s_udp_rp[..]),
        udp::PacketBuffer::new(&mut s_udp_tm[..], &mut s_udp_tp[..]),
    ));
    server_set
        .get_mut::<udp::Socket<'_>>(s_udp)
        .bind(9090)
        .unwrap();

    let s_tcp = server_set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut s_tcp_rx[..]),
        tcp::SocketBuffer::new(&mut s_tcp_tx[..]),
    ));
    server_set
        .get_mut::<tcp::Socket<'_>>(s_tcp)
        .listen(8080)
        .unwrap();

    // Client sockets: DHCPv4, DNS, UDP, TCP.
    let mut c_udp_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut c_udp_rp = [0u8; 1024];
    let mut c_udp_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut c_udp_tp = [0u8; 1024];
    let mut c_tcp_rx = [0u8; 2048];
    let mut c_tcp_tx = [0u8; 2048];
    let mut dns_slots: [Option<DnsQuery>; 4] = [const { None }; 4];

    let mut client_storage = [
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
    ];
    let mut client_set = SocketSet::new(&mut client_storage[..]);
    let c_dhcp = client_set.add(DhcpSocket::new());
    let c_dns = client_set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER_IP)],
        &mut dns_slots[..],
    ));
    let c_udp = client_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut c_udp_rm[..], &mut c_udp_rp[..]),
        udp::PacketBuffer::new(&mut c_udp_tm[..], &mut c_udp_tp[..]),
    ));
    client_set
        .get_mut::<udp::Socket<'_>>(c_udp)
        .bind(40_000)
        .unwrap();
    let c_tcp = client_set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut c_tcp_rx[..]),
        tcp::SocketBuffer::new(&mut c_tcp_tx[..]),
    ));

    // All construction is finished; start counting allocations across the whole run.
    let ((), allocs) = count_allocations(|| {
        let mut now = Instant::from_millis(10);
        let mut scratch = [0u8; 64];

        macro_rules! step {
            ($t:expr) => {{
                let _ = client_iface.poll($t, &mut client_dev, &mut client_set);
                let _ = server_iface.poll($t, &mut server_dev, &mut server_set);
                let mut store = |_change: Change<'_>| {};
                dhcp_server.poll($t, &mut server_iface, &mut server_set, &mut store);
                let _ = dns_server.poll(
                    $t,
                    server_iface.ip_addrs(),
                    &mut server_set,
                    &mut dns_bufs,
                    Ask::Never,
                );
                let _ = server_iface.poll($t, &mut server_dev, &mut server_set);
                let _ = client_iface.poll($t, &mut client_dev, &mut client_set);
                let _ = client_iface.poll_at($t, &client_set);
                let _ = server_iface.poll_delay($t, &server_set);
            }};
        }

        // 1. Acquire a DHCPv4 lease.
        let mut leased = false;
        for _ in 0..400 {
            step!(now);
            if let Some(DhcpEvent::Configured(cfg)) =
                client_set.get_mut::<DhcpSocket<'_>>(c_dhcp).poll()
            {
                assert_eq!(cfg.address.address(), LEASE_IP);
                client_iface.update_ip_addrs(|a| {
                    a.clear();
                    a.push(IpCidr::from(cfg.address)).unwrap();
                });
                if let Some(router) = cfg.router {
                    client_iface
                        .routes_mut()
                        .add_default_ipv4_route(router)
                        .unwrap();
                }
                leased = true;
                break;
            }
            now += fictionet_net::time::Duration::from_millis(100);
        }
        assert!(leased, "DHCPv4 lease must succeed");

        // 2. Resolve two concurrent DNS queries and a follow-up query.
        let q1 = client_set
            .get_mut::<DnsSocket<'_>>(c_dns)
            .start_query(client_iface.context(), "host.example", DnsQueryType::A)
            .unwrap();
        let q2 = client_set
            .get_mut::<DnsSocket<'_>>(c_dns)
            .start_query(client_iface.context(), "host.example", DnsQueryType::A)
            .unwrap();
        let (mut r1, mut r2) = (false, false);
        for _ in 0..80 {
            step!(now);
            let dns = client_set.get_mut::<DnsSocket<'_>>(c_dns);
            if !r1 && let Ok(addrs) = dns.get_query_result(q1) {
                assert_eq!(addrs.as_slice(), &[IpAddress::Ipv4(ANSWER_IP)]);
                r1 = true;
            }
            if !r2 && let Ok(addrs) = dns.get_query_result(q2) {
                assert_eq!(addrs.as_slice(), &[IpAddress::Ipv4(ANSWER_IP)]);
                r2 = true;
            }
            if r1 && r2 {
                break;
            }
            now += fictionet_net::time::Duration::from_millis(20);
        }
        assert!(r1 && r2, "concurrent DNS queries must resolve");

        let q3 = client_set
            .get_mut::<DnsSocket<'_>>(c_dns)
            .start_query(client_iface.context(), "host.example", DnsQueryType::A)
            .unwrap();
        let mut r3 = false;
        for _ in 0..80 {
            step!(now);
            if let Ok(addrs) = client_set
                .get_mut::<DnsSocket<'_>>(c_dns)
                .get_query_result(q3)
            {
                assert_eq!(addrs.as_slice(), &[IpAddress::Ipv4(ANSWER_IP)]);
                r3 = true;
                break;
            }
            now += fictionet_net::time::Duration::from_millis(20);
        }
        assert!(r3, "follow-up DNS query must resolve");

        // 3. Exchange UDP and TCP traffic.
        client_set
            .get_mut::<udp::Socket<'_>>(c_udp)
            .send_slice(
                b"hello-udp",
                IpEndpoint::new(IpAddress::Ipv4(SERVER_IP), 9090),
            )
            .unwrap();
        client_set
            .get_mut::<tcp::Socket<'_>>(c_tcp)
            .connect(
                client_iface.context(),
                (IpAddress::Ipv4(SERVER_IP), 8080),
                41_000,
            )
            .unwrap();

        let mut udp_echoed = false;
        let mut tcp_sent = false;
        let mut tcp_echoed = false;

        for _ in 0..80 {
            step!(now);

            let su = server_set.get_mut::<udp::Socket<'_>>(s_udp);
            if let Ok((data, meta)) = su.recv() {
                let n = data.len();
                scratch[..n].copy_from_slice(data);
                su.send_slice(&scratch[..n], meta.endpoint).unwrap();
            }
            let cu = client_set.get_mut::<udp::Socket<'_>>(c_udp);
            if let Ok((data, _)) = cu.recv() {
                assert_eq!(data, b"hello-udp");
                udp_echoed = true;
            }

            let ct = client_set.get_mut::<tcp::Socket<'_>>(c_tcp);
            if !tcp_sent && ct.can_send() {
                ct.send_slice(b"hello-tcp").unwrap();
                tcp_sent = true;
            }
            let st = server_set.get_mut::<tcp::Socket<'_>>(s_tcp);
            if st.can_recv() {
                let n = st.recv_slice(&mut scratch).unwrap();
                st.send_slice(&scratch[..n]).unwrap();
            }
            let ct = client_set.get_mut::<tcp::Socket<'_>>(c_tcp);
            if ct.can_recv() {
                let n = ct.recv_slice(&mut scratch).unwrap();
                assert_eq!(&scratch[..n], b"hello-tcp");
                tcp_echoed = true;
                ct.close();
            }

            if udp_echoed && tcp_echoed {
                break;
            }
            now += fictionet_net::time::Duration::from_millis(10);
        }
        assert!(udp_echoed, "UDP echo must succeed");
        assert!(tcp_echoed, "TCP echo must succeed");
    });

    assert_eq!(
        allocs, 0,
        "polling with traffic, DHCPv4 and DNS must make zero heap allocations (allocs={allocs})"
    );
}

#[cfg(feature = "socket-dhcpv4")]
#[test]
fn poll_allocates_nothing_with_refused_dhcp_parameter_request_list() {
    use fictionet_net::socket::dhcpv4::Socket as DhcpSocket;
    use fictionet_net::time::Duration;
    use fictionet_proto_dhcp::dhcp;

    let long_list = [1u8; 400];
    let lease_overflow_list = [1u8; 270];
    let refused_cases: [(&[u8], Option<Duration>); 5] = [
        (&[0], None),
        (&[], None),
        (&[51], None),
        (&long_list, None),
        (&lease_overflow_list, Some(Duration::from_secs(3600))),
    ];

    for (case_idx, (refused, max_lease)) in refused_cases.iter().enumerate() {
        let client_mac = EthernetAddress([0x02, 0, 0, 0, 0x20, (case_idx + 1) as u8]);
        let (mut client_dev, mut peer_dev) = FixedPipe::pair();
        let mut client_iface = Interface::new(
            super::config_of(HardwareAddress::Ethernet(client_mac), 300 + case_idx as u64),
            &mut client_dev,
            Instant::from_millis(0),
        );

        let mut client_storage = [SocketStorage::EMPTY];
        let mut client_set = SocketSet::new(&mut client_storage[..]);
        let mut dhcp_sock = DhcpSocket::new();
        dhcp_sock.set_max_lease_duration(*max_lease);
        dhcp_sock.set_parameter_request_list(refused);
        let _ = client_set.add(dhcp_sock);

        let (saw_fallback_discover, allocs) = count_allocations(|| {
            let mut now = Instant::from_millis(0);
            let mut saw_fallback = false;
            for _ in 0..20 {
                let _ = client_iface.poll(now, &mut client_dev, &mut client_set);
                while let Some((rx, _)) = peer_dev.receive(now) {
                    rx.consume(|frame| {
                        // 14-octet Ethernet + 20-octet IPv4 + 8-octet UDP header.
                        if let Some(payload) = frame.get(42..)
                            && let Ok(msg) = dhcp::decode(payload)
                            && msg.kind == dhcp::MessageType::Discover
                        {
                            let mut opt_buf = [0u8; 32];
                            if let dhcp::Value::Held(n) =
                                dhcp::option(payload, msg.overload, 55, &mut opt_buf)
                            {
                                assert_eq!(
                                    &opt_buf[..n],
                                    &[1, 3, 6],
                                    "refused list must fall back to [1, 3, 6]"
                                );
                                saw_fallback = true;
                            }
                        }
                    });
                }
                now = client_iface
                    .poll_at(now, &client_set)
                    .filter(|&next| next > now)
                    .unwrap_or_else(|| now + Duration::from_millis(500));
            }
            saw_fallback
        });

        assert!(
            saw_fallback_discover,
            "refused parameter request list case {case_idx} must still send fallback DISCOVER"
        );
        assert_eq!(
            allocs, 0,
            "refused parameter request list case {case_idx} must not allocate on poll (allocs={allocs})"
        );
    }
}
