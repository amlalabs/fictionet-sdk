//! Direct no-facade benchmark of Fictionet's fused stack (`Chain`/`Pair` +
//! `fictionet-layer-{link,ip,tcp,udp}` on caller arenas, with ZERO dependency
//! on `fictionet-net`) side-by-side against upstream `smoltcp 0.14.0`.
//!
//! Both stacks share the exact same in-memory `VecDeque<Vec<u8>>` frame queue
//! with preallocated spare buffers, identical MTU (1500 IP / 1514 Ethernet),
//! full checksums ON, default TCP Timestamps ON on Fictionet, exact payload
//! byte verification, and zero steady-state heap allocations.

use divan::Bencher;
use fictionet_bench_support::Bench;

fn main() {
    fictionet_bench_support::main();
}

fn pattern(len: usize, seed: u8) -> Vec<u8> {
    let mut out = vec![0u8; len];
    let mut i = 0;
    while i < len {
        out[i] = seed.wrapping_add((i.wrapping_mul(31) ^ (i >> 3)) as u8);
        i += 1;
    }
    out
}

mod direct {
    use std::collections::VecDeque;

    use fictionet_core::Address;
    use fictionet_core::layer::{Chain, Layer, Pair, Rows, Takes};
    use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest};
    use fictionet_interface_frames::Wire;
    use fictionet_layer_ip::{
        ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
        Limits as IpLimits, MESSAGE_MAX, Memory as IpMemory, Message, NO_CIDR4, NO_CIDR6,
        NO_MESSAGE, QUEUE, SLOTS, Slot,
    };
    use fictionet_layer_link::{
        Arenas as LinkArenas, Arrays as LinkArrays, Config as LinkConfig, Link,
        Medium as LinkMedium,
    };
    use fictionet_layer_tcp::{
        Arenas as TcpArenas, Bound, Config as TcpConfig, Conn, Ends, Memory as TcpMemory, NO_RESET,
        Owed as TcpOwed, RESETS, State as TcpState, Tcp,
    };
    use fictionet_layer_udp::{
        Arenas as UdpArenas, Config as UdpConfig, Memory as UdpMemory, Meta, Queue as UdpQueue,
        Socket as UdpRow, Udp,
    };
    use fictionet_proto_tcp::segment::Network;

    use crate::pattern;

    const REASSEMBLY_DATA: usize = 1504;
    const TCP_BUF: usize = 65535;
    const UDP_META: usize = 16;
    const UDP_BYTES: usize = 16384;

    struct WireQueue {
        queue: VecDeque<Vec<u8>>,
        spare: Vec<Vec<u8>>,
    }

    impl WireQueue {
        fn new() -> Self {
            let mut spare = Vec::with_capacity(128);
            for _ in 0..128 {
                spare.push(Vec::with_capacity(1600));
            }
            Self {
                queue: VecDeque::with_capacity(128),
                spare,
            }
        }
    }

    struct IpArena;
    impl IpMemory for IpArena {
        type Addresses4 = [Cidr4; IP_ADDRESSES];
        type Addresses6 = [Cidr6; IP_ADDRESSES];
        type Slots = [Slot; SLOTS];
        type Reassembly = Vec<u8>;
        type Messages = [Message; QUEUE];
        type MessageBytes = Vec<u8>;
    }

    struct SingleTcpRow([Conn<Vec<u8>>; 1]);
    impl Rows<Conn<Vec<u8>>> for SingleTcpRow {
        #[inline]
        fn count(&self) -> usize {
            1
        }
        #[inline]
        fn row(&self, at: usize) -> Option<&Conn<Vec<u8>>> {
            if at == 0 { Some(&self.0[0]) } else { None }
        }
        #[inline]
        fn row_mut(&mut self, at: usize) -> Option<&mut Conn<Vec<u8>>> {
            if at == 0 { Some(&mut self.0[0]) } else { None }
        }
    }

    struct DirectTcp;
    impl TcpMemory for DirectTcp {
        type Buffer = Vec<u8>;
        type Rows = SingleTcpRow;
        type Owed = [TcpOwed; RESETS];
    }

    type DirectUdpRow = UdpRow<Vec<Meta>, Vec<u8>>;

    struct SingleUdpRow([DirectUdpRow; 1]);
    impl Rows<DirectUdpRow> for SingleUdpRow {
        #[inline]
        fn count(&self) -> usize {
            1
        }
        #[inline]
        fn row(&self, at: usize) -> Option<&DirectUdpRow> {
            if at == 0 { Some(&self.0[0]) } else { None }
        }
        #[inline]
        fn row_mut(&mut self, at: usize) -> Option<&mut DirectUdpRow> {
            if at == 0 { Some(&mut self.0[0]) } else { None }
        }
    }

    struct DirectUdp;
    impl UdpMemory for DirectUdp {
        type Meta = Vec<Meta>;
        type Payload = Vec<u8>;
        type Rows = SingleUdpRow;
    }

    type Stack = Chain<Chain<Link<LinkArrays>, Ip<IpArena>>, Pair<Tcp<DirectTcp>, Udp<DirectUdp>>>;

    const fn v4_bits(last: u8) -> u32 {
        u32::from_be_bytes([10, 0, 0, last])
    }

    const fn v6_bits(last: u8) -> u128 {
        u128::from_be_bytes([0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, last])
    }

    #[allow(clippy::too_many_lines, reason = "benchmark stack fixture setup")]
    fn make_stack(ethernet: bool, last: u8, udp_port: u16) -> Stack {
        let (medium, mac) = if ethernet {
            (LinkMedium::Ethernet, [2, 0, 0, 0, 0, last])
        } else {
            (LinkMedium::Ip, [0; 6])
        };
        let mut link = Link::new(
            &LinkConfig::DEFAULT,
            LinkArenas::arrays(),
            medium,
            mac,
            u64::from(last),
        )
        .expect("default link arenas");
        link.addresses[0] = v4_bits(last);
        link.addresses_len = 1;

        let limits = IpLimits::new(MESSAGE_MAX, REASSEMBLY_DATA);
        let need = fictionet_layer_ip::layout(&limits);
        let mut ip = Ip::new(
            IpConfig::new(1500),
            &limits,
            IpArenas {
                addresses4: [NO_CIDR4; IP_ADDRESSES],
                addresses6: [NO_CIDR6; IP_ADDRESSES],
                slots: [FREE; SLOTS],
                reassembly: vec![0; need.reassembly_bytes],
                messages: [NO_MESSAGE; QUEUE],
                message_bytes: vec![0; need.messages_bytes],
            },
        )
        .expect("ip arenas");
        assert!(ip.host.add4(Cidr4 {
            address: v4_bits(last),
            prefix: 24,
        }));
        assert!(ip.host.add6(Cidr6 {
            address: v6_bits(last),
            prefix: 64,
        }));
        ip.configured();

        let mut conn = Conn::closed(vec![0; TCP_BUF], vec![0; TCP_BUF]);
        conn.ack_delay_ms = 0;
        let tcp_cfg = TcpConfig {
            connections: 1,
            receive_bytes: TCP_BUF,
            send_bytes: TCP_BUF,
            resets: RESETS,
        };
        let mut key = [0u8; 32];
        key[0] = last;
        let tcp = Tcp::new(
            &tcp_cfg,
            TcpArenas {
                rows: SingleTcpRow([conn]),
                owed: [NO_RESET; RESETS],
            },
            key,
        )
        .expect("tcp arenas");

        let mut urow = UdpRow {
            port: 0,
            address: None,
            remote: None,
            rx: UdpQueue::new(vec![Meta::EMPTY; UDP_META], vec![0; UDP_BYTES]),
            tx: UdpQueue::new(vec![Meta::EMPTY; UDP_META], vec![0; UDP_BYTES]),
        };
        assert!(matches!(
            urow.bind(&BindRequest {
                address: None,
                port: udp_port,
                remote: None,
            }),
            BindOutcome::Bound(_)
        ));
        let udp_cfg = UdpConfig {
            sockets: 1,
            entries: UDP_META,
            payload_bytes: UDP_BYTES,
        };
        let mut udp = Udp::new(
            &udp_cfg,
            UdpArenas {
                rows: SingleUdpRow([urow]),
            },
        )
        .expect("udp arenas");
        udp.source4 = v4_bits(last);
        udp.source6 = v6_bits(last);
        udp.size4_max = 1500 - fictionet_layer_ip::HEADER4;
        udp.size6_max = 1500 - fictionet_layer_ip::HEADER6;

        Chain::new(
            Chain::new(link, ip),
            Pair::new(
                tcp,
                fictionet_layer_tcp::PROTOCOL,
                udp,
                fictionet_layer_udp::PROTOCOL,
            ),
        )
    }

    #[inline]
    fn poll_stack(stack: &mut Stack, now: u64, rx: &mut WireQueue, tx: &mut WireQueue) {
        while let Some(frame) = rx.queue.pop_front() {
            let _ = stack.arrive(now, Wire { bytes: &frame });
            rx.spare.push(frame);
        }
        while let Some(head) = stack.prepare(now) {
            let mut packet = tx.spare.pop().unwrap_or_default();
            packet.clear();
            packet.resize(head.len, 0);
            stack.emit(now, &mut packet);
            tx.queue.push_back(packet);
        }
    }

    #[inline]
    const fn tcp_row_mut(stack: &mut Stack) -> &mut Conn<Vec<u8>> {
        &mut stack.upper.first.rows.0[0]
    }

    #[inline]
    const fn tcp_row(stack: &Stack) -> &Conn<Vec<u8>> {
        &stack.upper.first.rows.0[0]
    }

    #[inline]
    const fn udp_row_mut(stack: &mut Stack) -> &mut DirectUdpRow {
        &mut stack.upper.second.rows.0[0]
    }

    fn tcp_read_all(conn: &mut Conn<Vec<u8>>, dst: &mut [u8]) -> usize {
        let n = conn.recv.buffer.len.min(dst.len());
        if n > 0 {
            conn.recv.buffer.read_at(0, &mut dst[..n]);
            conn.consume(n);
        }
        n
    }

    pub struct World {
        a: Stack,
        b: Stack,
        a_to_b: WireQueue,
        b_to_a: WireQueue,
        now: u64,
        port: u16,
        ipv6: bool,
        tx_buf: Vec<u8>,
        reply_buf: Vec<u8>,
        rx_buf: Vec<u8>,
    }

    impl World {
        #[allow(clippy::too_many_lines, reason = "benchmark world setup")]
        pub fn new(ethernet: bool, ipv6: bool, connect: bool) -> Self {
            let mut world = Self {
                a: make_stack(ethernet, 1, 5000),
                b: make_stack(ethernet, 2, 5001),
                a_to_b: WireQueue::new(),
                b_to_a: WireQueue::new(),
                now: 0,
                port: 10000,
                ipv6,
                tx_buf: pattern(65536, 0x5a),
                reply_buf: pattern(256, 0xa5),
                rx_buf: vec![0; 65536],
            };
            if connect {
                world.connect_pair(10000);
            }
            world
        }

        const fn ends(&self, local_port: u16) -> Ends {
            let network = if self.ipv6 {
                Network::V6 {
                    source: v6_bits(1),
                    destination: v6_bits(2),
                }
            } else {
                Network::V4 {
                    source: v4_bits(1),
                    destination: v4_bits(2),
                }
            };
            Ends {
                network,
                local_port,
                remote_port: 80,
            }
        }

        fn connect_pair(&mut self, local_port: u16) {
            tcp_row_mut(&mut self.b)
                .open_passive(80, Bound::Any)
                .unwrap();
            let ends = self.ends(local_port);
            tcp_row_mut(&mut self.a)
                .open_active(ends, self.now)
                .unwrap();
            for _ in 0..4 {
                self.poll_until_quiet();
            }
            assert_eq!(tcp_row(&self.a).state, TcpState::Established);
            assert_eq!(tcp_row(&self.b).state, TcpState::Established);
        }

        fn poll_until_quiet(&mut self) {
            loop {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                if self.a_to_b.queue.is_empty() && self.b_to_a.queue.is_empty() {
                    return;
                }
            }
        }

        /// Mirrors `against.rs` single-write `segment`/`bulk`/`ethernet` loop.
        pub fn segment(&mut self, len: usize) -> usize {
            self.now += 1;
            assert_eq!(
                tcp_row_mut(&mut self.a).send(&self.tx_buf[..len]).unwrap(),
                len
            );
            let mut read = 0;
            loop {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                let got = tcp_read_all(tcp_row_mut(&mut self.b), &mut self.rx_buf[read..]);
                read += got;
                if self.a_to_b.queue.is_empty() && self.b_to_a.queue.is_empty() {
                    assert_eq!(&self.rx_buf[..read], &self.tx_buf[..len]);
                    return read;
                }
            }
        }

        /// Sustained streaming of `total` bytes with exact byte verification.
        pub fn stream(&mut self, total: usize) {
            self.now += 1;
            let mut sent = 0;
            let mut recv = 0;
            while recv < total {
                if sent < total {
                    let c = tcp_row_mut(&mut self.a);
                    if c.send.buffer.room() > 0 {
                        sent += c.send(&self.tx_buf[sent..total]).unwrap();
                    }
                }
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                recv += tcp_read_all(tcp_row_mut(&mut self.b), &mut self.rx_buf[recv..total]);
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        /// Bidirectional RPC ping-pong with exact byte verification.
        pub fn rpc_pingpong(&mut self, len: usize) {
            self.now += 1;
            assert_eq!(
                tcp_row_mut(&mut self.a).send(&self.tx_buf[..len]).unwrap(),
                len
            );
            let mut request_got = 0;
            while request_got < len {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                request_got +=
                    tcp_read_all(tcp_row_mut(&mut self.b), &mut self.rx_buf[request_got..len]);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
            assert_eq!(
                tcp_row_mut(&mut self.b)
                    .send(&self.reply_buf[..len])
                    .unwrap(),
                len
            );
            let mut reply_got = 0;
            while reply_got < len {
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                reply_got +=
                    tcp_read_all(tcp_row_mut(&mut self.a), &mut self.rx_buf[reply_got..len]);
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..len], &self.reply_buf[..len]);
        }

        /// Full 3-way handshake + data exchange + graceful FIN close.
        pub fn lifecycle(&mut self, len: usize) {
            self.now += 1;
            let port = self.port;
            self.port = if self.port == 60000 {
                10000
            } else {
                self.port + 1
            };
            let _ = tcp_row_mut(&mut self.b).abort();
            let _ = tcp_row_mut(&mut self.a).abort();
            self.poll_until_quiet();

            tcp_row_mut(&mut self.b)
                .open_passive(80, Bound::Any)
                .unwrap();
            let ends = self.ends(port);
            tcp_row_mut(&mut self.a)
                .open_active(ends, self.now)
                .unwrap();
            while tcp_row(&self.a).state != TcpState::Established
                || tcp_row(&self.b).state != TcpState::Established
            {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
            }
            assert_eq!(
                tcp_row_mut(&mut self.a).send(&self.tx_buf[..len]).unwrap(),
                len
            );
            let mut got = 0;
            while got < len {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                got += tcp_read_all(tcp_row_mut(&mut self.b), &mut self.rx_buf[got..len]);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);

            let _ = tcp_row_mut(&mut self.a).close();
            self.poll_until_quiet();
            let _ = tcp_row_mut(&mut self.b).close();
            self.poll_until_quiet();
            assert_eq!(tcp_row(&self.b).state, TcpState::Closed);
            assert_eq!(tcp_row(&self.a).state, TcpState::TimeWait);
        }

        const fn udp_addrs(&self) -> (Address, Address) {
            if self.ipv6 {
                (Address::v6(v6_bits(1)), Address::v6(v6_bits(2)))
            } else {
                (Address::v4(v4_bits(1)), Address::v4(v4_bits(2)))
            }
        }

        /// Single UDP datagram of `len` bytes, verified byte-for-byte.
        pub fn udp_one(&mut self, len: usize) {
            self.now += 1;
            let (local, remote) = self.udp_addrs();
            assert!(
                udp_row_mut(&mut self.a)
                    .tx
                    .push(local, remote, 5001, &self.tx_buf[..len])
            );
            self.poll_until_quiet();
            let ub = udp_row_mut(&mut self.b);
            let data = ub.rx.front_data();
            let n = data.len();
            self.rx_buf[..n].copy_from_slice(data);
            ub.rx.pop();
            assert_eq!(n, len);
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
        }

        /// Burst of `count` UDP datagrams of `len` bytes each.
        pub fn udp_burst(&mut self, count: usize, len: usize) {
            self.now += 1;
            let (local, remote) = self.udp_addrs();
            {
                let ua = udp_row_mut(&mut self.a);
                for i in 0..count {
                    let off = i * len;
                    assert!(
                        ua.tx
                            .push(local, remote, 5001, &self.tx_buf[off..off + len])
                    );
                }
            }
            self.poll_until_quiet();
            let ub = udp_row_mut(&mut self.b);
            for i in 0..count {
                let off = i * len;
                let data = ub.rx.front_data();
                let n = data.len();
                self.rx_buf[..n].copy_from_slice(data);
                ub.rx.pop();
                assert_eq!(n, len);
                assert_eq!(&self.rx_buf[..len], &self.tx_buf[off..off + len]);
            }
        }
    }
}

mod smol {
    use std::cell::RefCell;
    use std::collections::VecDeque;
    use std::rc::Rc;

    use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
    use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
    use smoltcp::socket::{tcp, udp};
    use smoltcp::time::Instant;
    use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

    use crate::pattern;

    struct Link {
        queue: VecDeque<Vec<u8>>,
        spare: Vec<Vec<u8>>,
    }

    type Shared = Rc<RefCell<Link>>;

    pub struct Pipe {
        rx: Shared,
        tx: Shared,
        medium: Medium,
    }

    pub struct Rx(Vec<u8>, Shared);
    pub struct Tx(Shared);

    impl RxToken for Rx {
        fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
            let r = f(&self.0);
            self.1.borrow_mut().spare.push(self.0);
            r
        }
    }

    impl TxToken for Tx {
        fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
            let mut link = self.0.borrow_mut();
            let mut packet = link.spare.pop().unwrap_or_default();
            packet.clear();
            packet.resize(len, 0);
            let r = f(&mut packet);
            link.queue.push_back(packet);
            r
        }
    }

    impl Device for Pipe {
        type RxToken<'a> = Rx;
        type TxToken<'a> = Tx;

        fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
            let packet = self.rx.borrow_mut().queue.pop_front()?;
            Some((Rx(packet, self.rx.clone()), Tx(self.tx.clone())))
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

    fn link() -> Shared {
        let mut spare = Vec::with_capacity(128);
        for _ in 0..128 {
            spare.push(Vec::with_capacity(1600));
        }
        Rc::new(RefCell::new(Link {
            queue: VecDeque::with_capacity(128),
            spare,
        }))
    }

    fn pipes(medium: Medium) -> (Pipe, Pipe) {
        let (x, y) = (link(), link());
        let a = Pipe {
            rx: x.clone(),
            tx: y.clone(),
            medium,
        };
        (
            a,
            Pipe {
                rx: y,
                tx: x,
                medium,
            },
        )
    }

    fn iface(device: &mut Pipe, last: u8) -> Interface {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            Medium::Ip => HardwareAddress::Ip,
        };
        let config = Config::new(hardware);
        let mut iface = Interface::new(config, device, Instant::from_millis(0));
        iface.update_ip_addrs(|addrs| {
            addrs
                .push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
                .unwrap();
            addrs
                .push(IpCidr::new(
                    IpAddress::v6(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last)),
                    64,
                ))
                .unwrap();
        });
        iface
    }

    pub struct World {
        a: Interface,
        b: Interface,
        da: Pipe,
        db: Pipe,
        sa: SocketSet<'static>,
        sb: SocketSet<'static>,
        client: SocketHandle,
        server: SocketHandle,
        ua: SocketHandle,
        ub: SocketHandle,
        now: i64,
        port: u16,
        ipv6: bool,
        tx_buf: Vec<u8>,
        reply_buf: Vec<u8>,
        rx_buf: Vec<u8>,
    }

    impl World {
        #[allow(clippy::too_many_lines, reason = "benchmark world setup")]
        pub fn new(ethernet: bool, ipv6: bool, connect: bool) -> Self {
            let medium = if ethernet {
                Medium::Ethernet
            } else {
                Medium::Ip
            };
            let (mut da, mut db) = pipes(medium);
            let a = iface(&mut da, 1);
            let b = iface(&mut db, 2);
            let mut sa = SocketSet::new(Vec::with_capacity(2));
            let mut sb = SocketSet::new(Vec::with_capacity(2));

            let mut srv = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 65535]),
                tcp::SocketBuffer::new(vec![0; 65535]),
            );
            srv.set_ack_delay(None);
            if connect {
                srv.listen(80).unwrap();
            }
            let server = sb.add(srv);

            let mut cli = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 65535]),
                tcp::SocketBuffer::new(vec![0; 65535]),
            );
            cli.set_ack_delay(None);
            let client = sa.add(cli);

            let meta = || vec![udp::PacketMetadata::EMPTY; 16];
            let mut client_udp = udp::Socket::new(
                udp::PacketBuffer::new(meta(), vec![0; 16384]),
                udp::PacketBuffer::new(meta(), vec![0; 16384]),
            );
            client_udp.bind(5000).unwrap();
            let ua = sa.add(client_udp);

            let mut server_udp = udp::Socket::new(
                udp::PacketBuffer::new(meta(), vec![0; 16384]),
                udp::PacketBuffer::new(meta(), vec![0; 16384]),
            );
            server_udp.bind(5001).unwrap();
            let ub = sb.add(server_udp);

            let mut world = Self {
                a,
                b,
                da,
                db,
                sa,
                sb,
                client,
                server,
                ua,
                ub,
                now: 0,
                port: 10000,
                ipv6,
                tx_buf: pattern(65536, 0x5a),
                reply_buf: pattern(256, 0xa5),
                rx_buf: vec![0; 65536],
            };
            if connect {
                let dst = world.peer_ip();
                world
                    .sa
                    .get_mut::<tcp::Socket<'_>>(world.client)
                    .connect(world.a.context(), (dst, 80), 10000)
                    .unwrap();
                for _ in 0..4 {
                    world.poll_until_quiet();
                }
                assert!(
                    world.sa.get::<tcp::Socket<'_>>(world.client).may_send(),
                    "connected"
                );
            }
            world
        }

        const fn peer_ip(&self) -> IpAddress {
            if self.ipv6 {
                IpAddress::v6(0xfd00, 0, 0, 0, 0, 0, 0, 2)
            } else {
                IpAddress::v4(10, 0, 0, 2)
            }
        }

        fn poll_until_quiet(&mut self) {
            let now = Instant::from_millis(self.now);
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return;
                }
            }
        }

        pub fn segment(&mut self, len: usize) -> usize {
            self.now += 1;
            let now = Instant::from_millis(self.now);
            assert_eq!(
                self.sa
                    .get_mut::<tcp::Socket<'_>>(self.client)
                    .send_slice(&self.tx_buf[..len])
                    .unwrap(),
                len
            );
            let mut read = 0;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                while s.can_recv() {
                    read += s.recv_slice(&mut self.rx_buf[read..]).unwrap();
                }
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    assert_eq!(&self.rx_buf[..read], &self.tx_buf[..len]);
                    return read;
                }
            }
        }

        pub fn stream(&mut self, total: usize) {
            self.now += 1;
            let now = Instant::from_millis(self.now);
            let mut sent = 0;
            let mut recv = 0;
            while recv < total {
                if sent < total {
                    let c = self.sa.get_mut::<tcp::Socket<'_>>(self.client);
                    if c.can_send() {
                        sent += c.send_slice(&self.tx_buf[sent..total]).unwrap();
                    }
                }
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                while s.can_recv() {
                    recv += s.recv_slice(&mut self.rx_buf[recv..total]).unwrap();
                }
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        pub fn rpc_pingpong(&mut self, len: usize) {
            self.now += 1;
            let now = Instant::from_millis(self.now);
            assert_eq!(
                self.sa
                    .get_mut::<tcp::Socket<'_>>(self.client)
                    .send_slice(&self.tx_buf[..len])
                    .unwrap(),
                len
            );
            let mut request_got = 0;
            while request_got < len {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                while s.can_recv() {
                    request_got += s.recv_slice(&mut self.rx_buf[request_got..len]).unwrap();
                }
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
            assert_eq!(
                self.sb
                    .get_mut::<tcp::Socket<'_>>(self.server)
                    .send_slice(&self.reply_buf[..len])
                    .unwrap(),
                len
            );
            let mut reply_got = 0;
            while reply_got < len {
                self.b.poll(now, &mut self.db, &mut self.sb);
                self.a.poll(now, &mut self.da, &mut self.sa);
                let c = self.sa.get_mut::<tcp::Socket<'_>>(self.client);
                while c.can_recv() {
                    reply_got += c.recv_slice(&mut self.rx_buf[reply_got..len]).unwrap();
                }
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..len], &self.reply_buf[..len]);
        }

        pub fn lifecycle(&mut self, len: usize) {
            self.now += 1;
            let port = self.port;
            self.port = if self.port == 60000 {
                10000
            } else {
                self.port + 1
            };
            self.sb.get_mut::<tcp::Socket<'_>>(self.server).abort();
            self.sa.get_mut::<tcp::Socket<'_>>(self.client).abort();
            self.poll_until_quiet();

            self.sb
                .get_mut::<tcp::Socket<'_>>(self.server)
                .listen(80)
                .unwrap();
            let dst = self.peer_ip();
            self.sa
                .get_mut::<tcp::Socket<'_>>(self.client)
                .connect(self.a.context(), (dst, 80), port)
                .unwrap();

            let now = Instant::from_millis(self.now);
            while !self.sa.get::<tcp::Socket<'_>>(self.client).may_send()
                || !self.sb.get::<tcp::Socket<'_>>(self.server).may_recv()
            {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
            }
            assert_eq!(
                self.sa
                    .get_mut::<tcp::Socket<'_>>(self.client)
                    .send_slice(&self.tx_buf[..len])
                    .unwrap(),
                len
            );
            let mut got = 0;
            while got < len {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                while s.can_recv() {
                    got += s.recv_slice(&mut self.rx_buf[got..len]).unwrap();
                }
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);

            self.sa.get_mut::<tcp::Socket<'_>>(self.client).close();
            self.poll_until_quiet();
            self.sb.get_mut::<tcp::Socket<'_>>(self.server).close();
            self.poll_until_quiet();
            assert_eq!(
                self.sb.get::<tcp::Socket<'_>>(self.server).state(),
                tcp::State::Closed
            );
            assert_eq!(
                self.sa.get::<tcp::Socket<'_>>(self.client).state(),
                tcp::State::TimeWait
            );
        }

        pub fn udp_one(&mut self, len: usize) {
            self.now += 1;
            let to = (self.peer_ip(), 5001);
            self.sa
                .get_mut::<udp::Socket<'_>>(self.ua)
                .send_slice(&self.tx_buf[..len], to)
                .unwrap();
            self.poll_until_quiet();
            let (n, _) = self
                .sb
                .get_mut::<udp::Socket<'_>>(self.ub)
                .recv_slice(&mut self.rx_buf[..len])
                .unwrap();
            assert_eq!(n, len);
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
        }

        pub fn udp_burst(&mut self, count: usize, len: usize) {
            self.now += 1;
            let to = (self.peer_ip(), 5001);
            {
                let ua = self.sa.get_mut::<udp::Socket<'_>>(self.ua);
                for i in 0..count {
                    let off = i * len;
                    ua.send_slice(&self.tx_buf[off..off + len], to).unwrap();
                }
            }
            self.poll_until_quiet();
            let ub = self.sb.get_mut::<udp::Socket<'_>>(self.ub);
            for i in 0..count {
                let off = i * len;
                let (n, _) = ub.recv_slice(&mut self.rx_buf[..len]).unwrap();
                assert_eq!(n, len);
                assert_eq!(&self.rx_buf[..len], &self.tx_buf[off..off + len]);
            }
        }
    }
}

const STACKS: [&str; 2] = ["smoltcp", "direct"];

fn bench_segment(
    bencher: Bencher<'_, '_>,
    stack: &str,
    name: &str,
    len: usize,
    eth: bool,
    v6: bool,
) {
    let bench = Bench::new(bencher)
        .case(format!("{name} {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(eth, v6, true);
        bench.run(|| assert_eq!(world.segment(len), len));
    } else {
        let mut world = direct::World::new(eth, v6, true);
        bench.run(|| assert_eq!(world.segment(len), len));
    }
}

fn bench_stream(
    bencher: Bencher<'_, '_>,
    stack: &str,
    name: &str,
    bytes: usize,
    eth: bool,
    v6: bool,
) {
    let bench = Bench::new(bencher)
        .case(format!("{name} {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(eth, v6, true);
        bench.run(|| world.stream(bytes));
    } else {
        let mut world = direct::World::new(eth, v6, true);
        bench.run(|| world.stream(bytes));
    }
}

fn bench_udp(bencher: Bencher<'_, '_>, stack: &str, name: &str, len: usize, eth: bool, v6: bool) {
    let bench = Bench::new(bencher)
        .case(format!("{name} {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(eth, v6, false);
        bench.run(|| world.udp_one(len));
    } else {
        let mut world = direct::World::new(eth, v6, false);
        bench.run(|| world.udp_one(len));
    }
}

// --- 4 baseline single-connection rows (mirrors against.rs) ---

#[divan::bench(args = STACKS)]
fn segment(bencher: Bencher<'_, '_>, stack: &str) {
    bench_segment(bencher, stack, "segment", 64, false, false);
}

#[divan::bench(args = STACKS)]
fn bulk(bencher: Bencher<'_, '_>, stack: &str) {
    bench_segment(bencher, stack, "bulk", 1460, false, false);
}

#[divan::bench(args = STACKS)]
fn ethernet(bencher: Bencher<'_, '_>, stack: &str) {
    bench_segment(bencher, stack, "ethernet", 64, true, false);
}

#[divan::bench(args = STACKS)]
fn udp(bencher: Bencher<'_, '_>, stack: &str) {
    bench_udp(bencher, stack, "udp", 64, false, false);
}

// --- Realistic TCP & UDP workloads ---

#[divan::bench(args = STACKS)]
fn tcp_stream_16k(bencher: Bencher<'_, '_>, stack: &str) {
    bench_stream(bencher, stack, "tcp_stream_16k", 16 * 1024, false, false);
}

#[divan::bench(args = STACKS)]
fn tcp_stream_64k(bencher: Bencher<'_, '_>, stack: &str) {
    bench_stream(bencher, stack, "tcp_stream_64k", 64 * 1024, false, false);
}

#[divan::bench(args = STACKS)]
fn eth_bulk_1460(bencher: Bencher<'_, '_>, stack: &str) {
    bench_stream(bencher, stack, "eth_bulk_1460", 1460, true, false);
}

#[divan::bench(args = STACKS)]
fn eth_stream_16k(bencher: Bencher<'_, '_>, stack: &str) {
    bench_stream(bencher, stack, "eth_stream_16k", 16 * 1024, true, false);
}

#[divan::bench(args = STACKS)]
fn tcp_rpc_pingpong(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_rpc_pingpong {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(false, false, true);
        bench.run(|| world.rpc_pingpong(128));
    } else {
        let mut world = direct::World::new(false, false, true);
        bench.run(|| world.rpc_pingpong(128));
    }
}

#[divan::bench(args = STACKS)]
fn tcp_lifecycle(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_lifecycle {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(false, false, false);
        bench.run(|| world.lifecycle(256));
    } else {
        let mut world = direct::World::new(false, false, false);
        bench.run(|| world.lifecycle(256));
    }
}

#[divan::bench(args = STACKS)]
fn udp_1400(bencher: Bencher<'_, '_>, stack: &str) {
    bench_udp(bencher, stack, "udp_1400", 1400, false, false);
}

#[divan::bench(args = STACKS)]
fn udp_eth_64(bencher: Bencher<'_, '_>, stack: &str) {
    bench_udp(bencher, stack, "udp_eth_64", 64, true, false);
}

#[divan::bench(args = STACKS)]
fn udp_burst_8(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("udp_burst_8 {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(false, false, false);
        bench.run(|| world.udp_burst(8, 256));
    } else {
        let mut world = direct::World::new(false, false, false);
        bench.run(|| world.udp_burst(8, 256));
    }
}

// --- IPv6 TCP & UDP ---

#[divan::bench(args = STACKS)]
fn ipv6_tcp_segment(bencher: Bencher<'_, '_>, stack: &str) {
    bench_segment(bencher, stack, "ipv6_tcp_segment", 64, false, true);
}

#[divan::bench(args = STACKS)]
fn ipv6_tcp_stream_16k(bencher: Bencher<'_, '_>, stack: &str) {
    bench_stream(
        bencher,
        stack,
        "ipv6_tcp_stream_16k",
        16 * 1024,
        false,
        true,
    );
}

#[divan::bench(args = STACKS)]
fn ipv6_udp_64(bencher: Bencher<'_, '_>, stack: &str) {
    bench_udp(bencher, stack, "ipv6_udp_64", 64, false, true);
}

#[divan::bench(args = STACKS)]
fn ipv6_udp_1400(bencher: Bencher<'_, '_>, stack: &str) {
    bench_udp(bencher, stack, "ipv6_udp_1400", 1400, false, true);
}
