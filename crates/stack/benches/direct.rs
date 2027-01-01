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

fn ones_complement(parts: &[&[u8]]) -> u16 {
    let mut sum: u32 = 0;
    for part in parts {
        for pair in part.chunks(2) {
            let hi = u32::from(pair[0]) << 8;
            let lo = if pair.len() > 1 {
                u32::from(pair[1])
            } else {
                0
            };
            sum += hi | lo;
        }
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn make_v4_udp_fragments(payload: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let src = [10u8, 0, 0, 1];
    let dst = [10u8, 0, 0, 2];
    let udp_len = 8 + payload.len();
    let mut udp = Vec::with_capacity(udp_len);
    udp.extend_from_slice(&5000u16.to_be_bytes());
    udp.extend_from_slice(&5001u16.to_be_bytes());
    udp.extend_from_slice(&(udp_len as u16).to_be_bytes());
    udp.extend_from_slice(&[0, 0]);
    udp.extend_from_slice(payload);
    let len_be = (udp_len as u16).to_be_bytes();
    let pseudo = [
        src[0], src[1], src[2], src[3], dst[0], dst[1], dst[2], dst[3], 0, 17, len_be[0], len_be[1],
    ];
    let csum = ones_complement(&[&pseudo, &udp]);
    let csum = if csum == 0 { 0xffff } else { csum };
    udp[6..8].copy_from_slice(&csum.to_be_bytes());

    let split = 1480usize;
    let build_frag = |flags_off: u16, body: &[u8]| -> Vec<u8> {
        let total = 20 + body.len();
        let mut pkt = Vec::with_capacity(total);
        pkt.extend_from_slice(&[
            0x45,
            0,
            (total >> 8) as u8,
            total as u8,
            0,
            1,
            (flags_off >> 8) as u8,
            flags_off as u8,
            64,
            17,
            0,
            0,
            src[0],
            src[1],
            src[2],
            src[3],
            dst[0],
            dst[1],
            dst[2],
            dst[3],
        ]);
        let hsum = ones_complement(&[&pkt[..20]]);
        pkt[10..12].copy_from_slice(&hsum.to_be_bytes());
        pkt.extend_from_slice(body);
        pkt
    };
    let frag1 = build_frag(0x2000, &udp[..split]);
    let frag2 = build_frag((split / 8) as u16, &udp[split..]);
    (frag1, frag2)
}

#[inline]
fn stamp_v4_id(pkt: &mut [u8], id: u16) {
    pkt[4] = (id >> 8) as u8;
    pkt[5] = id as u8;
    pkt[10] = 0;
    pkt[11] = 0;
    let sum = ones_complement(&[&pkt[..20]]);
    pkt[10] = (sum >> 8) as u8;
    pkt[11] = sum as u8;
}

mod direct {
    use std::collections::VecDeque;

    use fictionet_block::{Block, Boxed};
    use fictionet_core::Address;
    use fictionet_core::layer::{Chain, Layer, Pair, Places, Pulled, Rows, Takes};
    use fictionet_interface_datagrams::DfMode;
    use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest};
    use fictionet_interface_frames::Wire;
    use fictionet_interface_streams::tcp::{TcpName, TcpState};
    use fictionet_layer_ip::{
        ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
        Limits as IpLimits, Memory as IpMemory, Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_ROUTE4,
        NO_ROUTE6, QUEUE, ROUTES as IP_ROUTES, Route4, Route6, SLOTS, Slot,
    };
    use fictionet_layer_link::{
        Arenas as LinkArenas, Config as LinkConfig, Link, Medium as LinkMedium, OwnedLink,
    };
    use fictionet_layer_tcp::{
        Arenas as TcpArenas, Config as TcpConfig, Conn, Memory as TcpMemory, NO_RESET,
        Owed as TcpOwed, RESETS, Run, Tcp, runs_for,
    };
    use fictionet_layer_udp::{
        Arenas as UdpArenas, Config as UdpConfig, Entry, HostConfig as UdpHostConfig,
        Memory as UdpMemory, Meta, Queue as UdpQueue, Socket as UdpRow, Udp,
    };
    use std::alloc::Global;

    use crate::{make_v4_udp_fragments, pattern, stamp_v4_id};

    mod flow;
    mod flow_ends;
    use flow::{Flow, open_active, open_passive};

    /// A name of row `row` that names no connection: a host names its first
    /// OPEN generation 1.
    const fn unnamed(row: usize) -> TcpName {
        TcpName { row, generation: 0 }
    }

    const REASSEMBLY_DATA: usize = 3072;
    const TCP_BUF: usize = 65535;
    const UDP_META: usize = 16;
    const UDP_BYTES: usize = 16384;
    const MAX_TCP_FLOWS: usize = 4;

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
        type Routes4 = [Route4; IP_ROUTES];
        type Routes6 = [Route6; IP_ROUTES];
        type Slots = [Slot; SLOTS];
        type Reassembly = Vec<u8>;
        type Messages = [Message; QUEUE + SLOTS];
        type MessageBytes = Vec<u8>;
        type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
        type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
    }

    struct TcpFlowRows {
        rows: Vec<Conn<Vec<u8>, Vec<Run>>>,
    }
    impl Rows<Conn<Vec<u8>, Vec<Run>>> for TcpFlowRows {
        #[inline]
        fn count(&self) -> usize {
            self.rows.len()
        }
        #[inline]
        fn row(&self, at: usize) -> Option<&Conn<Vec<u8>, Vec<Run>>> {
            self.rows.get(at)
        }
        #[inline]
        fn row_mut(&mut self, at: usize) -> Option<&mut Conn<Vec<u8>, Vec<Run>>> {
            self.rows.get_mut(at)
        }
    }
    impl Places<Conn<Vec<u8>, Vec<Run>>> for TcpFlowRows {
        fn place(
            &mut self,
            _at: usize,
            row: Conn<Vec<u8>, Vec<Run>>,
        ) -> Result<(), Conn<Vec<u8>, Vec<Run>>> {
            Err(row)
        }
        fn take(&mut self, _at: usize) -> Option<Conn<Vec<u8>, Vec<Run>>> {
            None
        }
    }

    struct DirectTcp;
    impl TcpMemory for DirectTcp {
        type Buffer = Vec<u8>;
        type Runs = Vec<Run>;
        type Rows = TcpFlowRows;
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
        type Addresses = fictionet_layer_udp::Addresses;
        const BOOTSTRAP: fictionet_layer_udp::Bootstrap = fictionet_layer_udp::Bootstrap::Acquiring;
    }

    type Stack =
        Chain<Chain<Link<OwnedLink<Global>>, Ip<IpArena>>, Pair<Tcp<DirectTcp>, Udp<DirectUdp>>>;

    const fn v4_bits(last: u8) -> u32 {
        u32::from_be_bytes([10, 0, 0, last])
    }

    const fn v6_bits(last: u8) -> u128 {
        u128::from_be_bytes([0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, last])
    }

    #[allow(clippy::too_many_lines, reason = "benchmark stack fixture setup")]
    fn make_stack(ethernet: bool, last: u8, udp_port: u16, tcp_flows: usize) -> Stack {
        debug_assert!((1..=MAX_TCP_FLOWS).contains(&tcp_flows));
        let (medium, mac) = if ethernet {
            (LinkMedium::Ethernet, [2, 0, 0, 0, 0, last])
        } else {
            (LinkMedium::Ip, [0; 6])
        };
        let mut link = Link::new(
            &LinkConfig::DEFAULT,
            LinkArenas::on(
                Block::repeat(fictionet_layer_link::NO_NEIGHBOUR, 8, Global).unwrap(),
                Block::repeat(fictionet_layer_link::nd::NO_NEIGHBOUR6, 8, Global).unwrap(),
                Block::repeat(fictionet_layer_link::NOTHING_UP, 32, Global).unwrap(),
                Boxed::new(
                    [fictionet_layer_link::nd::NO_OWN; fictionet_layer_link::nd::ADDRESSES6],
                    Global,
                )
                .unwrap(),
                Boxed::new(
                    [fictionet_layer_link::nd::NO_DEST6; fictionet_layer_link::nd::DESTS6],
                    Global,
                )
                .unwrap(),
                Boxed::new(
                    [fictionet_layer_link::NOTHING_OWED; fictionet_layer_link::OWED],
                    Global,
                )
                .unwrap(),
            ),
            medium,
            mac,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([last; 32]),
                dad: fictionet_core::DadSource::new([last ^ 0x80; 32]),
            },
            fictionet_layer_link::MTU,
        )
        .expect("default link arenas");
        link.address4(fictionet_interface_packets::Address4Request::Install(
            v4_bits(last),
        ));

        let limits = IpLimits::new(REASSEMBLY_DATA);
        let need = fictionet_layer_ip::layout(&limits);
        let mut ip = Ip::new(
            IpConfig::new(1500),
            &limits,
            IpArenas {
                addresses4: [NO_CIDR4; IP_ADDRESSES],
                addresses6: [NO_CIDR6; IP_ADDRESSES],
                routes4: [NO_ROUTE4; IP_ROUTES],
                routes6: [NO_ROUTE6; IP_ROUTES],
                slots: [FREE; SLOTS],
                reassembly: vec![0; need.reassembly_bytes],
                messages: [NO_MESSAGE; QUEUE + SLOTS],
                message_bytes: vec![0; need.messages_bytes],
                path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; need.path_mtu_entries.0],
                path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; need.path_mtu_entries.1],
            },
        )
        .expect("ip arenas");
        assert!(ip.host.add4(Cidr4 {
            address: v4_bits(last),
            prefix: 24,
        }));
        ip.configured();
        // The IPv6 address as the stack's `configure` gives it: IP is told
        // the address, the link tests it (RFC 4862) and reports it assigned.
        ip.configure6(
            0,
            &[Cidr6 {
                address: v6_bits(last),
                prefix: 64,
            }],
            0,
        );
        link.request(
            0,
            fictionet_interface_packets::AddressRequest::Install {
                address: v6_bits(last),
                anycast: false,
                preferred_lifetime: None,
                valid_lifetime: None,
            },
        );

        let mut rows = Vec::with_capacity(tcp_flows);
        for _ in 0..tcp_flows {
            rows.push(Conn::closed(
                vec![0; TCP_BUF],
                vec![0; TCP_BUF],
                vec![Run::EMPTY; fictionet_layer_tcp::EARLY_RUNS],
                vec![Run::EMPTY; runs_for(TCP_BUF)],
            ));
        }
        let tcp_cfg = TcpConfig {
            connections: tcp_flows,
            resets: RESETS,
        };
        let mut key = [0u8; 32];
        key[0] = last;
        let tcp = Tcp::new(
            &tcp_cfg,
            TcpArenas {
                rows: TcpFlowRows { rows },
                owed: [NO_RESET; RESETS],
            },
            key,
        )
        .expect("tcp arenas");

        let urow = UdpRow {
            port: 0,
            waiting: 0,
            address: None,
            checked4: fictionet_layer_udp::SourceCheck::Unchecked,
            checked6: fictionet_layer_udp::SourceCheck::Unchecked,
            remote: None,
            bootstrap: fictionet_layer_udp::Bootstrap::Off,
            rx: UdpQueue::new(vec![Meta::EMPTY; UDP_META], vec![0; UDP_BYTES]),
            tx: UdpQueue::new(vec![Meta::EMPTY; UDP_META], vec![0; UDP_BYTES]),
        };
        let udp_cfg = UdpConfig { sockets: 1 };
        let udp_host = UdpHostConfig {
            source4: v4_bits(last),
            source6: v6_bits(last),
            ephemeral_key: [0; 32],
        };
        let mut udp: Udp<DirectUdp> = Udp::new(
            &udp_cfg,
            &udp_host,
            UdpArenas {
                rows: SingleUdpRow([urow]),
                addresses: fictionet_layer_udp::Addresses::NONE,
            },
        )
        .expect("udp arenas");
        assert!(matches!(
            udp.rows.0[0].bind(&BindRequest {
                address: None,
                port: udp_port,
                remote: None,
            }),
            BindOutcome::Bound(_)
        ));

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

    /// The connection `name` names on `stack`'s TCP host, at `now`.
    #[inline]
    const fn flow(stack: &mut Stack, name: TcpName, now: u64) -> Flow<'_, DirectTcp> {
        Flow::new(&mut stack.upper.first, name, now)
    }

    /// The state of the connection `name` names on `stack`; none in CLOSED.
    fn tcp_state(stack: &Stack, name: TcpName) -> Option<TcpState> {
        flow::state(&stack.upper.first, name)
    }

    #[inline]
    const fn udp_row_mut(stack: &mut Stack) -> &mut DirectUdpRow {
        &mut stack.upper.second.rows.0[0]
    }

    pub struct World {
        a: Stack,
        b: Stack,
        a_to_b: WireQueue,
        b_to_a: WireQueue,
        now: u64,
        port: u16,
        frag_id: u16,
        ipv6: bool,
        tcp_flows: usize,
        /// The connections of each host's rows.
        names_a: [TcpName; MAX_TCP_FLOWS],
        names_b: [TcpName; MAX_TCP_FLOWS],
        tx_buf: Vec<u8>,
        reply_buf: Vec<u8>,
        rx_buf: Vec<u8>,
        frag1: Vec<u8>,
        frag2: Vec<u8>,
    }

    impl World {
        #[allow(clippy::too_many_lines, reason = "benchmark world setup")]
        pub fn new(ethernet: bool, ipv6: bool, connect: bool) -> Self {
            Self::with_flows(ethernet, ipv6, connect, 1)
        }

        #[allow(clippy::too_many_lines, reason = "benchmark world setup")]
        pub fn with_flows(ethernet: bool, ipv6: bool, connect: bool, tcp_flows: usize) -> Self {
            let tx_buf = pattern(65536, 0x5a);
            let (frag1, frag2) = make_v4_udp_fragments(&tx_buf[..2400]);
            let mut world = Self {
                a: make_stack(ethernet, 1, 5000, tcp_flows),
                b: make_stack(ethernet, 2, 5001, tcp_flows),
                a_to_b: WireQueue::new(),
                b_to_a: WireQueue::new(),
                now: 0,
                port: 10000,
                frag_id: 1,
                ipv6,
                tcp_flows,
                names_a: core::array::from_fn(unnamed),
                names_b: core::array::from_fn(unnamed),
                tx_buf,
                reply_buf: pattern(256, 0xa5),
                rx_buf: vec![0; 65536],
                frag1,
                frag2,
            };
            world.assign_v6();
            if connect {
                world.connect_all(10000);
            }
            world
        }

        /// Runs both hosts until each link has found its IPv6 address
        /// unique and IP holds it.
        fn assign_v6(&mut self) {
            while !(self.a.lower.upper.host.holds6(v6_bits(1))
                && self.b.lower.upper.host.holds6(v6_bits(2)))
            {
                assert!(self.now < 10_000, "the IPv6 addresses were never assigned");
                self.now += 100;
                self.poll_until_quiet();
                for stack in [&mut self.a, &mut self.b] {
                    while !matches!(stack.pull(self.now), Pulled::Nothing) {}
                }
            }
        }

        fn connect_all(&mut self, base_local_port: u16) {
            for idx in 0..self.tcp_flows {
                let remote_port = 80 + idx as u16;
                let local_port = base_local_port + idx as u16;
                self.names_b[idx] =
                    open_passive(&mut self.b.upper.first, self.now, idx, remote_port);
                let (local, remote) = self.addrs();
                self.names_a[idx] = open_active(
                    &mut self.a.upper.first,
                    self.now,
                    idx,
                    (local, local_port),
                    (remote, remote_port),
                );
            }
            for _ in 0..8 {
                self.poll_until_quiet();
            }
            for idx in 0..self.tcp_flows {
                assert_eq!(
                    tcp_state(&self.a, self.names_a[idx]),
                    Some(TcpState::Established)
                );
                assert_eq!(
                    tcp_state(&self.b, self.names_b[idx]),
                    Some(TcpState::Established)
                );
            }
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
                flow(&mut self.a, self.names_a[0], self.now)
                    .send(&self.tx_buf[..len])
                    .unwrap(),
                len
            );
            let mut read = 0;
            loop {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                let got =
                    flow(&mut self.b, self.names_b[0], self.now).read(&mut self.rx_buf[read..]);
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
                    let mut c = flow(&mut self.a, self.names_a[0], self.now);
                    if c.room() > 0 {
                        sent += c.send(&self.tx_buf[sent..total]).unwrap();
                    }
                }
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                recv += flow(&mut self.b, self.names_b[0], self.now)
                    .read(&mut self.rx_buf[recv..total]);
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        /// Bidirectional RPC ping-pong with exact byte verification.
        pub fn rpc_pingpong(&mut self, len: usize) {
            self.now += 1;
            assert_eq!(
                flow(&mut self.a, self.names_a[0], self.now)
                    .send(&self.tx_buf[..len])
                    .unwrap(),
                len
            );
            let mut request_got = 0;
            while request_got < len {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                request_got += flow(&mut self.b, self.names_b[0], self.now)
                    .read(&mut self.rx_buf[request_got..len]);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
            assert_eq!(
                flow(&mut self.b, self.names_b[0], self.now)
                    .send(&self.reply_buf[..len])
                    .unwrap(),
                len
            );
            let mut reply_got = 0;
            while reply_got < len {
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                reply_got += flow(&mut self.a, self.names_a[0], self.now)
                    .read(&mut self.rx_buf[reply_got..len]);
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
            let _ = flow(&mut self.b, self.names_b[0], self.now).abort();
            let _ = flow(&mut self.a, self.names_a[0], self.now).abort();
            self.poll_until_quiet();

            self.names_b[0] = open_passive(&mut self.b.upper.first, self.now, 0, 80);
            let (local, remote) = self.addrs();
            self.names_a[0] = open_active(
                &mut self.a.upper.first,
                self.now,
                0,
                (local, port),
                (remote, 80),
            );
            while tcp_state(&self.a, self.names_a[0]) != Some(TcpState::Established)
                || tcp_state(&self.b, self.names_b[0]) != Some(TcpState::Established)
            {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
            }
            assert_eq!(
                flow(&mut self.a, self.names_a[0], self.now)
                    .send(&self.tx_buf[..len])
                    .unwrap(),
                len
            );
            let mut got = 0;
            while got < len {
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                got +=
                    flow(&mut self.b, self.names_b[0], self.now).read(&mut self.rx_buf[got..len]);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);

            let _ = flow(&mut self.a, self.names_a[0], self.now).close();
            self.poll_until_quiet();
            let _ = flow(&mut self.b, self.names_b[0], self.now).close();
            self.poll_until_quiet();
            assert_eq!(tcp_state(&self.b, self.names_b[0]), None);
            assert_eq!(
                tcp_state(&self.a, self.names_a[0]),
                Some(TcpState::TimeWait)
            );
        }

        const fn addrs(&self) -> (Address, Address) {
            if self.ipv6 {
                (Address::v6(v6_bits(1)), Address::v6(v6_bits(2)))
            } else {
                (Address::v4(v4_bits(1)), Address::v4(v4_bits(2)))
            }
        }

        /// Single UDP datagram of `len` bytes, verified byte-for-byte.
        pub fn udp_one(&mut self, len: usize) {
            self.now += 1;
            let (local, remote) = self.addrs();
            let entry = Entry::Outbound {
                source_port: 5000,
                tos: 0,
                hop_limit: None,
                df_mode: DfMode::Want,
                source: fictionet_layer_udp::SourceCheck::Unchecked,
                options: fictionet_interface_datagrams::Leading::NONE,
            };
            assert!(udp_row_mut(&mut self.a).tx.push(
                local,
                remote,
                5001,
                entry,
                &[],
                &self.tx_buf[..len]
            ));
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
            let (local, remote) = self.addrs();
            let entry = Entry::Outbound {
                source_port: 5000,
                tos: 0,
                hop_limit: None,
                df_mode: DfMode::Want,
                source: fictionet_layer_udp::SourceCheck::Unchecked,
                options: fictionet_interface_datagrams::Leading::NONE,
            };
            {
                let ua = udp_row_mut(&mut self.a);
                for i in 0..count {
                    let off = i * len;
                    assert!(ua.tx.push(
                        local,
                        remote,
                        5001,
                        entry,
                        &[],
                        &self.tx_buf[off..off + len]
                    ));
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

        /// Sustained stream with deterministic adjacent-packet reordering on
        /// the client-to-server wire queue (exercises early reassembly & SACK).
        pub fn stream_reordered(&mut self, total: usize) {
            self.now += 1;
            let mut sent = 0;
            let mut recv = 0;
            while recv < total {
                if sent < total {
                    let mut c = flow(&mut self.a, self.names_a[0], self.now);
                    if c.room() > 0 {
                        sent += c.send(&self.tx_buf[sent..total]).unwrap();
                    }
                }
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                let q = &mut self.a_to_b.queue;
                let pairs = q.len() / 2;
                for p in 0..pairs {
                    q.swap(2 * p, 2 * p + 1);
                }
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                recv += flow(&mut self.b, self.names_b[0], self.now)
                    .read(&mut self.rx_buf[recv..total]);
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        /// Sustained stream with deterministic single-packet loss mid-burst,
        /// exercising 3-dup-ACK fast retransmit & recovery.
        pub fn stream_loss_recovery(&mut self, total: usize) {
            self.now += 1;
            let mut sent = 0;
            let mut recv = 0;
            let mut dropped = false;
            while recv < total {
                if sent < total {
                    let mut c = flow(&mut self.a, self.names_a[0], self.now);
                    if c.room() > 0 {
                        sent += c.send(&self.tx_buf[sent..total]).unwrap();
                    }
                }
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                if !dropped
                    && self.a_to_b.queue.len() >= 2
                    && let Some(pkt) = self.a_to_b.queue.pop_front()
                {
                    self.a_to_b.spare.push(pkt);
                    dropped = true;
                }
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                recv += flow(&mut self.b, self.names_b[0], self.now)
                    .read(&mut self.rx_buf[recv..total]);
                if recv < total && self.a_to_b.queue.is_empty() && self.b_to_a.queue.is_empty() {
                    self.now += 50;
                }
            }
            assert!(dropped, "expected deterministic mid-burst drop");
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        /// Out-of-order IPv4 fragmentation & reassembly of a 2,400-byte UDP
        /// datagram across two RFC 791 fragments over a 1,500 B MTU.
        pub fn ipv4_frag_reasm(&mut self) {
            self.now += 1;
            let id = self.frag_id;
            self.frag_id = self.frag_id.wrapping_add(1).max(1);
            stamp_v4_id(&mut self.frag1, id);
            stamp_v4_id(&mut self.frag2, id);
            for src in [&self.frag2, &self.frag1] {
                let mut pkt = self.a_to_b.spare.pop().unwrap_or_default();
                pkt.clear();
                pkt.extend_from_slice(src);
                self.a_to_b.queue.push_back(pkt);
            }
            poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
            let ub = udp_row_mut(&mut self.b);
            let data = ub.rx.front_data();
            let n = data.len();
            self.rx_buf[..n].copy_from_slice(data);
            ub.rx.pop();
            assert_eq!(n, 2400);
            assert_eq!(&self.rx_buf[..2400], &self.tx_buf[..2400]);
        }

        /// Mixed 4-flow workload: 4 KiB TCP stream (flow 0), two bidirectional
        /// TCP RPC ping-pongs (flows 1 & 2), and a 4x 256 B UDP burst (flow 3).
        #[allow(
            clippy::too_many_lines,
            clippy::similar_names,
            reason = "mixed 4-flow benchmark"
        )]
        pub fn mixed_4flows(&mut self) {
            self.now += 1;
            let (local, remote) = self.addrs();
            let entry = Entry::Outbound {
                source_port: 5000,
                tos: 0,
                hop_limit: None,
                df_mode: DfMode::Want,
                source: fictionet_layer_udp::SourceCheck::Unchecked,
                options: fictionet_interface_datagrams::Leading::NONE,
            };
            {
                let ua = udp_row_mut(&mut self.a);
                for i in 0..4 {
                    let off = i * 256;
                    assert!(ua.tx.push(
                        local,
                        remote,
                        5001,
                        entry,
                        &[],
                        &self.tx_buf[off..off + 256]
                    ));
                }
            }
            let mut s0_sent = flow(&mut self.a, self.names_a[0], self.now)
                .send(&self.tx_buf[..4096])
                .unwrap();
            assert_eq!(
                flow(&mut self.a, self.names_a[1], self.now)
                    .send(&self.tx_buf[..128])
                    .unwrap(),
                128
            );
            assert_eq!(
                flow(&mut self.a, self.names_a[2], self.now)
                    .send(&self.tx_buf[..256])
                    .unwrap(),
                256
            );

            let mut s0_got = 0usize;
            let mut r1_req = 0usize;
            let mut r1_sent = false;
            let mut r1_rep = 0usize;
            let mut r2_req = 0usize;
            let mut r2_sent = false;
            let mut r2_rep = 0usize;
            let mut r1_buf = [0u8; 128];
            let mut r2_buf = [0u8; 256];

            while s0_got < 4096 || r1_rep < 128 || r2_rep < 256 {
                if s0_sent < 4096 {
                    let mut c = flow(&mut self.a, self.names_a[0], self.now);
                    if c.room() > 0 {
                        s0_sent += c.send(&self.tx_buf[s0_sent..4096]).unwrap();
                    }
                }
                poll_stack(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
                poll_stack(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
                s0_got += flow(&mut self.b, self.names_b[0], self.now)
                    .read(&mut self.rx_buf[s0_got..4096]);
                if r1_req < 128 {
                    r1_req +=
                        flow(&mut self.b, self.names_b[1], self.now).read(&mut r1_buf[r1_req..]);
                    if r1_req == 128 && !r1_sent {
                        assert_eq!(&r1_buf, &self.tx_buf[..128]);
                        assert_eq!(
                            flow(&mut self.b, self.names_b[1], self.now)
                                .send(&self.reply_buf[..128])
                                .unwrap(),
                            128
                        );
                        r1_sent = true;
                    }
                }
                if r2_req < 256 {
                    r2_req +=
                        flow(&mut self.b, self.names_b[2], self.now).read(&mut r2_buf[r2_req..]);
                    if r2_req == 256 && !r2_sent {
                        assert_eq!(&r2_buf, &self.tx_buf[..256]);
                        assert_eq!(
                            flow(&mut self.b, self.names_b[2], self.now)
                                .send(&self.reply_buf[..256])
                                .unwrap(),
                            256
                        );
                        r2_sent = true;
                    }
                }
                if r1_sent && r1_rep < 128 {
                    r1_rep +=
                        flow(&mut self.a, self.names_a[1], self.now).read(&mut r1_buf[r1_rep..]);
                }
                if r2_sent && r2_rep < 256 {
                    r2_rep +=
                        flow(&mut self.a, self.names_a[2], self.now).read(&mut r2_buf[r2_rep..]);
                }
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..4096], &self.tx_buf[..4096]);
            assert_eq!(&r1_buf, &self.reply_buf[..128]);
            assert_eq!(&r2_buf, &self.reply_buf[..256]);
            let ub = udp_row_mut(&mut self.b);
            for i in 0..4 {
                let off = i * 256;
                let data = ub.rx.front_data();
                let n = data.len();
                self.rx_buf[..n].copy_from_slice(data);
                ub.rx.pop();
                assert_eq!(n, 256);
                assert_eq!(&self.rx_buf[..256], &self.tx_buf[off..off + 256]);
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

    use crate::{make_v4_udp_fragments, pattern, stamp_v4_id};

    /// smoltcp's timestamp value. Its generator is a plain `fn() -> u32`,
    /// which can carry no clock, and smoltcp reads the values only to echo
    /// them (its round-trip estimate times segments by its own `Instant`),
    /// so a fixed value sends the same segments as a moving one but for the
    /// option's octets.
    const fn smol_ts_now() -> u32 {
        1
    }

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
        clients: Vec<SocketHandle>,
        servers: Vec<SocketHandle>,
        ua: SocketHandle,
        ub: SocketHandle,
        now: i64,
        port: u16,
        frag_id: u16,
        ipv6: bool,
        tx_buf: Vec<u8>,
        reply_buf: Vec<u8>,
        rx_buf: Vec<u8>,
        frag1: Vec<u8>,
        frag2: Vec<u8>,
    }

    impl World {
        #[allow(clippy::too_many_lines, reason = "benchmark world setup")]
        pub fn new(ethernet: bool, ipv6: bool, connect: bool) -> Self {
            Self::with_options(ethernet, ipv6, connect, 1, false)
        }

        #[allow(
            clippy::too_many_lines,
            clippy::fn_params_excessive_bools,
            reason = "benchmark world setup"
        )]
        pub fn with_options(
            ethernet: bool,
            ipv6: bool,
            connect: bool,
            tcp_flows: usize,
            matched_ts_reno: bool,
        ) -> Self {
            let medium = if ethernet {
                Medium::Ethernet
            } else {
                Medium::Ip
            };
            let (mut da, mut db) = pipes(medium);
            let a = iface(&mut da, 1);
            let b = iface(&mut db, 2);
            let mut sa = SocketSet::new(Vec::with_capacity(tcp_flows + 1));
            let mut sb = SocketSet::new(Vec::with_capacity(tcp_flows + 1));

            let mut clients = Vec::with_capacity(tcp_flows);
            let mut servers = Vec::with_capacity(tcp_flows);
            for idx in 0..tcp_flows {
                let mut srv = tcp::Socket::new(
                    tcp::SocketBuffer::new(vec![0; 65535]),
                    tcp::SocketBuffer::new(vec![0; 65535]),
                );
                srv.set_ack_delay(None);
                if matched_ts_reno {
                    srv.set_congestion_control(tcp::CongestionControl::Reno);
                    srv.set_tsval_generator(Some(smol_ts_now));
                }
                if connect {
                    srv.listen(80 + idx as u16).unwrap();
                }
                servers.push(sb.add(srv));

                let mut cli = tcp::Socket::new(
                    tcp::SocketBuffer::new(vec![0; 65535]),
                    tcp::SocketBuffer::new(vec![0; 65535]),
                );
                cli.set_ack_delay(None);
                if matched_ts_reno {
                    cli.set_congestion_control(tcp::CongestionControl::Reno);
                    cli.set_tsval_generator(Some(smol_ts_now));
                }
                clients.push(sa.add(cli));
            }
            let client = clients[0];
            let server = servers[0];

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

            let tx_buf = pattern(65536, 0x5a);
            let (frag1, frag2) = make_v4_udp_fragments(&tx_buf[..2400]);

            let mut world = Self {
                a,
                b,
                da,
                db,
                sa,
                sb,
                client,
                server,
                clients,
                servers,
                ua,
                ub,
                now: 0,
                port: 10000,
                frag_id: 1,
                ipv6,
                tx_buf,
                reply_buf: pattern(256, 0xa5),
                rx_buf: vec![0; 65536],
                frag1,
                frag2,
            };
            if connect {
                let dst = world.peer_ip();
                for idx in 0..tcp_flows {
                    world
                        .sa
                        .get_mut::<tcp::Socket<'_>>(world.clients[idx])
                        .connect(
                            world.a.context(),
                            (dst, 80 + idx as u16),
                            10000 + idx as u16,
                        )
                        .unwrap();
                }
                for _ in 0..8 {
                    world.poll_until_quiet();
                }
                for idx in 0..tcp_flows {
                    assert!(
                        world
                            .sa
                            .get::<tcp::Socket<'_>>(world.clients[idx])
                            .may_send(),
                        "connected"
                    );
                }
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

        pub fn stream_reordered(&mut self, total: usize) {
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
                {
                    let mut link = self.db.rx.borrow_mut();
                    let pairs = link.queue.len() / 2;
                    for p in 0..pairs {
                        link.queue.swap(2 * p, 2 * p + 1);
                    }
                }
                self.b.poll(now, &mut self.db, &mut self.sb);
                let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                while s.can_recv() {
                    recv += s.recv_slice(&mut self.rx_buf[recv..total]).unwrap();
                }
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        pub fn stream_loss_recovery(&mut self, total: usize) {
            self.now += 1;
            let mut sent = 0;
            let mut recv = 0;
            let mut dropped = false;
            while recv < total {
                let now = Instant::from_millis(self.now);
                if sent < total {
                    let c = self.sa.get_mut::<tcp::Socket<'_>>(self.client);
                    if c.can_send() {
                        sent += c.send_slice(&self.tx_buf[sent..total]).unwrap();
                    }
                }
                self.a.poll(now, &mut self.da, &mut self.sa);
                if !dropped {
                    let mut link = self.db.rx.borrow_mut();
                    if link.queue.len() >= 2
                        && let Some(pkt) = link.queue.pop_front()
                    {
                        link.spare.push(pkt);
                        dropped = true;
                    }
                }
                self.b.poll(now, &mut self.db, &mut self.sb);
                let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                while s.can_recv() {
                    recv += s.recv_slice(&mut self.rx_buf[recv..total]).unwrap();
                }
                if recv < total
                    && self.da.rx.borrow().queue.is_empty()
                    && self.db.rx.borrow().queue.is_empty()
                {
                    self.now += 50;
                }
            }
            assert!(dropped, "expected deterministic mid-burst drop");
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        pub fn ipv4_frag_reasm(&mut self) {
            self.now += 1;
            let id = self.frag_id;
            self.frag_id = self.frag_id.wrapping_add(1).max(1);
            stamp_v4_id(&mut self.frag1, id);
            stamp_v4_id(&mut self.frag2, id);
            {
                let mut link = self.db.rx.borrow_mut();
                for src in [&self.frag2, &self.frag1] {
                    let mut pkt = link.spare.pop().unwrap_or_default();
                    pkt.clear();
                    pkt.extend_from_slice(src);
                    link.queue.push_back(pkt);
                }
            }
            let now = Instant::from_millis(self.now);
            self.b.poll(now, &mut self.db, &mut self.sb);
            let (n, _) = self
                .sb
                .get_mut::<udp::Socket<'_>>(self.ub)
                .recv_slice(&mut self.rx_buf[..2400])
                .unwrap();
            assert_eq!(n, 2400);
            assert_eq!(&self.rx_buf[..2400], &self.tx_buf[..2400]);
        }

        #[allow(
            clippy::too_many_lines,
            clippy::similar_names,
            reason = "mixed 4-flow benchmark"
        )]
        pub fn mixed_4flows(&mut self) {
            self.now += 1;
            let now = Instant::from_millis(self.now);
            let to = (self.peer_ip(), 5001);
            {
                let ua = self.sa.get_mut::<udp::Socket<'_>>(self.ua);
                for i in 0..4 {
                    let off = i * 256;
                    ua.send_slice(&self.tx_buf[off..off + 256], to).unwrap();
                }
            }
            let mut s0_sent = self
                .sa
                .get_mut::<tcp::Socket<'_>>(self.clients[0])
                .send_slice(&self.tx_buf[..4096])
                .unwrap();
            assert_eq!(
                self.sa
                    .get_mut::<tcp::Socket<'_>>(self.clients[1])
                    .send_slice(&self.tx_buf[..128])
                    .unwrap(),
                128
            );
            assert_eq!(
                self.sa
                    .get_mut::<tcp::Socket<'_>>(self.clients[2])
                    .send_slice(&self.tx_buf[..256])
                    .unwrap(),
                256
            );

            let mut s0_got = 0usize;
            let mut r1_req = 0usize;
            let mut r1_sent = false;
            let mut r1_rep = 0usize;
            let mut r2_req = 0usize;
            let mut r2_sent = false;
            let mut r2_rep = 0usize;
            let mut r1_buf = [0u8; 128];
            let mut r2_buf = [0u8; 256];

            while s0_got < 4096 || r1_rep < 128 || r2_rep < 256 {
                if s0_sent < 4096 {
                    let c = self.sa.get_mut::<tcp::Socket<'_>>(self.clients[0]);
                    if c.can_send() {
                        s0_sent += c.send_slice(&self.tx_buf[s0_sent..4096]).unwrap();
                    }
                }
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                {
                    let s0 = self.sb.get_mut::<tcp::Socket<'_>>(self.servers[0]);
                    while s0.can_recv() {
                        s0_got += s0.recv_slice(&mut self.rx_buf[s0_got..4096]).unwrap();
                    }
                }
                if r1_req < 128 {
                    let s1 = self.sb.get_mut::<tcp::Socket<'_>>(self.servers[1]);
                    while s1.can_recv() {
                        r1_req += s1.recv_slice(&mut r1_buf[r1_req..]).unwrap();
                    }
                    if r1_req == 128 && !r1_sent {
                        assert_eq!(&r1_buf, &self.tx_buf[..128]);
                        assert_eq!(s1.send_slice(&self.reply_buf[..128]).unwrap(), 128);
                        r1_sent = true;
                    }
                }
                if r2_req < 256 {
                    let s2 = self.sb.get_mut::<tcp::Socket<'_>>(self.servers[2]);
                    while s2.can_recv() {
                        r2_req += s2.recv_slice(&mut r2_buf[r2_req..]).unwrap();
                    }
                    if r2_req == 256 && !r2_sent {
                        assert_eq!(&r2_buf, &self.tx_buf[..256]);
                        assert_eq!(s2.send_slice(&self.reply_buf[..256]).unwrap(), 256);
                        r2_sent = true;
                    }
                }
                if r1_sent && r1_rep < 128 {
                    let c1 = self.sa.get_mut::<tcp::Socket<'_>>(self.clients[1]);
                    while c1.can_recv() {
                        r1_rep += c1.recv_slice(&mut r1_buf[r1_rep..]).unwrap();
                    }
                }
                if r2_sent && r2_rep < 256 {
                    let c2 = self.sa.get_mut::<tcp::Socket<'_>>(self.clients[2]);
                    while c2.can_recv() {
                        r2_rep += c2.recv_slice(&mut r2_buf[r2_rep..]).unwrap();
                    }
                }
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..4096], &self.tx_buf[..4096]);
            assert_eq!(&r1_buf, &self.reply_buf[..128]);
            assert_eq!(&r2_buf, &self.reply_buf[..256]);
            let ub = self.sb.get_mut::<udp::Socket<'_>>(self.ub);
            for i in 0..4 {
                let off = i * 256;
                let (n, _) = ub.recv_slice(&mut self.rx_buf[..256]).unwrap();
                assert_eq!(n, 256);
                assert_eq!(&self.rx_buf[..256], &self.tx_buf[off..off + 256]);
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

// --- Feature-matched smoltcp (Timestamps + Reno) vs direct Fictionet ---

#[divan::bench(args = STACKS)]
fn segment_matched_ts_reno(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("segment_matched_ts_reno {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::with_options(false, false, true, 1, true);
        bench.run(|| assert_eq!(world.segment(64), 64));
    } else {
        let mut world = direct::World::new(false, false, true);
        bench.run(|| assert_eq!(world.segment(64), 64));
    }
}

#[divan::bench(args = STACKS)]
fn bulk_matched_ts_reno(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("bulk_matched_ts_reno {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::with_options(false, false, true, 1, true);
        bench.run(|| assert_eq!(world.segment(1460), 1460));
    } else {
        let mut world = direct::World::new(false, false, true);
        bench.run(|| assert_eq!(world.segment(1460), 1460));
    }
}

#[divan::bench(args = STACKS)]
fn tcp_stream_16k_matched(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_stream_16k_matched {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::with_options(false, false, true, 1, true);
        bench.run(|| world.stream(16 * 1024));
    } else {
        let mut world = direct::World::new(false, false, true);
        bench.run(|| world.stream(16 * 1024));
    }
}

// --- Reordering / SACK, packet loss / recovery, IPv4 fragmentation, mixed multi-flow ---

#[divan::bench(args = STACKS)]
fn tcp_reorder_16k(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_reorder_16k {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::with_options(false, false, true, 1, true);
        bench.run(|| world.stream_reordered(16 * 1024));
    } else {
        let mut world = direct::World::new(false, false, true);
        bench.run(|| world.stream_reordered(16 * 1024));
    }
}

#[divan::bench(args = STACKS)]
fn tcp_loss_recovery_16k(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_loss_recovery_16k {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::with_options(false, false, true, 1, true);
        // Open cwnd past 4 segments before steady-state measurement so every call hits fast recovery.
        world.stream(16 * 1024);
        bench.run(|| world.stream_loss_recovery(16 * 1024));
    } else {
        let mut world = direct::World::new(false, false, true);
        world.stream(16 * 1024);
        bench.run(|| world.stream_loss_recovery(16 * 1024));
    }
}

#[divan::bench(args = STACKS)]
fn ipv4_frag_reasm_2400(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("ipv4_frag_reasm_2400 {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(false, false, false);
        bench.run(|| world.ipv4_frag_reasm());
    } else {
        let mut world = direct::World::new(false, false, false);
        bench.run(|| world.ipv4_frag_reasm());
    }
}

#[divan::bench(args = STACKS)]
fn mixed_4flows(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("mixed_4flows {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::with_options(false, false, true, 3, false);
        bench.run(|| world.mixed_4flows());
    } else {
        let mut world = direct::World::with_flows(false, false, true, 3);
        bench.run(|| world.mixed_4flows());
    }
}
