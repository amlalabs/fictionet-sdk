//! The fused paths decide as `Link::header` decides.
//!
//! Each test drives the fused entrances `net` calls and compares what they
//! do with the answer `Layer::header` gives for the same request.

extern crate std;

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Sending};
use fictionet_interface_datagrams::DfMode;
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest, SendRequest, ToUdp};
use fictionet_interface_packets::Frame;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6};
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, EARLY_RUNS, Memory as TcpMemory, NO_RESET,
    Owed as TcpOwed, RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpMemory, Meta, Queue, Socket, SourceCheck, Udp, layout,
};
use std::{vec, vec::Vec};

use crate::{
    IFACE_MAX_ADDR_COUNT, IpAbove, IpRefusal, Routing, Stack, TcpEthStep, UdpEthStep, Upper,
};

struct Streams;
impl TcpMemory for Streams {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = [TcpOwed; RESETS];
}

type UdpRow = Socket<Vec<Meta>, Vec<u8>>;
struct Datagrams;
impl UdpMemory for Datagrams {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<UdpRow>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

const BUF: usize = 8192;
const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const ME4: u32 = 0x0a00_0001;
const YOU4: u32 = 0x0a00_0002;
const ME6: u128 = 0xfd00_0000_0000_0000_0000_0000_0000_0001;
const YOU6: u128 = 0xfd00_0000_0000_0000_0000_0000_0000_0002;
const PORT: u16 = 5000;

fn sources() -> fictionet_layer_link::Sources {
    fictionet_layer_link::Sources {
        nd: fictionet_core::NdSource::new([1; 32]),
        dad: fictionet_core::DadSource::new([2; 32]),
    }
}

/// A stack on `medium` holding `10.0.0.1/24` and, when `v6`, `fd00::1/64`,
/// with no route besides the prefixes.
fn stack(medium: LinkMedium, v6: bool) -> Stack {
    let mut stack = <Stack>::new(
        medium,
        MAC,
        1500,
        sources(),
        fictionet_core::Ipv4IdKey::new([3; 32]),
        0,
    )
    .unwrap();
    let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    addrs4[0] = Cidr4 {
        address: ME4,
        prefix: 24,
    };
    let mut addrs6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
    addrs6[0] = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    assert!(stack.configure(&addrs4, 1, &addrs6, usize::from(v6), &Routing::NONE));
    let _ = stack.poll_maintenance_now(&mut Count::default());
    stack
}

/// Runs the stack's link alone from `from` to `to` milliseconds, every
/// 100 ms: gives IP what the link reports (the pull), then writes every
/// frame the link and IP owe.
fn run_link(stack: &mut Stack, from: u64, to: u64) {
    let mut t = from;
    while t <= to {
        stack.advance_clock(t);
        let _ = stack.poll_maintenance_now(&mut Count::default());
        while let Some(step) = stack.prepare_lower() {
            let mut buf = [0u8; 256];
            stack.emit_lower(&step, &mut buf[..step.frame_len()]);
        }
        t += 100;
    }
}

/// An Ethernet stack whose IPv6 address `fd00::1` passed Duplicate Address
/// Detection, at 3 s.
fn ethernet_v6() -> Stack {
    let mut stack = stack(LinkMedium::Ethernet, true);
    run_link(&mut stack, 0, 3000);
    assert!(stack.ip.host.holds6(ME6), "DAD ends with fd00::1 assigned");
    stack
}

fn tcp() -> Tcp<Streams> {
    let conn = Conn::closed(
        vec![0; BUF],
        vec![0; BUF],
        vec![Run::EMPTY; EARLY_RUNS],
        vec![Run::EMPTY; runs_for(BUF)],
    );
    let config = TcpConfig {
        connections: 1,
        receive_bytes: BUF,
        send_bytes: BUF,
        runs: runs_for(BUF),
        early_runs: EARLY_RUNS,
        resets: RESETS,
    };
    Tcp::new(
        &config,
        TcpArenas {
            rows: vec![conn],
            owed: [NO_RESET; RESETS],
        },
        [7; 32],
    )
    .unwrap()
}

/// A TCP host with an active open from `local` to `remote`, port 80.
fn tcp_opening(now: u64, local: Address, remote: Address) -> Tcp<Streams> {
    let mut tcp = tcp();
    let answer = tcp.host_call(
        now,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: local,
            local_port: 40000,
            remote_address: remote,
            remote_port: 80,
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Named(_)));
    tcp
}

/// A UDP layer with one socket bound to `PORT`, sending from `10.0.0.1` or
/// `fd00::1`.
fn udp(stack: &Stack) -> Udp<Datagrams> {
    let config = UdpConfig {
        sockets: 1,
        entries: 4,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let need = layout(&config);
    let row = Socket {
        port: 0,
        deferred: false,
        wait_v6: fictionet_layer_udp::WaitV6::None,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
        tx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
    };
    let _ = stack;
    let host = HostConfig {
        source4: ME4,
        source6: ME6,
        size4_max: 1500 - fictionet_layer_ip::HEADER4,
        size6_max: 1500 - fictionet_layer_ip::HEADER6,
        ephemeral_key: [0; 32],
    };
    let mut udp: Udp<Datagrams> = Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: Addresses::NONE,
        },
    )
    .unwrap();
    assert!(matches!(
        udp.rows[0].bind(&BindRequest {
            address: None,
            port: PORT,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    udp
}

/// Queues one datagram of `len` octets from `source` to `destination`.
fn udp_send(udp: &mut Udp<Datagrams>, now: u64, source: Address, destination: Address, len: usize) {
    let data = vec![0x5a; len];
    let mut scratch = [0u8; 16];
    let answer = udp.call(
        now,
        ToUdp::Send(SendRequest {
            src_port: PORT,
            source: Some(source),
            destination,
            dst_port: 4000,
            data: &data,
            options: &[],
            ttl: None,
            tos: None,
            dont_fragment: false,
            checksum_off: false,
        }),
        &mut scratch,
    );
    assert!(answer.is_some());
    assert!(udp.rows[0].tx.len == 1, "the datagram is queued");
}

/// Fills the stack's Neighbor Cache with `hop` Stale at the link address
/// `link` and every other place active (Delay): one more active entry
/// fills the cache.
fn stale_with_cache_one_short(stack: &mut Stack, hop: u128, link: [u8; 6]) {
    let now = stack.last_now();
    let cache = stack.link.nd.cache.as_mut();
    let len = cache.len();
    assert!(len >= 2);
    let mut at = 0;
    while at < len {
        let mut n = fictionet_layer_link::nd::NO_NEIGHBOUR6;
        n.since = now;
        if at == 0 {
            n.address = hop;
            n.entry.link = link;
            n.entry.reach = fictionet_layer_link::nd::Reach::Stale;
        } else {
            n.address = 0xfd00_0000_0000_0000_0000_0000_0001_0000 + at as u128;
            n.entry.link = [2, 0, 0, 0, 1, at as u8];
            n.entry.reach = fictionet_layer_link::nd::Reach::Delay;
        }
        cache[at] = n;
        at += 1;
    }
    assert_eq!(stack.link.nd.active_count() + 1, len);
}

fn frame_to(hop: Address, bytes: u32) -> Frame<u32> {
    Frame {
        next_hop: hop,
        bytes,
        tos: 0,
    }
}

/// A TCP active open to an
/// on-link IPv4 neighbour that answers no ARP. Once resolution has
/// failed, `Link::header` refuses the SYN (`Never(LocalNetwork)`, RFC 1122
/// 2.3.2.1 and 4.2.3.9), so the fused path must hand TCP the refusal, not
/// ask the link again and defer the segment.
#[test]
fn tcp_syn_to_a_failed_neighbour_is_refused() {
    let mut stack = stack(LinkMedium::Ethernet, false);
    let hop = Address::v4(YOU4);
    let mut tcp = tcp_opening(0, Address::v4(ME4), hop);
    let request = frame_to(hop, 60);
    let mut never_drain = 0;
    let mut never_seen = 0;
    let mut t = 0u64;
    while t <= 120_000 {
        let _ = stack.advance_clock(t);
        let _ = stack.poll_maintenance_now(&mut Count::default());
        let mut rounds = 0;
        while rounds < 16 {
            rounds += 1;
            while let Some(step) = stack.prepare_lower() {
                let mut buf = [0u8; 256];
                stack.emit_lower(&step, &mut buf[..step.frame_len()]);
            }
            let never = matches!(Layer::header(&mut stack.link, &request), Sending::Never(_));
            let step = stack.prepare_tcp_eth(&mut tcp);
            if never {
                never_seen += 1;
            }
            if never && matches!(step, TcpEthStep::Retry) && stack.has_link_owed() {
                never_drain += 1;
            }
            if !matches!(step, TcpEthStep::Retry) {
                break;
            }
        }
        t += 100;
    }
    assert!(never_seen > 0, "resolution fails within the run");
    assert_eq!(never_drain, 0, "polls deferring a refused SYN");
}

/// Row 2, UDP: a datagram to an IPv6 neighbour whose entry is Stale while
/// the Neighbor Cache is one active entry short of full. `Link::header`
/// answers `Later` (sending would start NUD and fill the last active
/// place, RFC 4861 7.3.3); the fused path must not emit it.
#[test]
fn stale_neighbour_with_a_full_cache_is_deferred_udp() {
    let mut stack = ethernet_v6();
    stale_with_cache_one_short(&mut stack, YOU6, [2, 0, 0, 0, 0, 2]);
    let hop = Address::v6(YOU6);
    assert!(matches!(
        Layer::header(&mut stack.link, &frame_to(hop, 100)),
        Sending::Later
    ));
    let mut udp = udp(&stack);
    let now = stack.last_now();
    udp_send(&mut udp, now, Address::v6(ME6), hop, 52);
    let step = stack.prepare_udp_eth(&mut udp);
    assert!(
        !matches!(step, UdpEthStep::Emit(_)),
        "the fused path emits what the link answers Later for: {step:?}"
    );
}

/// Row 2, TCP: the same for a SYN.
#[test]
fn stale_neighbour_with_a_full_cache_is_deferred_tcp() {
    let mut stack = ethernet_v6();
    stale_with_cache_one_short(&mut stack, YOU6, [2, 0, 0, 0, 0, 2]);
    let hop = Address::v6(YOU6);
    assert!(matches!(
        Layer::header(&mut stack.link, &frame_to(hop, 100)),
        Sending::Later
    ));
    let now = stack.last_now();
    let mut tcp = tcp_opening(now, Address::v6(ME6), hop);
    let step = stack.prepare_tcp_eth(&mut tcp);
    assert!(
        !matches!(step, TcpEthStep::Emit(_)),
        "the fused path emits what the link answers Later for: {step:?}"
    );
}

/// Row 3, at the function level: IP holds an IPv6 address the link has
/// neither assigned nor is testing, so Neighbor Discovery has no source
/// to solicit from. `Link::header` refuses (`Never(LocalNetwork)`); the
/// fused path must hand UDP the refusal.
#[test]
fn ipv6_hop_with_no_link_source_is_refused() {
    let mut stack = stack(LinkMedium::Ethernet, false);
    assert!(stack.ip.host.add6(Cidr6 {
        address: ME6,
        prefix: 64,
    }));
    stack.ip.configured();
    assert_eq!(stack.link.nd.assigned_source(), 0);
    assert!(!stack.link.nd.has_tentative());
    let hop = Address::v6(YOU6);
    assert!(matches!(
        Layer::header(&mut stack.link, &frame_to(hop, 100)),
        Sending::Never(_)
    ));
    let mut udp = udp(&stack);
    udp_send(&mut udp, 0, Address::v6(ME6), hop, 52);
    let step = stack.prepare_udp_eth(&mut udp);
    assert!(
        matches!(step, UdpEthStep::Retry),
        "the fused path must refuse the datagram: {step:?}"
    );
    assert_eq!(udp.rows[0].tx.len, 0, "the datagram is dropped");
}

/// Row 4, at the function level: IP's next hop is the loopback address
/// `::1` (a default router IP was given as `::1`). RFC 4291 2.5.3: never
/// sent on a link; `Link::header` refuses it whatever the cache holds.
#[test]
fn ipv6_loopback_hop_is_refused() {
    let mut stack = ethernet_v6();
    let now = stack.last_now();
    let six = *stack.ip.host.configured6();
    stack.ip.configure6(now, &six.addresses[..six.len], 1);
    let destination = Address::v6(0x2001_0db8_0000_0000_0000_0000_0000_0005);
    let mut udp = udp(&stack);
    let now = stack.last_now();
    udp_send(&mut udp, now, Address::v6(ME6), destination, 52);
    let step = stack.prepare_udp_eth(&mut udp);
    assert!(
        matches!(step, UdpEthStep::Retry),
        "the fused path must refuse a datagram to the loopback hop: {step:?}"
    );
    assert!(
        stack.link.nd.entry(1).is_none(),
        "no Neighbor Cache entry for ::1"
    );
}

/// Row 5: on a bare IP link the fused paths take no link decision, so a
/// datagram over the link MTU must be ruled out by IP itself. IP's MTU is
/// the link's for both families (the link learns no other on a bare IP
/// link, which takes no Router Advertisement), and IP refuses a longer
/// datagram (`Never(TooLarge)`) before the link is asked. The proofs state
/// this as the stack's own fact (`Own.ip_fits_link`), not as a native
/// guard.
#[test]
fn ip_medium_datagrams_over_the_link_mtu_are_refused_by_ip() {
    let stack = stack(LinkMedium::Ip, true);
    assert!(stack.ip.host.holds6(ME6));
    let mtu = u32::try_from(stack.ip.mtu()).unwrap();
    for (source, destination, header) in [
        (Address::v4(ME4), Address::v4(YOU4), 20),
        (Address::v6(ME6), Address::v6(YOU6), 40),
    ] {
        assert_eq!(stack.link.mtu_for(&destination), mtu);
        let send = |payload: u32| fictionet_layer_ip::Send {
            source,
            destination,
            protocol: 17,
            tos: 0,
            hop_limit: None,
            df_mode: DfMode::Dont,
            options: (),
            payload,
            receiver_limit: None,
            initializing: false,
        };
        match stack.ip.host.header_for(&send(mtu - header)) {
            Sending::Now(h) => {
                assert_eq!(h.requested.bytes, mtu);
                assert!(stack.link.fits_mtu(&h.requested));
            }
            other => panic!("IP refused a datagram of the MTU: {other:?}"),
        }
        assert!(matches!(
            stack.ip.host.header_for(&send(mtu - header + 1)),
            Sending::Never(fictionet_interface_datagrams::SendRefusal::TooLarge(_))
        ));
    }
}

/// Counts what IP hands up and the link's notices that a frame came.
#[derive(Debug, Default, PartialEq, Eq)]
struct Count {
    up: usize,
    resolved: usize,
}
impl Upper for Count {
    fn arrive<'a>(&mut self, _now: u64, _above: IpAbove<'a>) -> Option<IpRefusal<'a>> {
        self.up += 1;
        None
    }
    fn unblocked(&mut self) {
        self.resolved += 1;
    }
}

/// Row 6: a unicast IPv4 frame to our address shorter than the 60-octet
/// Ethernet minimum and not a complete short frame. `ethernet::decode`
/// refuses it (IEEE 802.3 4.2.4.2.2), so it goes where `deliver_frame`
/// sends it: to the link, which drops it, never to IP. IP's clock does
/// not move, nothing is handed up, and the stack ends as `deliver_frame`
/// leaves it.
#[test]
fn runt_ethernet_frame_does_not_reach_ip() {
    let mut frame = [0u8; 30];
    frame[0..6].copy_from_slice(&MAC);
    frame[6..12].copy_from_slice(&[2, 0, 0, 0, 0, 2]);
    frame[12] = 0x08;
    frame[13] = 0x00;
    frame[14] = 0x45;
    frame[17] = 16;
    frame[23] = 17;
    frame[26..30].copy_from_slice(&YOU4.to_be_bytes());
    let mut fast = stack(LinkMedium::Ethernet, false);
    let mut slow = stack(LinkMedium::Ethernet, false);
    fast.advance_clock(5000);
    slow.advance_clock(5000);
    let ip_now = fast.ip.host.now;
    let mut fast_upper = Count::default();
    let mut slow_upper = Count::default();
    fast.deliver_frame_eth(&mut fast_upper, &frame);
    slow.deliver_frame(&mut slow_upper, &frame);
    assert_eq!(fast_upper.up, 0);
    assert_eq!(fast.ip.host.now, ip_now, "IP read the runt frame");
    assert_eq!(fast_upper, slow_upper, "the link never saw the runt frame");
    assert_eq!(
        fast.link.now, slow.link.now,
        "the link never saw the runt frame"
    );
}
