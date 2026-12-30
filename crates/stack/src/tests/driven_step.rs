//! Native checks of what single calls on the stack keep: the clock,
//! maintenance, and the link's and IP's own prepare and emit. They check
//! facts that no layer's own theorem gives:
//!
//! * `clock_without_the_link_leaves_the_link_behind`: on Ethernet,
//!   `advance_clock` alone leaves the link's clock behind the stack's; the
//!   link's clock moves at the link's next call (`prepare_lower`), as in
//!   core's join.
//! * `maintenance_runs_configure6_when_nd_moved`: `poll_maintenance_now`
//!   pulls the link's records, so a Router Advertisement delivered changes
//!   IP's default router through the link's parameters record, and the
//!   stack copies IP's configuration again (a change of IP's host).
//! * `the_link_frame_survives_the_pulls_before_its_emit`: a twin stack
//!   emits right after the link's `prepare`; both write the same octets,
//!   and the link's `prepare` asks no padding (`least <= len`). No pull
//!   comes between a planned frame and its emit.
//! * in both link-twin runs, IP answers `Done` to every notice the link
//!   pulls up (`notices_done`, as `drain_link_up` gives them to IP), the
//!   link pulls up only notices, and every header the link's `prepare`
//!   answers has `least == 0`.
//! * `the_path_mtu_clock_moves_only_ips_clock`: the egress's first lower
//!   step (`prepare_lower`, as IP's `prepare` in core's join) moves IP's
//!   clock only once a path MTU is learned, to the call's time, and the
//!   learned estimate ages by that clock (`IpLayerDriven.ip_tick_keeps`:
//!   one silent `age` event at the call's clock).

extern crate std;

use crate::tests::egress;
use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Takes, call_time};
use fictionet_interface_datagrams_with_ports::{SendRequest, ToUdp};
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

use crate::sockets::{SocketSet, TcpEntry, UdpEntry};
use crate::tx::IpStep;
use crate::{HostStack, IFACE_MAX_ADDR_COUNT, Routing, UdpEthStep, Upper};

struct Streams;
impl crate::sockets::TcpMemory for Streams {
    type Entries = Vec<TcpEntry>;
}
impl crate::sockets::UdpMemory for Datagrams {
    type Entries = Vec<UdpEntry>;
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}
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

const BUF: usize = 4096;
const MTU: usize = 1500;

const fn v4(last: u8) -> u32 {
    u32::from_be_bytes([10, 0, 0, last])
}

const fn v6(last: u8) -> u128 {
    0xfd00_0000_0000_0000_0000_0000_0000_0000 | last as u128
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
        [1; 32],
    )
    .unwrap()
}

fn udp() -> Udp<Datagrams> {
    let config = UdpConfig {
        sockets: 1,
        entries: 8,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let need = layout(&config);
    let row = Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
        tx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
    };
    let host = HostConfig {
        source4: v4(1),
        source6: v6(1),
        size4_max: MTU - fictionet_layer_ip::HEADER4,
        size6_max: MTU - fictionet_layer_ip::HEADER6,
        ephemeral_key: [1; 32],
    };
    Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: Addresses::NONE,
        },
    )
    .unwrap()
}

/// A stack on `medium` at `10.0.0.1/24` and `fd00::1/64`, alone on its
/// wire, with its transports.
fn node(medium: LinkMedium) -> (HostStack, SocketSet<Streams, Datagrams>) {
    let mut stack = HostStack::new(
        crate::host_arenas(),
        crate::ip_arenas(1500, 16),
        medium,
        [2, 0, 0, 0, 0, 1],
        MTU,
        fictionet_layer_link::Sources {
            nd: fictionet_core::NdSource::new([1; 32]),
            dad: fictionet_core::DadSource::new([0x81; 32]),
        },
        fictionet_core::Ipv4IdKey::new([3; 32]),
        0,
    )
    .unwrap();
    let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    addrs4[0] = Cidr4 {
        address: v4(1),
        prefix: 24,
    };
    let mut addrs6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
    addrs6[0] = Cidr6 {
        address: v6(1),
        prefix: 64,
    };
    assert!(stack.configure(&addrs4, 1, &addrs6, 1, &Routing::NONE));
    (stack, egress::upper(tcp(), udp(), MTU as u32, 5000))
}

fn udp_send(up: &mut SocketSet<Streams, Datagrams>, now: u64, destination: Address) {
    let data = [7u8; 64];
    let mut scratch = [0u8; 16];
    let _ = up.udp.udp.call(
        now,
        ToUdp::Send(SendRequest {
            src_port: 5000,
            source: None,
            destination,
            dst_port: 5000,
            data: &data,
            options: &[],
            ttl: None,
            tos: None,
            dont_fragment: false,
            checksum_off: false,
        }),
        &mut scratch,
    );
}

/// The ones' complement sum of `bytes` from `sum`, folded (RFC 1071).
fn fold(mut sum: u32, bytes: &[u8]) -> u16 {
    for pair in bytes.chunks(2) {
        sum += u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// A Router Advertisement from `fe80::1` to all nodes on Ethernet, router
/// lifetime 1800 s (RFC 4861 4.2).
fn router_advertisement() -> Vec<u8> {
    let source: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
    let destination: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
    let mut icmp = vec![134, 0, 0, 0, 64, 0, 0x07, 0x08, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut pseudo = Vec::new();
    pseudo.extend_from_slice(&source.to_be_bytes());
    pseudo.extend_from_slice(&destination.to_be_bytes());
    pseudo.extend_from_slice(&(icmp.len() as u32).to_be_bytes());
    pseudo.extend_from_slice(&[0, 0, 0, 58]);
    pseudo.extend_from_slice(&icmp);
    let sum = fold(0, &pseudo);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut packet = vec![0x33, 0x33, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0x77, 0x86, 0xdd];
    packet.extend_from_slice(&[0x60, 0, 0, 0]);
    packet.extend_from_slice(&(icmp.len() as u16).to_be_bytes());
    packet.extend_from_slice(&[58, 255]);
    packet.extend_from_slice(&source.to_be_bytes());
    packet.extend_from_slice(&destination.to_be_bytes());
    packet.extend_from_slice(&icmp);
    packet
}

#[test]
fn clock_without_the_link_leaves_the_link_behind() {
    let (mut stack, _) = node(LinkMedium::Ethernet);
    assert_eq!(stack.link.now, call_time(stack.last_now));
    stack.advance_clock(5000);
    assert_eq!(stack.last_now, 5000);
    assert_ne!(stack.link.now, call_time(stack.last_now), "link_clock");
    let _ = stack.prepare_lower();
    assert_eq!(stack.link.now, call_time(stack.last_now));
}

#[test]
fn maintenance_runs_configure6_when_nd_moved() {
    let (mut stack, mut up) = node(LinkMedium::Ethernet);
    stack.advance_clock(3000);
    let _ = stack.poll_maintenance_now(&mut up);
    assert_eq!(stack.ip.host.configured6().changes, stack.generation);
    let gateway6 = stack.ip.gateway6();
    stack.deliver_frame(&mut up, &router_advertisement());
    let _ = stack.poll_maintenance_now(&mut up);
    assert_eq!(stack.ip.host.configured6().changes, stack.generation);
    assert_ne!(
        stack.ip.gateway6(),
        gateway6,
        "maintenance changed IP's configuration"
    );
}

/// `prepare_link` and `emit_link` on `a`; on its twin `b`, the link's
/// `prepare` and `emit` with nothing between, then the rest of
/// `prepare_link`. Returns whether the link had notices to pull between
/// a planned frame and its emit.
fn link_twins(a: &mut HostStack, b: &mut HostStack) -> Option<bool> {
    let now = b.last_now;
    let next = b.link.prepare(now);
    let pulls_between = next.is_some() && b.link.owed_up_len > 0;
    let mut direct = vec![];
    if let Some(hd) = next {
        assert_eq!(hd.least, 0, "the link's prepare asks no padding");
        direct = vec![0; hd.len];
        b.link.emit(now, &mut direct);
    }
    b.sync_link_due();
    let plan = a.prepare_link();
    assert_eq!(plan.is_some(), next.is_some());
    let plan = plan?;
    let mut frame = vec![0; plan.frame_len];
    a.emit_link(&plan, &mut frame);
    assert_eq!(frame, direct, "the frame planned is the frame written");
    Some(pulls_between)
}

/// Every link notice `drain_link_up` would hand IP, given to IP: each
/// answers `Done`. Leaves `s` as `drain_link_up` does.
fn notices_done(s: &mut HostStack, upper: &mut impl Upper) -> usize {
    let now = s.last_now;
    let mut n = 0;
    while let Pulled::Up(record) = s.link.pull(now) {
        assert!(
            !matches!(record, fictionet_interface_packets::ToIp::Packet(_)),
            "the link pulls up only notices"
        );
        assert!(
            crate::deliver_link_up_notice(&mut s.ip, now, record),
            "IP answers Done"
        );
        if let Some(hop) = s.ip.take_failed_v6() {
            upper.failed_v6(now, hop);
        }
        upper.unblocked();
        n += 1;
    }
    s.sync_link_due();
    n
}

#[test]
fn the_link_frame_survives_the_pulls_before_its_emit() {
    let (mut a, mut ua) = node(LinkMedium::Ethernet);
    let (mut b, mut ub) = node(LinkMedium::Ethernet);
    let mut frames = 0;
    let mut between = 0;
    let mut notices = 0;
    for step in 0..3000u64 {
        let now = 1000 + step * 100 + step % 7;
        for (s, up) in [(&mut a, &mut ua), (&mut b, &mut ub)] {
            s.advance_clock(now);
            s.link.advance(now);
            if step % 7 == 0 {
                let last = 2 + (step / 7 % 11) as u8;
                udp_send(up, now, Address::v4(v4(last)));
                if step % 21 == 0 {
                    udp_send(up, now, Address::v6(v6(last)));
                }
            }
        }
        // Maintenance on every third step only (`Call` imposes no order):
        // on `a` the stack's; on `b` the same, its notices given to IP one
        // at a time.
        if step % 3 == 0 {
            let _ = a.poll_maintenance_now(&mut ua);
            if (b.link.owed_up_len > 0) | (b.last_now >= b.link_due) {
                notices += notices_done(&mut b, &mut ub);
            }
            Upper::pull(&mut ub, b.last_now);
            let _ = b.sync6();
        }
        assert_eq!(a.link_due, b.link_due);
        for _ in 0..16 {
            match link_twins(&mut a, &mut b) {
                Some(p) => {
                    frames += 1;
                    between += usize::from(p);
                }
                None => break,
            }
        }
        for (s, up) in [(&mut a, &mut ua), (&mut b, &mut ub)] {
            for _ in 0..8 {
                match s.prepare_ip() {
                    Some(IpStep::Emit(plan)) => {
                        let mut frame = vec![0; plan.frame_len];
                        s.emit_ip(&plan, &mut frame);
                    }
                    Some(IpStep::DrainLink { retry }) => {
                        if let Some(retry) = retry {
                            s.ip.deferred_for(s.last_now, retry);
                        }
                        break;
                    }
                    None => break,
                }
            }
            for _ in 0..8 {
                match s.prepare_udp_eth(&mut up.udp.udp) {
                    UdpEthStep::Local(_) => panic!("nothing here goes to the host itself"),
                    UdpEthStep::Emit(plan) => {
                        let mut frame = vec![0; plan.frame_len];
                        s.emit_udp_eth(&mut up.udp.udp, &plan, &mut frame);
                    }
                    _ => break,
                }
            }
        }
    }
    std::println!(
        "link frames {frames}, with notices pulled between plan and emit {between}, notices {notices}"
    );
    assert!(frames > 0);
}

/// Two neighbours resolved at once, one failing while the other's request
/// is due: the link pulls the failure's notice between the planned request
/// and its emit. Only the fused egress entrances run, every 10 ms.
#[test]
fn a_failed_neighbour_is_pulled_between_a_plan_and_its_emit() {
    let mut between = 0;
    for offset in [0u64, 10, 500, 990, 1000, 1010, 2000] {
        let (mut a, mut ua) = node(LinkMedium::Ethernet);
        let (mut b, mut ub) = node(LinkMedium::Ethernet);
        for step in 0..1000u64 {
            let now = 1000 + step * 10;
            for (s, up) in [(&mut a, &mut ua), (&mut b, &mut ub)] {
                s.advance_clock(now);
                s.link.advance(now);
                if now == 1000 {
                    udp_send(up, now, Address::v4(v4(2)));
                }
                if now == 1000 + offset {
                    udp_send(up, now, Address::v4(v4(3)));
                }
                for _ in 0..4 {
                    match s.prepare_udp_eth(&mut up.udp.udp) {
                        UdpEthStep::Local(_) => panic!("nothing here goes to the host itself"),
                        UdpEthStep::Emit(plan) => {
                            let mut frame = vec![0; plan.frame_len];
                            s.emit_udp_eth(&mut up.udp.udp, &plan, &mut frame);
                        }
                        _ => break,
                    }
                }
            }
            for _ in 0..16 {
                match link_twins(&mut a, &mut b) {
                    Some(p) => between += usize::from(p),
                    None => break,
                }
            }
            assert_eq!(a.link_due, b.link_due);
        }
    }
    std::println!("notices pulled between plan and emit {between}");
}

/// Every frame the link and IP own owe, written (the egress's lower steps).
fn lower_frames(stack: &mut HostStack) {
    while let Some(step) = stack.prepare_lower() {
        let mut frame = vec![0; step.frame_len()];
        stack.emit_lower(&step, &mut frame);
    }
}

#[test]
fn the_path_mtu_clock_moves_only_ips_clock() {
    let (mut stack, _) = node(LinkMedium::Ethernet);
    let far = Address::v4(u32::from_be_bytes([192, 0, 2, 9]));
    stack.advance_clock(1000);
    let idle = stack.ip.host.now;
    stack.advance_clock(2000);
    lower_frames(&mut stack);
    assert_eq!(stack.ip.host.now, idle, "nothing learned: IP's clock stays");
    stack.ip.path_too_big(
        stack.last_now,
        fictionet_interface_datagrams::TooBig {
            destination: far,
            mtu: 1000,
            quoted: (1400, 20),
        },
    );
    assert_eq!(stack.path_mtu(&far), 1000);
    let config = stack.ip.host.config;
    let learned = stack.ip.host.now;
    stack.advance_clock(3000);
    lower_frames(&mut stack);
    assert_eq!(
        stack.ip.host.now,
        call_time(3000),
        "learned: IP's clock moves to the call's"
    );
    assert_eq!(stack.ip.host.config, config, "only the clock moves");
    assert_eq!(stack.path_mtu(&far), 1000, "still held");
    let expiry = config.path_mtu_expiry_ms.0;
    stack.advance_clock(learned + expiry);
    lower_frames(&mut stack);
    assert_eq!(stack.ip.host.now, call_time(learned + expiry));
    assert_eq!(stack.path_mtu(&far), MTU as u32, "aged out by IP's clock");
}

/// After any run of configurations, IP holds exactly the IPv6 addresses the
/// link found unique: one kept keeps its report, one taken out and
/// configured again waits for a new one (RFC 4862 section 5.4).
#[test]
fn ip_holds_what_the_link_assigned_across_configurations() {
    for medium in [LinkMedium::Ethernet, LinkMedium::Ip] {
        let (mut stack, mut up) = node(medium);
        let mut draw = 1u64;
        let mut next = |below: u64| {
            draw = draw
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (draw >> 33) % below
        };
        let mut held = [0; 2];
        for _ in 0..20_000 {
            for _ in 0..next(4) {
                let mut addrs6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
                let mut len = 0;
                let first = next(7) as u8;
                for k in 0..next(5) as u8 {
                    addrs6[len] = Cidr6 {
                        address: v6(1 + (first + k) % 7),
                        prefix: 64,
                    };
                    len += 1;
                }
                let addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
                assert!(stack.configure(&addrs4, 0, &addrs6, len, &Routing::NONE));
            }
            stack.advance_clock(stack.last_now + next(1500));
            let _ = stack.poll_maintenance_now(&mut up);
            lower_frames(&mut stack);
            let _ = stack.poll_maintenance_now(&mut up);
            for last in 1..8 {
                let at = stack.link.nd.own_place(v6(last));
                let unique = at < stack.link.nd.own_len
                    && matches!(
                        stack.link.report(v6(last)),
                        Some(fictionet_interface_packets::AddressReport::Assigned(_))
                    );
                assert_eq!(stack.ip.host.holds6(v6(last)), unique, "{medium:?} {last}");
                held[usize::from(unique)] += 1;
            }
        }
        assert!(held[0] > 1000 && held[1] > 1000, "{medium:?} {held:?}");
    }
}
