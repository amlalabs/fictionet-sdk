//! Forwarding throughput and latency across routing-table sizes for IPv4 and
//! IPv6 packets on two bare IP ports.

use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::{Address, Cidr};
use fictionet_net::Route;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_router::{LinkSecrets, Port, Router, Slot};

fn main() {
    fictionet_bench_support::main();
}

const PACKETS: usize = 4096;
const SIZES: [usize; 8] = [0, 1, 8, 64, 256, 512, 1024, 4096];

/// A zero-allocation bare-IP device that yields a prebuilt packet `remaining`
/// times and counts transmitted packets into a fixed scratch buffer.
struct Feeder {
    packet: [u8; 64],
    packet_len: usize,
    remaining: usize,
    tx_buf: [u8; 1500],
    sent: u64,
}

impl Feeder {
    const fn new(packet: [u8; 64], packet_len: usize) -> Self {
        Self {
            packet,
            packet_len,
            remaining: 0,
            tx_buf: [0; 1500],
            sent: 0,
        }
    }
}

impl Device for Feeder {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }

    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        if self.remaining == 0 {
            None
        } else {
            Some(&self.packet[..self.packet_len])
        }
    }

    fn release(&mut self) {
        self.remaining -= 1;
    }

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        Some(&mut self.tx_buf[..len])
    }

    fn send(&mut self) {
        self.sent += 1;
    }
}

fn checksum(bytes: &[u8]) -> u16 {
    let mut sum: u32 = bytes
        .chunks(2)
        .map(|pair| u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0)))
        .sum();
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn packet4(src: [u8; 4], dst: [u8; 4]) -> ([u8; 64], usize) {
    let mut p = [0u8; 64];
    let len = 40usize;
    p[0] = 0x45;
    p[2..4].copy_from_slice(&(len as u16).to_be_bytes());
    p[4..6].copy_from_slice(&0x1234u16.to_be_bytes());
    p[8] = 64;
    p[9] = 17;
    p[12..16].copy_from_slice(&src);
    p[16..20].copy_from_slice(&dst);
    let csum = checksum(&p[..20]);
    p[10..12].copy_from_slice(&csum.to_be_bytes());
    (p, len)
}

fn packet6(src: u128, dst: u128) -> ([u8; 64], usize) {
    let mut p = [0u8; 64];
    let len = 60usize;
    p[..4].copy_from_slice(&[0x60, 0, 0, 0]);
    p[4..6].copy_from_slice(&((len - 40) as u16).to_be_bytes());
    p[6] = 17;
    p[7] = 64;
    p[8..24].copy_from_slice(&src.to_be_bytes());
    p[24..40].copy_from_slice(&dst.to_be_bytes());
    (p, len)
}

const fn ula(net: u16, host: u64) -> u128 {
    (0xfd00 << 112) | ((net as u128) << 96) | host as u128
}

fn make_port(feeder: Feeder, at: u8) -> Port<Feeder> {
    let secrets = LinkSecrets {
        neighbor_times: [at; 32],
        duplicate_address_nonces: [at + 100; 32],
    };
    let addrs = [
        Cidr::new(Address::V4([10, 0, at, 1]), 24).unwrap(),
        Cidr::new(Address::V6(ula(u16::from(at), 1).to_be_bytes()), 32).unwrap(),
    ];
    Port::new(feeder, HardwareAddress::Ip, secrets, &addrs).unwrap()
}

fn build_v4_routes(count: usize) -> Vec<(usize, Route)> {
    let via = Address::V4([10, 0, 1, 2]);
    let mut routes = Vec::with_capacity(count);
    for i in 0..count {
        let a = 192u8.wrapping_add(((i >> 16) & 0x3f) as u8);
        let b = ((i >> 8) & 0xff) as u8;
        let c = (i & 0xff) as u8;
        let prefix = if i % 8 == 0 { 16 } else { 24 };
        let cidr = Cidr::new(Address::V4([a, b, c, 0]), prefix).unwrap();
        routes.push((
            1,
            Route {
                cidr,
                via_router: via,
                expires_at: None,
            },
        ));
    }
    routes
}

fn build_v6_routes(count: usize) -> Vec<(usize, Route)> {
    let via = Address::V6(ula(1, 2).to_be_bytes());
    let mut routes = Vec::with_capacity(count);
    for i in 0..count {
        let net = (0x2001_0db8u128 << 96) | ((i as u128) << 64);
        let prefix = if i % 8 == 0 { 48 } else { 64 };
        let cidr = Cidr::new(Address::V6(net.to_be_bytes()), prefix).unwrap();
        routes.push((
            1,
            Route {
                cidr,
                via_router: via,
                expires_at: None,
            },
        ));
    }
    routes
}

type BenchRouter = Router<[Port<Feeder>; 2], Vec<(usize, Route)>, Vec<Slot<1500>>>;

fn forward_batch(router: &mut BenchRouter, count: usize) -> u64 {
    let before = router.device_mut(1).unwrap().sent;
    router.device_mut(0).unwrap().remaining = count;
    let now = Instant::ZERO;
    while router.device_mut(0).unwrap().remaining > 0 {
        router.poll(now);
    }
    router.device_mut(1).unwrap().sent - before
}

#[divan::bench(args = SIZES)]
fn forward_ipv4_direct(bencher: Bencher<'_, '_>, extra_routes: usize) {
    let (pkt, len) = packet4([10, 0, 0, 9], [10, 0, 1, 9]);
    let ports = [
        make_port(Feeder::new(pkt, len), 0),
        make_port(Feeder::new([0; 64], 0), 1),
    ];
    let table = build_v4_routes(extra_routes);
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
        .routes(table)
        .build()
        .unwrap();
    assert_eq!(forward_batch(&mut router, PACKETS), PACKETS as u64);
    Bench::new(bencher)
        .case(extra_routes)
        .items(PACKETS)
        .steady_state()
        .run(|| forward_batch(black_box(&mut router), PACKETS));
}

#[divan::bench(args = [1, 8, 64, 256, 512, 1024, 4096])]
fn forward_ipv4_routed(bencher: Bencher<'_, '_>, routes_count: usize) {
    let target_i = routes_count - 1;
    let a = 192u8.wrapping_add(((target_i >> 16) & 0x3f) as u8);
    let b = ((target_i >> 8) & 0xff) as u8;
    let c = (target_i & 0xff) as u8;
    let (pkt, len) = packet4([10, 0, 0, 9], [a, b, c, 9]);
    let ports = [
        make_port(Feeder::new(pkt, len), 0),
        make_port(Feeder::new([0; 64], 0), 1),
    ];
    let table = build_v4_routes(routes_count);
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
        .routes(table)
        .build()
        .unwrap();
    assert_eq!(forward_batch(&mut router, PACKETS), PACKETS as u64);
    Bench::new(bencher)
        .case(routes_count)
        .items(PACKETS)
        .steady_state()
        .run(|| forward_batch(black_box(&mut router), PACKETS));
}

#[divan::bench(args = SIZES)]
fn forward_ipv6_direct(bencher: Bencher<'_, '_>, extra_routes: usize) {
    let (pkt, len) = packet6(ula(0, 9), ula(1, 9));
    let ports = [
        make_port(Feeder::new(pkt, len), 0),
        make_port(Feeder::new([0; 64], 0), 1),
    ];
    let table = build_v6_routes(extra_routes);
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
        .routes(table)
        .build()
        .unwrap();
    assert_eq!(forward_batch(&mut router, PACKETS), PACKETS as u64);
    Bench::new(bencher)
        .case(extra_routes)
        .items(PACKETS)
        .steady_state()
        .run(|| forward_batch(black_box(&mut router), PACKETS));
}

#[divan::bench(args = [1, 8, 64, 256, 512, 1024, 4096])]
fn forward_ipv6_routed(bencher: Bencher<'_, '_>, routes_count: usize) {
    let target_i = routes_count - 1;
    let dst = (0x2001_0db8u128 << 96) | ((target_i as u128) << 64) | 9;
    let (pkt, len) = packet6(ula(0, 9), dst);
    let ports = [
        make_port(Feeder::new(pkt, len), 0),
        make_port(Feeder::new([0; 64], 0), 1),
    ];
    let table = build_v6_routes(routes_count);
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
        .routes(table)
        .build()
        .unwrap();
    assert_eq!(forward_batch(&mut router, PACKETS), PACKETS as u64);
    Bench::new(bencher)
        .case(routes_count)
        .items(PACKETS)
        .steady_state()
        .run(|| forward_batch(black_box(&mut router), PACKETS));
}

/// A zero-allocation bare-IP device cycling through a prebuilt ring of packets
/// with distinct destinations across the routing table.
struct SpreadFeeder {
    packets: Vec<([u8; 64], usize)>,
    cursor: usize,
    remaining: usize,
    tx_buf: [u8; 1500],
    sent: u64,
}

impl SpreadFeeder {
    const fn new(packets: Vec<([u8; 64], usize)>) -> Self {
        Self {
            packets,
            cursor: 0,
            remaining: 0,
            tx_buf: [0; 1500],
            sent: 0,
        }
    }
}

impl Device for SpreadFeeder {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }

    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        if self.remaining == 0 {
            None
        } else {
            let (buf, len) = &self.packets[self.cursor];
            Some(&buf[..*len])
        }
    }

    fn release(&mut self) {
        self.remaining -= 1;
        self.cursor += 1;
        if self.cursor == self.packets.len() {
            self.cursor = 0;
        }
    }

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        Some(&mut self.tx_buf[..len])
    }

    fn send(&mut self) {
        self.sent += 1;
    }
}

fn make_spread_port(feeder: SpreadFeeder, at: u8) -> Port<SpreadFeeder> {
    let secrets = LinkSecrets {
        neighbor_times: [at; 32],
        duplicate_address_nonces: [at + 100; 32],
    };
    let addrs = [
        Cidr::new(Address::V4([10, 0, at, 1]), 24).unwrap(),
        Cidr::new(Address::V6(ula(u16::from(at), 1).to_be_bytes()), 32).unwrap(),
    ];
    Port::new(feeder, HardwareAddress::Ip, secrets, &addrs).unwrap()
}

type SpreadRouter = Router<[Port<SpreadFeeder>; 2], Vec<(usize, Route)>, Vec<Slot<1500>>>;

fn forward_spread_batch(router: &mut SpreadRouter, count: usize) -> u64 {
    let before = router.device_mut(1).unwrap().sent;
    router.device_mut(0).unwrap().remaining = count;
    let now = Instant::ZERO;
    while router.device_mut(0).unwrap().remaining > 0 {
        router.poll(now);
    }
    router.device_mut(1).unwrap().sent - before
}

#[divan::bench(args = [64, 256, 1024, 4096])]
fn forward_ipv4_spread(bencher: Bencher<'_, '_>, routes_count: usize) {
    let packets: Vec<_> = (0..PACKETS)
        .map(|k| {
            let i = (k.wrapping_mul(2_654_435_761)) % routes_count;
            let a = 192u8.wrapping_add(((i >> 16) & 0x3f) as u8);
            let b = ((i >> 8) & 0xff) as u8;
            let c = (i & 0xff) as u8;
            packet4([10, 0, 0, 9], [a, b, c, 9])
        })
        .collect();
    let ports = [
        make_spread_port(SpreadFeeder::new(packets), 0),
        make_spread_port(SpreadFeeder::new(vec![([0; 64], 0)]), 1),
    ];
    let table = build_v4_routes(routes_count);
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
        .routes(table)
        .build()
        .unwrap();
    assert_eq!(forward_spread_batch(&mut router, PACKETS), PACKETS as u64);
    Bench::new(bencher)
        .case(routes_count)
        .items(PACKETS)
        .steady_state()
        .run(|| forward_spread_batch(black_box(&mut router), PACKETS));
}

#[divan::bench(args = [64, 256, 1024, 4096])]
fn forward_ipv6_spread(bencher: Bencher<'_, '_>, routes_count: usize) {
    let packets: Vec<_> = (0..PACKETS)
        .map(|k| {
            let i = (k.wrapping_mul(2_654_435_761)) % routes_count;
            let dst = (0x2001_0db8u128 << 96) | ((i as u128) << 64) | 9;
            packet6(ula(0, 9), dst)
        })
        .collect();
    let ports = [
        make_spread_port(SpreadFeeder::new(packets), 0),
        make_spread_port(SpreadFeeder::new(vec![([0; 64], 0)]), 1),
    ];
    let table = build_v6_routes(routes_count);
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
        .routes(table)
        .build()
        .unwrap();
    assert_eq!(forward_spread_batch(&mut router, PACKETS), PACKETS as u64);
    Bench::new(bencher)
        .case(routes_count)
        .items(PACKETS)
        .steady_state()
        .run(|| forward_spread_batch(black_box(&mut router), PACKETS));
}
