//! Fictionet's IP and its host ICMP part against smoltcp 0.14.0's IP path,
//! per packet, in one binary. The stacks are `stack/mod.rs`;
//! both take and give whole IP packets with every checksum written and
//! checked.
//!
//! - `send4`, `send6`: an Echo Request of `size` data octets is sent: by
//!   Fictionet's ICMP part through IP, by a smoltcp ICMP socket; the data is
//!   copied in on both sides (into the pool's packet, into the socket's
//!   buffer) and the packet sent ends in the device's buffer.
//! - `echo4`, `echo6`: an Echo Request of 56 data octets arrives and the
//!   reply leaves: Fictionet's IP, its ICMP part, and IP again; smoltcp's
//!   `Interface`, which answers Echo itself.
//!
//! Each call moves both stacks' clocks on by 2 ms: a datagram sent without
//! Don't Fragment takes an Identification, and RFC 6864 4.3 lets a source
//! give no more than 65536 to one tuple within an MDL, which Fictionet keeps
//! by waiting. At 2 ms a call the rows stay below that rate.
//!
//! The instruction table after divan's is the number to compare.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::net::Address;
use fictionet_core::{Down, FromIter, SM, Source, Time, Up};
use fictionet_engine_icmp::{Ask, Config as IcmpConfig, Fixed, Icmp};
use fictionet_engine_ip::{Heap, Request};
use fictionet_interface_datagrams::LinkCast;
use fictionet_interface_packets::{IpInput, ToIp};

#[allow(dead_code)]
mod stack;

use stack::{
    Engine, HOST4, HOST6, PEER4, PEER6, Packet, Packets, SIZES, data, echo_message, echo_request,
    engine, packet, pool, smol, smol_echo, smol_send, transmit,
};

type Part = Icmp<Fixed<Packet<'static>>>;

fn main() {
    fictionet_bench_support::main();
    parts();
}

/// Where Fictionet's echo4 time goes: instructions per call of each stage,
/// counted apart over the same packets. Printed for the board, not timed.
fn parts() {
    const CALLS: u64 = 10_000;
    let Some(counter) = fictionet_bench_support::Counter::open() else {
        return;
    };
    if std::env::var("IP_BENCH_PARTS").is_err() {
        return;
    }
    for ipv6 in [false, true] {
        parts_of(&counter, ipv6, CALLS);
    }
}

/// `parts` for one family.
#[allow(clippy::cast_precision_loss)]
fn parts_of(counter: &fictionet_bench_support::Counter, ipv6: bool, calls: u64) {
    let request = echo_request(ipv6);
    let packets = pool();
    let mut ip = engine(packets);
    let mut part: Part = Icmp::new(IcmpConfig::NONE, 0);
    let mut out = vec![0u8; 4096];
    let mut stages = [0u64; 7];
    for _ in 0..calls {
        let p = std::cell::Cell::new(Some(packet(packets, request)));
        let mut count = |k: usize, f: &mut dyn FnMut()| {
            counter.reset();
            counter.enable();
            f();
            counter.disable();
            stages[k] += counter.read().instructions;
        };
        count(6, &mut || {
            let now = ip.now() + 2;
            ip.advance(now);
        });
        count(0, &mut || {
            let bytes = packet_take(&p);
            ip.from_link(ToIp::Packet(if ipv6 {
                IpInput::Ipv6 {
                    bytes,
                    multicast: false,
                }
            } else {
                IpInput::Ipv4 {
                    bytes,
                    link: LinkCast::Unicast,
                }
            }));
        });
        let mut item = None;
        count(1, &mut || item = ip.take_up());
        count(2, &mut || {
            let mut one = FromIter(item.take().map(Up).into_iter());
            let _ = SM::<Up<_>>::step(&mut part, Time(0), &mut one);
        });
        let mut r = None;
        count(3, &mut || {
            r = Source::<Down<Request<Heap<Packets>>>>::next(&mut part);
        });
        count(4, &mut || {
            if let Some(Down(r)) = r.take() {
                ip.request(if ipv6 { 58 } else { 1 }, r);
            }
        });
        count(5, &mut || {
            let _ = transmit(&mut ip, &mut out);
            while let Some(item) = ip.take_up() {
                drop(item);
            }
        });
        drop(p);
    }
    let names = [
        "from_link",
        "take_up",
        "icmp step",
        "icmp next",
        "request",
        "transmit+result",
        "advance",
    ];
    let family = if ipv6 { "echo6" } else { "echo4" };
    for (name, total) in names.iter().zip(stages) {
        println!("  {family} part {name}: {:.1}", total as f64 / calls as f64);
    }
}

/// The packet itself, taken out of its cell for one use.
fn packet_take(p: &std::cell::Cell<Option<Packet<'static>>>) -> Packet<'static> {
    p.take().expect("one use")
}

/// IP's items for the ICMP part go to it; its requests go to IP, stamped
/// with its number.
#[allow(clippy::inline_always)]
#[inline(always)]
fn icmp_turn(ip: &mut Engine, part: &mut Part, number: u8) {
    while let Some(item) = ip.take_up() {
        let mut one = FromIter(core::iter::once(Up(item)));
        let _ = SM::<Up<_>>::step(part, Time(0), &mut one);
    }
    while let Some(Down(r)) = Source::<Down<Request<Heap<Packets>>>>::next(part) {
        if ip.room_for_request(&r) {
            ip.request(number, r);
        }
    }
    // The send's result goes to the part, which has nothing to do with it.
    while let Some(item) = ip.take_up() {
        let mut one = FromIter(core::iter::once(Up(item)));
        let _ = SM::<Up<_>>::step(part, Time(0), &mut one);
    }
}

#[inline(never)]
fn ours_echo(
    ip: &mut Engine,
    part: &mut Part,
    arriving: Packet<'static>,
    ipv6: bool,
    out: &mut [u8],
) -> usize {
    let input = if ipv6 {
        IpInput::Ipv6 {
            bytes: arriving,
            multicast: false,
        }
    } else {
        IpInput::Ipv4 {
            bytes: arriving,
            link: LinkCast::Unicast,
        }
    };
    let now = ip.now() + 2;
    ip.advance(now);
    ip.from_link(ToIp::Packet(input));
    icmp_turn(ip, part, if ipv6 { 58 } else { 1 });
    let len = transmit(ip, out);
    assert!(len > 0, "the reply went");
    len
}

#[inline(never)]
fn ours_send(
    ip: &mut Engine,
    part: &mut Part,
    packets: Packets,
    payload: &[u8],
    ipv6: bool,
    out: &mut [u8],
) -> usize {
    let mut p = packets.take(8 + payload.len()).expect("a free slot");
    p.as_mut()[8..].copy_from_slice(payload);
    let (source, destination) = if ipv6 {
        (
            Address::V6(u128::from_be_bytes(HOST6)),
            Address::V6(u128::from_be_bytes(PEER6)),
        )
    } else {
        (
            Address::V4(u32::from_be_bytes(HOST4)),
            Address::V4(u32::from_be_bytes(PEER4)),
        )
    };
    let mut ask = FromIter(core::iter::once(Down(Ask::Echo {
        source,
        destination,
        identifier: 1,
        sequence: 2,
        packet: p,
    })));
    let now = ip.now() + 2;
    ip.advance(now);
    let _ = SM::<Down<Ask<Packet<'static>>>>::step(part, Time(now), &mut ask);
    icmp_turn(ip, part, if ipv6 { 58 } else { 1 });
    let len = transmit(ip, out);
    assert!(len > 0, "the request went");
    len
}

/// The reply both stacks send to the same request is the same packet but
/// for the IPv4 Identification, which each chooses (RFC 6864 4.1).
fn same_reply(a: &[u8], b: &[u8], ipv6: bool) {
    assert_eq!(a.len(), b.len());
    if ipv6 {
        assert_eq!(a, b);
    } else {
        assert_eq!(&a[..4], &b[..4]);
        assert_eq!(&a[8..10], &b[8..10]);
        assert_eq!(&a[12..], &b[12..]);
    }
}

fn echo(bencher: Bencher<'_, '_>, ipv6: bool, ours: bool) {
    let request = echo_request(ipv6);
    let family = if ipv6 { "echo6" } else { "echo4" };
    let mut s = smol();
    let theirs = smol_echo(&mut s, request);
    let reply = s.wire.sent[..theirs].to_vec();
    if ours {
        let packets = pool();
        let mut ip = engine(packets);
        let mut part: Part = Icmp::new(IcmpConfig::NONE, 0);
        let mut out = vec![0u8; 4096];
        let len = ours_echo(&mut ip, &mut part, packet(packets, request), ipv6, &mut out);
        same_reply(&out[..len], &reply, ipv6);
        Bench::new(bencher)
            .case(format!("{family} fictionet 56"))
            .items(1)
            .steady_state()
            .run_with(
                || packet(packets, request),
                |p| ours_echo(&mut ip, &mut part, p, ipv6, &mut out),
            );
    } else {
        Bench::new(bencher)
            .case(format!("{family} smoltcp 56"))
            .items(1)
            .steady_state()
            .run(|| smol_echo(&mut s, request));
    }
}

#[divan::bench]
fn echo4_fictionet(bencher: Bencher<'_, '_>) {
    echo(bencher, false, true);
}

#[divan::bench]
fn echo4_smoltcp(bencher: Bencher<'_, '_>) {
    echo(bencher, false, false);
}

#[divan::bench]
fn echo6_fictionet(bencher: Bencher<'_, '_>) {
    echo(bencher, true, true);
}

#[divan::bench]
fn echo6_smoltcp(bencher: Bencher<'_, '_>) {
    echo(bencher, true, false);
}

fn send(bencher: Bencher<'_, '_>, size: usize, ipv6: bool, ours: bool) {
    let family = if ipv6 { "send6" } else { "send4" };
    let message = echo_message(size, ipv6);
    let mut s = smol();
    let theirs = smol_send(&mut s, &message, ipv6);
    let sent = s.wire.sent[..theirs].to_vec();
    if ours {
        let packets = pool();
        let mut ip = engine(packets);
        let mut part: Part = Icmp::new(IcmpConfig::NONE, 0);
        let mut out = vec![0u8; 4096];
        let payload = data(size);
        let len = ours_send(&mut ip, &mut part, packets, &payload, ipv6, &mut out);
        same_reply(&out[..len], &sent, ipv6);
        Bench::new(bencher)
            .case(format!("{family} fictionet {size}"))
            .items(1)
            .steady_state()
            .run(|| ours_send(&mut ip, &mut part, packets, &payload, ipv6, &mut out));
    } else {
        Bench::new(bencher)
            .case(format!("{family} smoltcp {size}"))
            .items(1)
            .steady_state()
            .run(|| smol_send(&mut s, &message, ipv6));
    }
}

#[divan::bench(args = SIZES)]
fn send4_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    send(bencher, size, false, true);
}

#[divan::bench(args = SIZES)]
fn send4_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    send(bencher, size, false, false);
}

#[divan::bench(args = SIZES)]
fn send6_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    send(bencher, size, true, true);
}

#[divan::bench(args = SIZES)]
fn send6_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    send(bencher, size, true, false);
}
