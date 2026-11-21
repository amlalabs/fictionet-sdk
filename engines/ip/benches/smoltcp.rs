//! Fictionet's IP against smoltcp 0.14.0's IP path, per packet, in one
//! binary.
//!
//! Both sides take and give whole IP packets with every checksum written
//! and checked. smoltcp runs its `Interface` (medium IP, MTU 1500, checksums
//! on) over a device that holds one packet and writes the packet sent into a
//! buffer it keeps. Fictionet's engine runs over the network's packet pool
//! (`fictionet-packets`) and memory made before timing, and the frame it
//! gives the link is assembled into the same kind of buffer, as a device
//! would. Neither side allocates once warm (`Bench::steady_state`).
//!
//! - `receive4`, `receive6`: one datagram of an upper-layer protocol neither
//!   stack's transports read (253, RFC 3692's experimentation number) is
//!   received and handed up: to Fictionet's upper side as a delivery, to a
//!   smoltcp raw socket, read out of it. The arriving packet is in a packet
//!   of the pool, as a link hands it on (making it is not counted).
//! - `reassemble4`: a datagram of 2800 data octets arrives in two
//!   fragments and is handed up whole.
//!
//! The rows that send (`send4`, `send6`, `echo4`, `echo6`) go through the
//! host's ICMP part, a machine of its own above IP, and are in
//! `engines/icmp/benches/smoltcp.rs`; the stacks are `stack/mod.rs`.
//!
//! The instruction table after divan's is the number to compare.

use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_interface_datagrams::{LinkCast, Up as Item, Upward as Up_};
use fictionet_interface_packets::{IpInput, ToIp};

#[allow(dead_code)]
mod stack;

use stack::*;

type Memory = fictionet_engine_ip::Heap<Packets>;

fn main() {
    println!(
        "sizes: up item {} B, owed up {} B, link item {} B, packet {} B",
        size_of::<fictionet_engine_ip::Up<Memory>>(),
        size_of::<Option<fictionet_engine_ip::Owed<Packet<'static>>>>(),
        size_of::<Option<fictionet_engine_ip::FromIp<Memory>>>(),
        size_of::<Packet<'static>>(),
    );
    fictionet_bench_support::main();
}

#[inline(never)]
fn ours_receive(ip: &mut Engine, arriving: Packet<'static>, ipv6: bool) -> (usize, u8) {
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
    ip.from_link(ToIp::Packet(input));
    match ip.take_up() {
        Some(Item::Upward(Up_::Transport { d, .. })) => {
            let bytes = d.received.datagram.bytes;
            let payload = &d.packet.as_ref()[bytes.start..bytes.end];
            (payload.len(), payload[0])
        }
        _ => panic!("delivered"),
    }
}

#[inline(never)]
fn ours_reassemble(ip: &mut Engine, first: Packet<'static>, second: Packet<'static>) -> usize {
    ip.from_link(ToIp::Packet(IpInput::Ipv4 {
        bytes: first,
        link: LinkCast::Unicast,
    }));
    ip.from_link(ToIp::Packet(IpInput::Ipv4 {
        bytes: second,
        link: LinkCast::Unicast,
    }));
    match ip.take_up() {
        Some(Item::Upward(Up_::Transport { d, .. })) => {
            d.received.datagram.bytes.end - d.received.datagram.bytes.start
        }
        _ => panic!("delivered"),
    }
}

// ---------------------------------------------------------------------------
// The rows.

fn receive(bencher: Bencher<'_, '_>, size: usize, ipv6: bool, ours: bool) {
    let payload = data(size);
    let arriving = if ipv6 {
        experiment6(&payload)
    } else {
        experiment4(&payload)
    };
    let family = if ipv6 { "receive6" } else { "receive4" };
    if ours {
        let packets = pool();
        let mut ip = engine(packets);
        assert_eq!(
            ours_receive(&mut ip, packet(packets, arriving), ipv6),
            (size, payload[0])
        );
        Bench::new(bencher)
            .case(format!("{family} fictionet {size}"))
            .items(1)
            .steady_state()
            .run_with(
                || packet(packets, arriving),
                |p| ours_receive(&mut ip, p, ipv6),
            );
    } else {
        let mut s = smol();
        assert_eq!(smol_receive(&mut s, arriving, ipv6), (size, payload[0]));
        Bench::new(bencher)
            .case(format!("{family} smoltcp {size}"))
            .items(1)
            .steady_state()
            .run(|| smol_receive(&mut s, arriving, ipv6));
        assert!(s.wire.sent.is_empty(), "nothing was sent in reply");
    }
}

#[divan::bench(args = SIZES)]
fn receive4_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    receive(bencher, size, false, true);
}

#[divan::bench(args = SIZES)]
fn receive4_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    receive(bencher, size, false, false);
}

#[divan::bench(args = SIZES)]
fn receive6_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    receive(bencher, size, true, true);
}

#[divan::bench(args = SIZES)]
fn receive6_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    receive(bencher, size, true, false);
}

#[divan::bench]
fn reassemble4_fictionet(bencher: Bencher<'_, '_>) {
    let (first, second) = two_fragments();
    let packets = pool();
    let mut ip = engine(packets);
    assert_eq!(
        ours_reassemble(&mut ip, packet(packets, first), packet(packets, second)),
        2800
    );
    Bench::new(bencher)
        .case("reassemble4 fictionet 2800")
        .items(1)
        .steady_state()
        .run_with(
            || (packet(packets, first), packet(packets, second)),
            |(a, b)| ours_reassemble(&mut ip, a, b),
        );
}

#[divan::bench]
fn reassemble4_smoltcp(bencher: Bencher<'_, '_>) {
    let (first, second) = two_fragments();
    let mut s = smol();
    assert_eq!(smol_reassemble(&mut s, first, second), 2800);
    Bench::new(bencher)
        .case("reassemble4 smoltcp 2800")
        .items(1)
        .steady_state()
        .run(|| black_box(smol_reassemble(&mut s, first, second)));
}
