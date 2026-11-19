//! The whole stack, per application message, at sizes from 1 octet up.
//! One call is one message delivered and checked: an HTTP/1 exchange whose
//! request (upload) or response (download) carries the message, or one
//! UDP datagram from host A's application to host B's, to the guest, or
//! from the guest. See the crate docs for the layers each path covers.
//!
//! After divan's table and the instruction table, a third table splits a
//! message's instructions by layer. It comes from a separate run in which
//! each layer counts its own instructions; what no layer ran is the
//! composition (core's stack and its settle loop) and this benchmark's
//! world and applications.

use std::sync::Mutex;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_stack_bench::{datagram, stream, toggle_cost};

fn main() {
    fictionet_bench_support::main();
    let rows = LAYERS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if rows.is_empty() {
        return;
    }
    println!();
    println!(
        "Instructions per message by layer ({}, both hosts):",
        fictionet_bench_support::Counter::WHAT
    );
    for row in rows.iter() {
        println!("  {row}");
    }
}

static LAYERS: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// Messages the per-layer run sends: enough that setup is lost in them.
fn messages(size: usize) -> u32 {
    u32::try_from((4_000_000 / (size + 1000)).clamp(20, 2000)).expect("at most 2000")
}

/// Allocations per message, as a ratio.
#[allow(
    clippy::cast_precision_loss,
    reason = "allocation counts of one run stay far below 2^52"
)]
fn per_message(made: u64, messages: u32) -> f64 {
    made as f64 / f64::from(messages)
}

fn testing() -> bool {
    !std::env::args().any(|argument| argument == "--bench")
}

fn record(row: String) {
    LAYERS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .push(row);
}

fn http1(bencher: Bencher<'_, '_>, size: usize, way: stream::Way, name: &str) {
    // Every octet checked, before timing.
    let mut verified = stream::World::new(size, way, false);
    verified.verify = true;
    for _ in 0..3 {
        verified.exchange();
    }
    assert!(verified.intact && verified.delivered == 3 * size as u64);
    verified.check();
    // Each layer's share, from a world that counts.
    if !testing()
        && let Some(toggle) = toggle_cost()
    {
        let mut counted = stream::World::new(size, way, true);
        let n = messages(size);
        for _ in 0..n {
            counted.exchange();
        }
        assert!(counted.intact && counted.delivered == u64::from(n) * size as u64);
        if let Some((http1, end)) = counted.shares(toggle) {
            record(format!(
                "http1 {name} {size:>6}: HTTP/1 engines {:>10.0}, stream ends and pipe {:>10.0}",
                http1 / f64::from(n),
                end / f64::from(n)
            ));
        }
        if let Some((http1, end)) = counted.allocation_shares() {
            record(format!(
                "http1 {name} {size:>6}: allocations per message: HTTP/1 engines {:.2}, stream ends and pipe {:.2}",
                per_message(http1, n),
                per_message(end, n)
            ));
        }
    }
    let mut world = stream::World::new(size, way, false);
    let calls = Bench::new(bencher)
        .case(format!("{name} {size}"))
        .bytes(size)
        .run(|| world.exchange());
    assert_eq!(world.done, calls, "every exchange ended");
    assert_eq!(
        world.delivered,
        calls * size as u64,
        "every body octet arrived"
    );
    assert!(world.intact, "every body octet was the one sent");
    world.check();
}

/// An HTTP/1 request carrying the message to the server's application.
#[divan::bench(args = [1, 64, 1460, 16384, 65536])]
fn http1_upload(bencher: Bencher<'_, '_>, size: usize) {
    http1(bencher, size, stream::Way::Upload, "upload");
}

/// An HTTP/1 response carrying the message to the client's application.
#[divan::bench(args = [1, 64, 1460, 16384, 65536])]
fn http1_download(bencher: Bencher<'_, '_>, size: usize) {
    http1(bencher, size, stream::Way::Download, "download");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Route {
    HostToHost,
    HostToGuest,
    GuestToHost,
}

fn send(world: &mut datagram::World, route: Route, frame: &[u8]) {
    match route {
        Route::HostToHost => world.a_to_b(),
        Route::HostToGuest => {
            world.a_to_guest();
            world.frames.pop_front();
        }
        Route::GuestToHost => world.guest_to_a(frame),
    }
}

fn udp(bencher: Bencher<'_, '_>, size: usize, route: Route, name: &str) {
    // The whole path checked, before timing.
    let mut verified = datagram::World::new(size, false);
    // Only the guest sends frames; a host-to-host datagram may not fit one.
    let frame = if route == Route::GuestToHost {
        verified.guest_frame()
    } else {
        Vec::new()
    };
    match route {
        Route::HostToHost => verified.a_to_b(),
        Route::HostToGuest => {
            verified.a_to_guest();
            let sent = verified.frames.pop_front().expect("a frame for the guest");
            verified.check_frame(&sent);
        }
        Route::GuestToHost => verified.guest_to_a(&frame),
    }
    assert!(verified.intact && verified.dropped == 0);
    if route != Route::HostToGuest {
        assert_eq!(verified.octets, size as u64);
    }
    if !testing()
        && let Some(toggle) = toggle_cost()
    {
        let mut counted = datagram::World::new(size, true);
        let n = messages(size);
        for _ in 0..n {
            send(&mut counted, route, &frame);
        }
        assert!(counted.intact && counted.dropped == 0);
        if let Some(shares) = counted.shares(toggle) {
            let per = |work: f64| work / f64::from(n);
            record(format!(
                "udp {name} {size:>6}: UDP {:>8.0}, IPv4 stand-in {:>8.0}, network {:>8.0}, link {:>8.0}",
                per(shares.udp),
                per(shares.ip),
                per(shares.network),
                per(shares.link)
            ));
        }
        if let Some([udp, ip, network, link]) = counted.allocation_shares() {
            let per = |made: u64| per_message(made, n);
            record(format!(
                "udp {name} {size:>6}: allocations per message: UDP {:.2}, IPv4 stand-in {:.2}, network {:.2}, link {:.2}",
                per(udp),
                per(ip),
                per(network),
                per(link)
            ));
        }
    }
    let mut world = datagram::World::new(size, false);
    let calls = Bench::new(bencher)
        .case(format!("{name} {size}"))
        .bytes(size)
        .run(|| send(&mut world, route, &frame));
    assert!(world.intact, "every datagram held the data sent");
    assert_eq!(world.dropped, 0, "the network dropped nothing");
    if route != Route::HostToGuest {
        assert_eq!(world.received, calls, "every datagram arrived");
        assert_eq!(world.octets, calls * size as u64);
    }
}

/// A datagram from host A's application to host B's, across the network.
/// IPv4 carries up to 65515 octets of UDP data in one packet, and nothing
/// here fragments, so the largest size goes as one packet.
#[divan::bench(args = [1, 64, 1460, 16384])]
fn udp_host_to_host(bencher: Bencher<'_, '_>, size: usize) {
    udp(bencher, size, Route::HostToHost, "host to host");
}

/// A datagram from host A's application to the guest, in one Ethernet
/// frame: at most 1472 octets of UDP data.
#[divan::bench(args = [1, 64, 1460])]
fn udp_host_to_guest(bencher: Bencher<'_, '_>, size: usize) {
    udp(bencher, size, Route::HostToGuest, "host to guest");
}

/// A datagram the guest sends in one Ethernet frame, to host A's
/// application.
#[divan::bench(args = [1, 64, 1460])]
fn udp_guest_to_host(bencher: Bencher<'_, '_>, size: usize) {
    udp(bencher, size, Route::GuestToHost, "guest to host");
}
