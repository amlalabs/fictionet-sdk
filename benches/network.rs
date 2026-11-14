use divan::{
    Bencher,
    counter::{BytesCount, ItemsCount},
};
use fictionet::fabric;
use fictionet::prelude::*;
use fictionet::stdlib::network::Direction;
use fictionet::stdlib::network::net::{Fabric, Role, Router};
use fictionet::stdlib::network::route::Prefix;
use fictionet::stdlib::{
    self,
    network::{ip, tcp},
};
use fictionet::{Cx, End, Packet, pair};
use fictionet_test_support::bench::World;
use std::future::poll_fn;
use std::net::Ipv4Addr;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::task::Poll;

#[global_allocator]
static ALLOC: divan::AllocProfiler = divan::AllocProfiler::system();

fn main() {
    divan::main();
}

#[divan::bench(args = [20, 64, 1500, 65535])]
fn checksum(bencher: Bencher, len: usize) {
    let bytes = vec![0xa5; len];
    bencher
        .counter(BytesCount::new(len))
        .bench(|| ip::checksum(divan::black_box(&bytes)));
}

#[divan::bench(args = [(1, 32 << 20), (10, 4 << 20), (100, 1 << 20)], sample_count = 3, sample_size = 1)]
fn tcp(bencher: Bencher, case: (usize, usize)) {
    bulk(bencher, Topology::Direct, case.0, 0, case.1, None);
}

#[divan::bench(args = [(1, 32 << 20), (10, 4 << 20), (100, 1 << 20)], sample_count = 3, sample_size = 1)]
fn path(bencher: Bencher, case: (usize, usize)) {
    bulk(bencher, Topology::Path, case.0, 0, case.1, None);
}

#[divan::bench(args = [0, 99], sample_count = 3, sample_size = 1)]
fn idle(bencher: Bencher, idle: usize) {
    bulk(bencher, Topology::Direct, 1, idle, 32 << 20, None);
}

#[divan::bench(args = [
    (10, 1, 16 << 20, None), (10, 1, 16 << 20, Some(1 << 20)),
    (50, 1, 8 << 20, None), (50, 1, 8 << 20, Some(1 << 20)),
    (10, 10, 4 << 20, None), (10, 10, 4 << 20, Some(1 << 20)),
], sample_count = 3, sample_size = 1)]
fn delay(bencher: Bencher, case: (u64, usize, usize, Option<usize>)) {
    bulk(bencher, Topology::Delay(case.0), case.1, 0, case.2, case.3);
}

fn bulk(
    bencher: Bencher,
    topology: Topology,
    flows: usize,
    idle: usize,
    per_flow: usize,
    buffer: Option<usize>,
) {
    let packets = Arc::new(Mutex::new(None));
    bencher
        .counter(BytesCount::new(flows * per_flow))
        .with_inputs(|| {
            tcp_bulk(
                topology,
                flows,
                idle,
                per_flow,
                TcpOpts { buffer },
                packets.clone(),
            )
        })
        .bench_local_values(World::measure);
    if let Some((sent, lost)) = *packets.lock().unwrap() {
        eprintln!("last transfer: packets sent={sent}, packets lost={lost}");
    }
}

mod sched {
    use super::*;

    #[divan::bench(sample_count = 3, sample_size = 1)]
    fn packet_round_trips(bencher: Bencher) {
        bencher
            .counter(ItemsCount::new(500_000_u64))
            .with_inputs(|| ping_pong(500_000))
            .bench_local_values(World::measure);
    }

    #[divan::bench(sample_count = 3, sample_size = 1)]
    fn tcp_round_trips(bencher: Bencher) {
        bencher
            .counter(ItemsCount::new(10_000_u64))
            .with_inputs(|| tcp_exchanges(10_000, false))
            .bench_local_values(World::measure);
    }

    #[divan::bench(args = [0, 300], sample_count = 3, sample_size = 1)]
    fn routed_packet_round_trips(bencher: Bencher, quiet: u32) {
        bencher
            .counter(ItemsCount::new(200_000_u64))
            .with_inputs(|| routed_ping_pong(200_000, quiet))
            .bench_local_values(World::measure);
    }

    #[divan::bench(sample_count = 3, sample_size = 1)]
    fn routed_tcp_round_trips(bencher: Bencher) {
        bencher
            .counter(ItemsCount::new(10_000_u64))
            .with_inputs(|| tcp_exchanges(10_000, true))
            .bench_local_values(World::measure);
    }
}

/// Starts a fabric with one router, and wires each of `routes` to it.
fn router(fcx: &Cx, routes: Vec<(Prefix, End)>) {
    let mut fabric = Fabric::new();
    let router = fabric.add(Router::new());
    let fabric = fabric::start(fcx, fabric);
    for (prefix, end) in routes {
        fabric::wire(fcx, fabric, router, end, Role::Route(vec![prefix]));
    }
}

/// A host route for `addr`.
fn host(addr: Ipv4Addr) -> Prefix {
    Prefix {
        addr: addr.into(),
        len: 32,
    }
}

/// Two ends joined through a router, at 10.0.0.1 and 10.0.0.2, beside
/// `quiet` more routed hosts that send nothing, and the ends of those.
fn routed(fcx: &Cx, quiet: u32) -> (End, End, Box<dyn Send>) {
    let (a, ar) = pair();
    let (br, b) = pair();
    let mut routes = vec![
        (host(Ipv4Addr::new(10, 0, 0, 1)), ar),
        (host(Ipv4Addr::new(10, 0, 0, 2)), br),
    ];
    let mut kept = Vec::new();
    for n in 0..quiet {
        let (r, h) = pair();
        routes.push((host(Ipv4Addr::from(0x0a01_0000 + n)), r));
        kept.push(h);
    }
    router(fcx, routes);
    (a, b, Box::new(kept))
}

/// Sends one IPv4 packet from 10.0.0.1 to 10.0.0.2 and back `n` times
/// through a router, the echo swapping its addresses.
fn routed_ping_pong(n: usize, quiet: u32) -> World {
    let options = fictionet::Seed::from_u64(1);
    World::with_options(options, move |fcx, checkpoint| async move {
        let (mut a, mut b, _quiet) = routed(&fcx, quiet);
        let echo = fcx.spawn(move |fcx| async move {
            for _ in 0..n {
                let p = fcx.recv(&mut b).await?;
                let back = ip::packet("10.0.0.2".parse()?, "10.0.0.1".parse()?, 253, &p[20..]);
                b.send(back);
            }
            Ok(())
        });
        let mut p = ip::packet("10.0.0.1".parse()?, "10.0.0.2".parse()?, 253, &[0x5a; 1480]);
        checkpoint.wait().await;
        for _ in 0..n {
            a.send(p.clone());
            let back = fcx.recv(&mut a).await?;
            assert_eq!(back.len(), p.len());
            p = ip::packet("10.0.0.1".parse()?, "10.0.0.2".parse()?, 253, &back[20..]);
        }
        echo.join(&fcx).await?;
        checkpoint.wait().await;
        fcx.cancel();
        Ok(())
    })
}

mod memory {
    use super::*;

    #[divan::bench(sample_count = 3, sample_size = 1)]
    fn delay(bencher: Bencher) {
        measure(bencher, true);
    }

    #[divan::bench(sample_count = 3, sample_size = 1)]
    fn bottleneck(bencher: Bencher) {
        measure(bencher, false);
    }

    fn measure(bencher: Bencher, delayed: bool) {
        let kept = Arc::new(Mutex::new(None));
        bencher
            .counter(BytesCount::new(40_000_u64 * 1500))
            .counter(ItemsCount::new(40_000_u64))
            .with_inputs(|| unread(delayed, 40_000, kept.clone()))
            .bench_local_values(World::measure);
        if let Some(kept) = *kept.lock().unwrap() {
            eprintln!(
                "last unread link: packets sent=40000, payload bytes=60000000, packets in unread end={kept}"
            );
        }
    }
}

/// Packets counted at one TCP endpoint's interface: what it sent into the
/// network, and what the network delivered to it.
#[derive(Default)]
struct Counts {
    sent: AtomicU64,
    delivered: AtomicU64,
}

/// An end in place of `inner` that counts into `counts` every packet the
/// endpoint on it sends and every packet the network delivers to it.
fn counted(fcx: &Cx, inner: End, counts: Arc<Counts>) -> End {
    stdlib::network::filter(fcx, inner, move |_, direction, _| {
        match direction {
            Direction::FromInner => counts.delivered.fetch_add(1, Ordering::Relaxed),
            Direction::ToInner => counts.sent.fetch_add(1, Ordering::Relaxed),
        };
        true
    })
}

#[derive(Clone, Copy)]
enum Topology {
    /// The two endpoints share one pair.
    Direct,
    /// A protocol split at each endpoint, and a router between them, as
    /// `Sites` builds for each machine.
    Path,
    /// A `delay` of this many milliseconds each way, on one pair.
    Delay(u64),
}

/// TCP options for both endpoints of a run: the buffer size per
/// connection, or the default.
#[derive(Clone, Copy)]
struct TcpOpts {
    buffer: Option<usize>,
}

fn endpoint(fcx: &Cx, inner: End, addr: &str, opts: TcpOpts) -> tcp::Endpoint {
    let addr = addr.parse().unwrap();
    match opts.buffer {
        None => tcp::endpoint(fcx, inner, addr),
        Some(b) => tcp::endpoint_with(fcx, inner, addr, tcp::Options::default().buffer(b)),
    }
}

/// Moves `per_flow` bytes on each of `flows` connections at once, from the
/// endpoint at 10.0.0.2 to the one at 10.0.0.1, and checks every byte.
/// `idle` more connections stay open and quiet the whole time.
fn tcp_bulk(
    topology: Topology,
    flows: usize,
    idle: usize,
    per_flow: usize,
    opts: TcpOpts,
    result: Arc<Mutex<Option<(u64, u64)>>>,
) -> World {
    World::new(move |fcx, checkpoint| async move {
        let (a, b, _keep): (End, End, Vec<Box<dyn Send>>) = match topology {
            Topology::Direct => {
                let (a, b) = pair();
                (a, b, Vec::new())
            }
            Topology::Delay(ms) => {
                let (a, b) = pair();
                let b = fictionet_test_support::link(
                    &fcx,
                    stdlib::network::Shaper::delay(fictionet::time::ms(ms)),
                    b,
                );
                (a, b, Vec::new())
            }
            Topology::Path => {
                let (a, ar) = pair();
                let (br, b) = pair();
                router(
                    &fcx,
                    vec![
                        (host(Ipv4Addr::new(10, 0, 0, 1)), ar),
                        (host(Ipv4Addr::new(10, 0, 0, 2)), br),
                    ],
                );
                let (a, u1, i1, o1) = ip::split_protocols(&fcx, a);
                let (b, u2, i2, o2) = ip::split_protocols(&fcx, b);
                (
                    a,
                    b,
                    vec![
                        Box::new(u1),
                        Box::new(i1),
                        Box::new(o1),
                        Box::new(u2),
                        Box::new(i2),
                        Box::new(o2),
                    ],
                )
            }
        };
        let (ca, cb) = (Arc::new(Counts::default()), Arc::new(Counts::default()));
        let client = endpoint(&fcx, counted(&fcx, a, ca.clone()), "10.0.0.1", opts);
        let server = endpoint(&fcx, counted(&fcx, b, cb.clone()), "10.0.0.2", opts);
        let mut listener = server.listen(80)?;
        let mut conns = Vec::new();
        for _ in 0..flows + idle {
            let c = fcx.run(client.connect(&fcx, "10.0.0.2:80".parse()?)).await?;
            let s = fcx.run(listener.accept(&fcx)).await?;
            conns.push((c, s));
        }
        let quiet = conns.split_off(flows);
        let sent0 = ca.sent.load(Ordering::Relaxed) + cb.sent.load(Ordering::Relaxed);
        let got0 = ca.delivered.load(Ordering::Relaxed) + cb.delivered.load(Ordering::Relaxed);
        checkpoint.wait().await;
        let mut joins = Vec::new();
        for (mut c, mut s) in conns {
            joins.push(fcx.spawn(move |fcx| async move {
                let buf = vec![0x5a; 65536];
                let mut left = per_flow;
                while left > 0 {
                    let n = left.min(buf.len());
                    fcx.until_cancelled(s.write_all(&buf[..n])).await?;
                    left -= n;
                }
                // Wait for the reader's one-byte "done", so the writer's
                // side stays open until every byte has arrived.
                let mut done = [0];
                c_read_exact(&fcx, &mut s, &mut done).await?;
                Ok(())
            }));
            joins.push(fcx.spawn(move |fcx| async move {
                let mut buf = vec![0; 65536];
                let mut left = per_flow;
                while left > 0 {
                    let n = left.min(buf.len());
                    c_read_exact(&fcx, &mut c, &mut buf[..n]).await?;
                    assert!(
                        buf[..n].iter().all(|&v| v == 0x5a),
                        "TCP delivered the wrong bytes"
                    );
                    left -= n;
                }
                fcx.until_cancelled(c.write_all(&[1])).await?;
                Ok(())
            }));
        }
        for j in joins {
            j.join(&fcx).await?;
        }
        checkpoint.wait().await;
        // Let the last ACKs and FINs land before counting what was lost.
        fcx.sleep(fictionet::time::ms(200)).await?;
        let sent = ca.sent.load(Ordering::Relaxed) + cb.sent.load(Ordering::Relaxed) - sent0;
        let got =
            ca.delivered.load(Ordering::Relaxed) + cb.delivered.load(Ordering::Relaxed) - got0;
        *result.lock().unwrap() = Some((sent, sent.saturating_sub(got)));
        drop(quiet);
        fcx.cancel();
        Ok(())
    })
}

async fn c_read_exact(fcx: &Cx, c: &mut tcp::TcpConnection, buf: &mut [u8]) -> fictionet::Result {
    let mut at = 0;
    while at < buf.len() {
        let n = fcx.until_cancelled(c.read(&mut buf[at..])).await?;
        assert!(n > 0, "the connection ended early");
        at += n;
    }
    Ok(())
}

/// Sends one packet back and forth `n` times between the world and an echo
/// task, reusing its buffer.
fn ping_pong(n: usize) -> World {
    let options = fictionet::Seed::from_u64(1);
    World::with_options(options, move |fcx, checkpoint| async move {
        let (mut a, mut b) = pair();
        let echo = fcx.spawn(move |fcx| async move {
            for _ in 0..n {
                let p = fcx.recv(&mut b).await?;
                b.send(p);
            }
            Ok(())
        });
        let mut p = Packet::new(vec![0x45; 1500]);
        checkpoint.wait().await;
        for _ in 0..n {
            a.send(p);
            p = fcx.recv(&mut a).await?;
        }
        echo.join(&fcx).await?;
        checkpoint.wait().await;
        fcx.cancel();
        Ok(())
    })
}

/// `n` sequential 64-byte requests and replies on one TCP connection,
/// through a router when `through_router`.
fn tcp_exchanges(n: usize, through_router: bool) -> World {
    World::new(move |fcx, checkpoint| async move {
        let (a, b, _router) = if through_router {
            routed(&fcx, 0)
        } else {
            let (a, b) = pair();
            (a, b, Box::new(()) as Box<dyn Send>)
        };
        let client = tcp::endpoint(&fcx, a, "10.0.0.1".parse()?);
        let server = tcp::endpoint(&fcx, b, "10.0.0.2".parse()?);
        let mut listener = server.listen(80)?;
        let mut c = fcx.run(client.connect(&fcx, "10.0.0.2:80".parse()?)).await?;
        let mut s = fcx.run(listener.accept(&fcx)).await?;
        let echo = fcx.spawn(move |fcx| async move {
            let mut buf = [0; 64];
            for _ in 0..n {
                c_read_exact(&fcx, &mut s, &mut buf).await?;
                fcx.until_cancelled(s.write_all(&buf)).await?;
            }
            Ok(())
        });
        let mut buf = [0; 64];
        checkpoint.wait().await;
        for _ in 0..n {
            fcx.until_cancelled(c.write_all(&[0x5a; 64])).await?;
            c_read_exact(&fcx, &mut c, &mut buf).await?;
        }
        echo.join(&fcx).await?;
        checkpoint.wait().await;
        fcx.cancel();
        Ok(())
    })
}

fn unread(delayed: bool, n: usize, result: Arc<Mutex<Option<u64>>>) -> World {
    World::new(move |fcx, checkpoint| async move {
        let (mut a, b) = pair();
        let mut far = if delayed {
            fictionet_test_support::link(
                &fcx,
                stdlib::network::Shaper::delay(fictionet::time::ms(60_000)),
                b,
            )
        } else {
            fictionet_test_support::link(
                &fcx,
                stdlib::network::Shaper::bottleneck(1_000_000_000_000, 64),
                b,
            )
        };
        checkpoint.wait().await;
        for i in 0..n {
            a.send(Packet::new(vec![0x45; 1500]));
            if i % 32 == 31 {
                fcx.yield_now().await?;
            }
        }
        // Give the link's task turns to take every packet from its input.
        for _ in 0..1000 {
            fcx.yield_now().await?;
        }
        checkpoint.wait().await;
        // Count what the bottleneck released into its output. A delay
        // releases nothing within the run.
        let mut kept = 0;
        while let Poll::Ready(Ok(_)) = poll_fn(|t| Poll::Ready(fcx.poll_recv(&mut far, t))).await {
            kept += 1;
        }
        *result.lock().unwrap() = Some(kept);
        fcx.cancel();
        Ok(())
    })
}
