//! `Machines.Calls.NoHangs` (`crates/base/core/verification/proofs/LayerNoHangs.lean`)
//! against the UDP layer, with the measures `udp_no_hangs` states
//! (`UdpLayer/Top/NoHangs.lean`): the calls the statement counts at one
//! time (`prepare` then `emit`, `unsent` or `deferred`; `pull`; the rest
//! poll), driven at random until the layer rests.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_datagrams_with_ports::{
    BindOutcome, BindRequest, FromUdp, SendRequest, ToUdp,
};
use fictionet_layer_udp::{
    Addresses, Arenas, Bootstrap, Config, HostConfig, MIN_RECEIVE_BUFFER, Memory, Meta, Queue,
    Socket, SourceCheck, Udp, layout,
};

type Row = Socket<Vec<Meta>, Vec<u8>>;
struct Heap;
impl Memory for Heap {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<Row>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Acquiring;
}
const CONFIG: Config = Config {
    sockets: 3,
    entries: 4,
    payload_bytes: MIN_RECEIVE_BUFFER,
};
const ME: u32 = 0x0a00_0001;

fn row() -> Row {
    let need = layout(&CONFIG);
    Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
        tx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
    }
}

/// A layer on three rows with the host address `source4` (fixed for the
/// run, as in the states `udp_meets_rfc` relates), ports 53 and 54 bound,
/// port 68 bound and holding the bootstrap permission.
fn made(source4: u32) -> Udp<Heap> {
    let mut u: Udp<Heap> = Udp::new(
        &CONFIG,
        &HostConfig {
            source4,
            size4_max: 1480,
            ..HostConfig::ZERO
        },
        Arenas {
            rows: vec![row(), row(), row()],
            addresses: Addresses::NONE,
        },
    )
    .expect("arenas fit");
    let mut scratch = [0u8; 16];
    for port in [53u16, 54, 68] {
        let bound = u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: None,
                port,
                remote: None,
            }),
            &mut scratch,
        );
        assert!(matches!(
            bound,
            Some(FromUdp::Bound {
                outcome: BindOutcome::Bound(_),
                ..
            })
        ));
    }
    let _ = u.call(0, ToUdp::PermitBootstrap(2), &mut scratch);
    u
}

/// `Σ tx.len` over the rows (`burst`).
fn queued(u: &Udp<Heap>) -> u64 {
    u.rows.iter().map(|r| r.tx.len as u64).sum()
}

/// Datagrams queued that do not wait at `now` (`free`).
fn undeferred(u: &Udp<Heap>, now: u64) -> u64 {
    u.rows
        .iter()
        .map(|r| {
            let waiting = if u.deferred_at == now { r.waiting } else { 0 };
            (r.tx.len - waiting) as u64
        })
        .sum()
}

/// The measure every move at `now` lowers (`udp_no_hangs`'s `ends`):
/// `2 * burst + errs + free`.
fn work(u: &Udp<Heap>, now: u64) -> u64 {
    2 * queued(u) + u64::from(u.send_error.is_some()) + undeferred(u, now)
}

fn run(source4: u32, seed: u64) -> (u64, u64) {
    let rows = CONFIG.sockets as u64;
    let ticks = rows * CONFIG.entries as u64;
    let mut x: u64 = seed;
    let mut rnd = move |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x % n
    };
    let mut worst = 0;
    let mut moves = 0u64;
    let mut u = made(source4);
    let mut scratch = [0u8; 16];
    let mut now = 0u64;
    for _ in 0..2_000 {
        now = match rnd(4) {
            0 => now,
            1 => now + 1,
            2 => now + 1 + rnd(1000),
            _ => rnd(u64::MAX / 2),
        };
        for _ in 0..rnd(4) {
            let (src_port, source, destination) = match rnd(5) {
                0 => (53, None, Address::v4(0x0a00_0002)),
                1 => (54, Some(Address::v4(ME)), Address::v4(0x0a00_0002)),
                2 => (54, Some(Address::v4(0)), Address::v4(0x0a00_0002)),
                3 => (68, Some(Address::v4(0)), Address::v4(0xffff_ffff)),
                _ => (53, None, Address::v4(0x0a00_0002)),
            };
            let _ = u.call(
                now,
                ToUdp::Send(SendRequest {
                    src_port,
                    source,
                    destination,
                    dst_port: 4000,
                    data: if rnd(2) == 0 {
                        &b"xy"[..]
                    } else {
                        &[0u8; 1500][..]
                    },
                    options: &[],
                    ttl: None,
                    tos: None,
                    dont_fragment: false,
                    checksum_off: false,
                }),
                &mut scratch,
            );
        }
        if rnd(8) == 0 {
            u.unblocked();
        }
        let w0 = u.wake();
        assert!(w0 == 0 || w0 >= u64::MAX - 1, "wake {w0}");
        let due_at_start = w0 <= now;
        let mut silent = 0;
        loop {
            moves += 1;
            assert!(moves < 10_000_000, "no end at one time");
            let (before, sbefore) = (work(&u, now), undeferred(&u, now));
            let quiet;
            if let Some(h) = u.prepare(now) {
                match rnd(3) {
                    0 => {
                        let mut out = vec![0u8; h.len];
                        u.emit(now, &mut out);
                        silent = 0;
                    }
                    1 => {
                        u.unsent(now, SendRefusal::NoRoute);
                        silent += 1;
                        assert!(undeferred(&u, now) < sbefore, "unsent kept free");
                    }
                    _ => {
                        u.deferred(now);
                        silent += 1;
                        assert!(undeferred(&u, now) < sbefore, "deferred kept free");
                    }
                }
                quiet = false;
            } else {
                match u.pull(now) {
                    Pulled::Nothing => {
                        let w = u.wake();
                        assert!(w == 0 || w >= u64::MAX - 1, "wake {w}");
                        if w <= now && w != u64::MAX {
                            silent += 1;
                            assert!(undeferred(&u, now) < sbefore, "rest kept free");
                            quiet = false;
                        } else {
                            if due_at_start {
                                assert!(w >= u64::MAX - 1, "due, rested with wake {w}");
                            }
                            quiet = true;
                        }
                    }
                    Pulled::Taken => panic!("UDP's pull never answers Taken"),
                    Pulled::Up(_) => {
                        silent = 0;
                        quiet = false;
                    }
                }
            }
            if quiet {
                break;
            }
            assert!(work(&u, now) < before, "a move kept work at {now}");
            worst = worst.max(silent);
            assert!(
                silent <= ticks,
                "{silent} silent moves at {now} (bound {ticks})"
            );
        }
    }
    (worst, moves)
}

#[test]
fn every_move_at_one_time_lowers_the_measures() {
    for (source4, seed) in [
        (ME, 0x9e37_79b9_7f4a_7c15),
        (0, 0x2545_f491_4f6c_dd1d),
        (ME, 7),
        (0, 11),
    ] {
        let (worst, moves) = run(source4, seed);
        println!("source4 {source4:#x}: worst silent run {worst} (bound 12) over {moves} moves");
    }
}

/// A layer on `n` rows, each bound to its own port (1000 + k).
fn made_n(n: usize) -> Udp<Heap> {
    let config = Config {
        sockets: n,
        entries: 4,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let need = layout(&config);
    let row_n = || Socket {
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
    let mut u: Udp<Heap> = Udp::new(
        &config,
        &HostConfig {
            source4: ME,
            size4_max: 1480,
            ..HostConfig::ZERO
        },
        Arenas {
            rows: (0..n).map(|_| row_n()).collect(),
            addresses: Addresses::NONE,
        },
    )
    .expect("arenas fit");
    let mut scratch = [0u8; 16];
    for k in 0..n {
        let bound = u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: None,
                port: 1000 + k as u16,
                remote: None,
            }),
            &mut scratch,
        );
        assert!(matches!(
            bound,
            Some(FromUdp::Bound {
                outcome: BindOutcome::Bound(_),
                ..
            })
        ));
    }
    u
}

/// At one time UDP asks for each queued datagram exactly once, whether the
/// layer below refuses or defers (0: always "never", 1: always "later", 2: at
/// random, 3: "later" until the last datagram, then "never"). So no silent
/// run is longer than the number of datagrams queued.
#[test]
fn worst_silent_run_with_every_row_queued() {
    for n in [3usize, 16] {
        let mut worst = 0u64;
        let mut by_policy = [0u64; 4];
        for seed in 1..=300u64 {
            let mut x: u64 = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
            let mut rnd = move |m: u64| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x % m
            };
            let mut u = made_n(n);
            let mut scratch = [0u8; 16];
            let mut now = 1u64;
            let mut host = 0x0a00_0100;
            for _ in 0..40 {
                for k in 0..n {
                    for _ in 0..(1 + rnd(3)) {
                        host += 1;
                        let _ = u.call(
                            now,
                            ToUdp::Send(SendRequest {
                                src_port: 1000 + k as u16,
                                source: None,
                                destination: Address::v4(host),
                                dst_port: 4000,
                                data: &b"xy"[..],
                                options: &[],
                                ttl: None,
                                tos: None,
                                dont_fragment: false,
                                checksum_off: false,
                            }),
                            &mut scratch,
                        );
                    }
                }
                if rnd(2) == 0 {
                    u.unblocked();
                }
                let policy = rnd(4);
                let bound = queued(&u);
                let mut left: Vec<Address> = u
                    .rows
                    .iter()
                    .flat_map(|r| (0..r.tx.len).map(|i| r.tx.at(i).unwrap().remote))
                    .collect();
                let (mut silent, mut run_worst) = (0u64, 0u64);
                for _ in 0..100_000 {
                    if let Some(h) = u.prepare(now) {
                        let asked = left.iter().position(|to| *to == h.requested.destination);
                        left.swap_remove(asked.expect("a datagram is asked for once"));
                        let answer = match policy {
                            0 => 0,
                            1 => 1,
                            2 => rnd(3),
                            _ => {
                                if silent + 1 >= bound {
                                    0
                                } else {
                                    1
                                }
                            }
                        };
                        match answer {
                            0 => {
                                u.unsent(now, SendRefusal::NoRoute);
                                silent += 1;
                            }
                            1 => {
                                u.deferred(now);
                                silent += 1;
                            }
                            _ => {
                                let mut out = vec![0u8; h.len];
                                u.emit(now, &mut out);
                                silent = 0;
                            }
                        }
                        run_worst = run_worst.max(silent);
                    } else {
                        match u.pull(now) {
                            Pulled::Nothing => {
                                if u.wake() <= now {
                                    silent += 1;
                                    run_worst = run_worst.max(silent);
                                    continue;
                                }
                                break;
                            }
                            Pulled::Up(_) => silent = 0,
                            Pulled::Taken => panic!("UDP's pull never answers Taken"),
                        }
                    }
                }
                assert!(left.is_empty(), "never asked for: {left:?}");
                assert!(run_worst <= bound);
                by_policy[policy as usize] = by_policy[policy as usize].max(run_worst);
                worst = worst.max(run_worst);
                now += 1 + rnd(3);
            }
        }
        println!(
            "rows {n}: worst silent run {worst} (never {}, later {}, random {}, later then never {})",
            by_policy[0], by_policy[1], by_policy[2], by_policy[3]
        );
    }
}
