//! The settings sweep.
//!
//! Every setting a TCP socket takes, not one default: buffer sizes (from
//! under one segment to a scaled window), timestamps, Nagle, the delayed
//! ACK, the congestion controller, keep-alives, the hop limit, and IPv4 or
//! IPv6.
//!
//! In-process, every combination runs (the full product) on traffic
//! scenarios that exercise the whole data path; against Linux, a set of
//! combinations that holds every pair of settings at least once (pairwise
//! coverage), each with a different Linux option set (timestamps, SACK,
//! window scaling off and on).

use std::thread;

use crate::scenarios::{self, Scenario};
use crate::stack::{AckDelay, Congestion, TcpOptions};
use crate::suite::{self, Cell, Options, Pairing};

/// One combination of settings, applied to both ends' sockets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Setting {
    /// Receive and send buffer, octets.
    pub buffer: usize,
    /// RFC 7323 timestamps offered.
    pub timestamps: bool,
    /// Nagle's algorithm.
    pub nagle: bool,
    /// The delayed ACK.
    pub ack_delay: AckDelay,
    /// The congestion controller.
    pub congestion: Congestion,
    /// The keep-alive interval.
    pub keep_alive_ms: Option<u64>,
    /// The hop limit.
    pub hop_limit: Option<u8>,
    /// IPv6 (else IPv4).
    pub v6: bool,
}

const BUFFERS: [usize; 4] = [1024, 4096, 65535, 1 << 20];
const ACK_DELAYS: [AckDelay; 3] = [AckDelay::Default, AckDelay::Off, AckDelay::Ms(200)];
const CONGESTION: [Congestion; 2] = [Congestion::Reno, Congestion::Cubic];
const KEEP_ALIVES: [Option<u64>; 2] = [None, Some(1000)];
const HOP_LIMITS: [Option<u8>; 2] = [None, Some(1)];
const BOOLS: [bool; 2] = [false, true];

/// Every combination: the full product of the settings above.
#[must_use]
pub fn every_setting() -> Vec<Setting> {
    let mut all = Vec::new();
    for buffer in BUFFERS {
        for timestamps in BOOLS {
            for nagle in BOOLS {
                for ack_delay in ACK_DELAYS {
                    for congestion in CONGESTION {
                        for keep_alive_ms in KEEP_ALIVES {
                            for hop_limit in HOP_LIMITS {
                                for v6 in BOOLS {
                                    all.push(Setting {
                                        buffer,
                                        timestamps,
                                        nagle,
                                        ack_delay,
                                        congestion,
                                        keep_alive_ms,
                                        hop_limit,
                                        v6,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    all
}

/// The settings' values as small numbers, one per axis, for coverage.
fn axes(s: &Setting) -> [usize; 8] {
    [
        BUFFERS.iter().position(|b| *b == s.buffer).unwrap_or(0),
        usize::from(s.timestamps),
        usize::from(s.nagle),
        ACK_DELAYS
            .iter()
            .position(|a| *a == s.ack_delay)
            .unwrap_or(0),
        CONGESTION
            .iter()
            .position(|c| *c == s.congestion)
            .unwrap_or(0),
        usize::from(s.keep_alive_ms.is_some()),
        usize::from(s.hop_limit.is_some()),
        usize::from(s.v6),
    ]
}

fn pairs(s: &Setting) -> Vec<(usize, usize, usize, usize)> {
    let a = axes(s);
    let mut out = Vec::new();
    for i in 0..a.len() {
        for j in i + 1..a.len() {
            out.push((i, a[i], j, a[j]));
        }
    }
    out
}

/// A few settings that, together, hold every pair of values of every two
/// settings (greedy pairwise coverage over [`every_setting`]).
#[must_use]
pub fn pairwise_settings() -> Vec<Setting> {
    let all = every_setting();
    let mut uncovered: Vec<_> = all.iter().flat_map(pairs).collect();
    uncovered.sort_unstable();
    uncovered.dedup();
    let mut chosen = Vec::new();
    while !uncovered.is_empty() {
        let best = all
            .iter()
            .max_by_key(|s| pairs(s).iter().filter(|p| uncovered.contains(p)).count());
        let Some(best) = best else { break };
        let covered = pairs(best);
        uncovered.retain(|p| !covered.contains(p));
        chosen.push(*best);
    }
    chosen
}

/// A short name for the setting.
#[must_use]
pub fn label(s: &Setting) -> String {
    format!(
        "buf{} ts{} nagle{} ack{} {} ka{} hl{} {}",
        s.buffer,
        u8::from(s.timestamps),
        u8::from(s.nagle),
        match s.ack_delay {
            AckDelay::Default => "default".into(),
            AckDelay::Off => "off".into(),
            AckDelay::Ms(ms) => ms.to_string(),
        },
        match s.congestion {
            Congestion::Reno => "reno",
            Congestion::Cubic => "cubic",
        },
        u8::from(s.keep_alive_ms.is_some()),
        s.hop_limit
            .map_or_else(|| "default".into(), |h| h.to_string()),
        if s.v6 { "v6" } else { "v4" }
    )
}

const fn socket(base: TcpOptions, s: &Setting) -> TcpOptions {
    TcpOptions {
        rx_bytes: s.buffer,
        tx_bytes: s.buffer,
        timestamps: s.timestamps,
        nagle: s.nagle,
        keep_alive_ms: s.keep_alive_ms,
        ack_delay: s.ack_delay,
        congestion: s.congestion,
        hop_limit: s.hop_limit,
        ..base
    }
}

/// `base` with `setting` on both ends.
#[must_use]
pub fn apply(base: &Scenario, setting: &Setting) -> Scenario {
    let mut s = base.clone();
    s.name = format!("cfg:{} {}", base.name, label(setting));
    s.subject_tcp = socket(base.subject_tcp, setting);
    s.peer_tcp = socket(base.peer_tcp, setting);
    s.v6 = setting.v6;
    s.ttl = Some(setting.hop_limit.unwrap_or(64));
    // A 1024-octet window with a 200 ms delayed ACK moves a few KB/s: give
    // every setting time to finish, so a slow one is not called a hang.
    s.limit_ms = 120_000;
    s
}

/// The traffic the settings run under: both directions at once over a
/// link that loses, duplicates and reorders; a gap in what arrives; a
/// half close; a closed window.
fn bases() -> Vec<Scenario> {
    let wanted = [
        "duplex-all-impairments",
        "duplex-gap-in",
        "half-close-subject-first",
        "zero-window-sim",
    ];
    scenarios::all()
        .into_iter()
        .filter(|s| wanted.contains(&s.name.as_str()))
        .collect()
}

/// Linux's own settings, one set per run in turn.
const LINUX_SETS: [[(&str, &str); 3]; 4] = [
    [
        ("net/ipv4/tcp_timestamps", "1"),
        ("net/ipv4/tcp_sack", "1"),
        ("net/ipv4/tcp_window_scaling", "1"),
    ],
    [
        ("net/ipv4/tcp_timestamps", "0"),
        ("net/ipv4/tcp_sack", "0"),
        ("net/ipv4/tcp_window_scaling", "1"),
    ],
    [
        ("net/ipv4/tcp_timestamps", "1"),
        ("net/ipv4/tcp_sack", "0"),
        ("net/ipv4/tcp_window_scaling", "0"),
    ],
    [
        ("net/ipv4/tcp_timestamps", "0"),
        ("net/ipv4/tcp_sack", "1"),
        ("net/ipv4/tcp_window_scaling", "0"),
    ],
];

/// Runs the full product in-process, both ways round with smoltcp, split
/// over `threads` threads per pairing.
#[must_use]
pub fn run_sim(options: &Options, threads: usize) -> Vec<Cell> {
    let list: Vec<Scenario> = bases()
        .iter()
        .flat_map(|b| every_setting().into_iter().map(move |s| apply(b, &s)))
        .collect();
    let rows = suite::wanted(options, &list);
    let chunk = rows.len().div_ceil(threads.max(1));
    thread::scope(|scope| {
        // Collected first, so every part runs at once before any is joined;
        // joined pairing by pairing, each in row order, so the cells come
        // out in the same order however many parts there are.
        let rows = &rows;
        let handles: Vec<_> = Pairing::config_sim()
            .into_iter()
            .flat_map(|pairing| {
                rows.chunks(chunk.max(1))
                    .map(move |part| scope.spawn(move || suite::run_sim(pairing, options, part)))
            })
            .collect();
        let mut cells = Vec::new();
        for h in handles {
            cells.extend(
                h.join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            );
        }
        cells
    })
}

/// Runs the settings.
///
/// In-process the full product on every base scenario (both ways round with
/// smoltcp), and against Linux the pairwise set, or with
/// [`Options::every_setting`] every combination with each of Linux's own
/// sets.
#[must_use]
pub fn run_all(options: &Options) -> Vec<Cell> {
    // Two link seeds per setting: the product is large already.
    let options = &Options {
        seeds: options.seeds.min(2),
        ..options.clone()
    };
    let mut cells = if options.sim {
        run_sim(
            options,
            thread::available_parallelism().map_or(8, usize::from),
        )
    } else {
        Vec::new()
    };
    if let Some(config) = &options.linux {
        let base = bases().into_iter().next();
        let rows: Vec<(Setting, [(&str, &str); 3])> = if options.every_setting {
            every_setting()
                .into_iter()
                .flat_map(|s| LINUX_SETS.map(|linux| (s, linux)))
                .collect()
        } else {
            pairwise_settings()
                .into_iter()
                .zip(LINUX_SETS.into_iter().cycle())
                .collect()
        };
        let list: Vec<Scenario> = rows
            .iter()
            .filter_map(|(s, linux)| {
                let mut sc = apply(base.as_ref()?, s);
                sc.name = format!(
                    "{} linux:{}",
                    sc.name,
                    linux.iter().map(|(_, v)| *v).collect::<String>()
                );
                sc.peer_sysctls = linux.to_vec();
                Some(sc)
            })
            .collect();
        let chunk = list.len().div_ceil(options.linux_jobs).max(1);
        thread::scope(|scope| {
            let handles: Vec<_> = Pairing::against_linux()
                .into_iter()
                .flat_map(|pairing| {
                    list.chunks(chunk).enumerate().map(move |(job, part)| {
                        let mut config = config.clone();
                        config.dir = config.dir.join(format!("c{job}"));
                        let options = Options {
                            seed: options.seed + (job * chunk) as u64,
                            ..options.clone()
                        };
                        scope.spawn(move || suite::run_linux(pairing, &options, &config, part))
                    })
                })
                .collect();
            for h in handles {
                cells.extend(
                    h.join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                );
            }
        });
    }
    cells
}
