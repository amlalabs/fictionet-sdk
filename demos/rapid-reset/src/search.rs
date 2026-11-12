//! The blind search: every lasso the gate admits, run at two sizes; the
//! ones whose cost grows, and the ones that cost the most per byte, run
//! again over a ladder of sizes.
//!
//! The rules that pick lassos for the ladder and that flag findings look
//! only at measured cost: CPU and peak memory against input bytes, and
//! whether the server took all of the input. They name no frame type.

use crate::client::{Ending, Record};
use crate::gate::{Gate, Verdict};
use crate::motif::Lasso;
use serde::{Deserialize, Serialize};

/// Sizes of the screen, in lasso bytes.
pub const SCREEN: [u64; 2] = [64 << 10, 1 << 20];
/// Sizes of the ladder, in lasso bytes: powers of four.
pub const LADDER: [u64; 5] = [16 << 10, 64 << 10, 256 << 10, 1 << 20, 4 << 20];
/// How many of the costliest lassos per byte also go up the ladder.
pub const COSTLIEST: usize = 8;

/// Bytes of peak memory per input byte at which growth counts.
pub const MEMORY_PER_BYTE: f64 = 0.25;
/// The least peak growth, in bytes, that counts as growth at all.
pub const MEMORY_FLOOR: f64 = (4 << 20) as f64;
/// The exponent past which a cost counts as superlinear.
pub const SUPERLINEAR: f64 = 1.3;
/// The least CPU, in microseconds, that a slope is computed from.
pub const CPU_FLOOR: f64 = 20_000.0;

/// Whether the gate admits the lasso without a server: its lead and 64
/// repetitions of its body, or as many as come before the first step that
/// must wait for the server.
pub fn admitted(lasso: &Lasso) -> Result<(), String> {
    let mut gate = Gate::new();
    gate.preface()?;
    for i in 0..lasso.lead.len() + 64 * lasso.body.len() {
        match gate.step(lasso.step(i)) {
            Verdict::Send(_) => {}
            Verdict::Wait(_) => return Ok(()),
            Verdict::Illegal(why) => return Err(format!("step {i}: {why}")),
        }
    }
    Ok(())
}

/// One lasso the search enumerated, and what the gate said of it.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Tried {
    pub lasso: String,
    pub spec: Lasso,
    pub admitted: bool,
    pub refused: Option<String>,
    /// Admitted, and its lead is needed: a lead is only there to make a
    /// body legal, so a lasso whose body the gate admits alone is run
    /// without a lead.
    pub searched: bool,
}

/// Every lasso with a lead of at most one step and a body of one or two,
/// and what the gate says of each.
pub fn tried() -> Vec<Tried> {
    let all: Vec<(Lasso, Result<(), String>)> = crate::motif::enumerate(1, 2)
        .into_iter()
        .map(|spec| {
            let verdict = admitted(&spec);
            (spec, verdict)
        })
        .collect();
    let bare: std::collections::BTreeSet<Vec<crate::motif::Step>> = all
        .iter()
        .filter(|(l, v)| l.lead.is_empty() && v.is_ok())
        .map(|(l, _)| l.body.clone())
        .collect();
    all.into_iter()
        .map(|(spec, verdict)| Tried {
            lasso: spec.to_string(),
            admitted: verdict.is_ok(),
            searched: verdict.is_ok() && (spec.lead.is_empty() || !bare.contains(&spec.body)),
            refused: verdict.err(),
            spec,
        })
        .collect()
}

/// The cost of one lasso between two runs of it.
#[derive(Clone, Debug, Serialize)]
pub struct Growth {
    /// Input bytes at each end.
    pub bytes: (u64, u64),
    /// Peak memory added per input byte added.
    pub memory_per_byte: f64,
    /// Exponent of CPU against input.
    pub cpu_exponent: Option<f64>,
    /// Exponent of peak memory against input.
    pub memory_exponent: Option<f64>,
    /// CPU nanoseconds per input byte at the larger end.
    pub cpu_ns_per_byte: f64,
}

pub fn growth(a: &Record, b: &Record) -> Growth {
    let (x1, x2) = (a.lasso_bytes as f64, b.lasso_bytes as f64);
    let exponent = |y1: f64, y2: f64, floor: f64| {
        (y2 >= floor && y1 > 0.0 && x2 > x1).then(|| (y2 / y1).ln() / (x2 / x1).ln())
    };
    Growth {
        bytes: (a.lasso_bytes, b.lasso_bytes),
        memory_per_byte: if x2 > x1 {
            (b.peak_bytes - a.peak_bytes) as f64 / (x2 - x1)
        } else {
            0.0
        },
        cpu_exponent: exponent(a.cpu_us as f64, b.cpu_us as f64, CPU_FLOOR),
        memory_exponent: exponent(
            a.peak_bytes.max(1) as f64,
            b.peak_bytes as f64,
            MEMORY_FLOOR,
        ),
        cpu_ns_per_byte: if x2 > 0.0 {
            b.cpu_us as f64 * 1000.0 / x2
        } else {
            0.0
        },
    }
}

/// What the measurements say of a lasso, from its runs in size order.
#[derive(Clone, Debug, Default, Serialize, PartialEq, Eq)]
pub struct Flags {
    /// The server took all of the largest input, and its peak memory grew
    /// by at least `MEMORY_PER_BYTE` per input byte, past `MEMORY_FLOOR`.
    pub unbounded_memory: bool,
    /// CPU or memory grew faster than input, by `SUPERLINEAR`.
    pub superlinear: bool,
    /// The server died, or its scope hit its memory cap.
    pub server_died: bool,
}

impl Flags {
    pub fn any(&self) -> bool {
        self.unbounded_memory || self.superlinear || self.server_died
    }
}

pub fn flags(runs: &[&Record]) -> Flags {
    let mut f = Flags {
        server_died: runs
            .iter()
            .any(|r| matches!(r.ending, Ending::ServerDied) || r.oom_killed),
        ..Flags::default()
    };
    if let [.., a, b] = runs {
        let g = growth(a, b);
        if matches!(b.ending, Ending::Complete)
            && g.memory_per_byte >= MEMORY_PER_BYTE
            && b.peak_bytes as f64 >= MEMORY_FLOOR
        {
            f.unbounded_memory = true;
        }
        if matches!(b.ending, Ending::Complete)
            && (g.cpu_exponent.is_some_and(|e| e >= SUPERLINEAR)
                || g.memory_exponent.is_some_and(|e| e >= SUPERLINEAR))
        {
            f.superlinear = true;
        }
    }
    f
}
