//! When `Tcp::new` gives a host, by the rules of `Taken`
//! (`layers/tcp/verification/LayerTcpAcceptance/Constructor.lean`): exactly
//! when the arenas hold what the configuration says, counted here from the
//! lengths alone. Two causes cannot be reached by a run: a slice of octets or
//! of owed resets is never longer than half of `usize::MAX`.

use fictionet_core::layer::{Places, Rows};
use fictionet_layer_tcp::{
    Arenas, BufferSizes, Config, Conn, MAX_HALF, Memory, NO_RESET, Owed, Run, Tcp,
};
use std::collections::BTreeMap;

type Row = Conn<Vec<u8>, Vec<Run>>;

/// Places that may hold no row.
struct Table(Vec<Option<Row>>);

impl Rows<Row> for Table {
    fn count(&self) -> usize {
        self.0.len()
    }
    fn row(&self, at: usize) -> Option<&Row> {
        self.0.get(at)?.as_ref()
    }
    fn row_mut(&mut self, at: usize) -> Option<&mut Row> {
        self.0.get_mut(at)?.as_mut()
    }
}

impl Places<Row> for Table {
    fn place(&mut self, at: usize, row: Row) -> Result<(), Row> {
        match self.0.get_mut(at) {
            Some(place @ None) => {
                *place = Some(row);
                Ok(())
            }
            _ => Err(row),
        }
    }
    fn take(&mut self, at: usize) -> Option<Row> {
        self.0.get_mut(at)?.take()
    }
}

struct Sparse;

impl Memory for Sparse {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Table;
    type Owed = Vec<Owed>;
}

/// The lengths of one row: receive buffer, send buffer, early runs, scoreboard.
type Lengths = [usize; 4];

/// Why no host may be given, if none may.
fn cause(c: &Config, rows: &[Option<Lengths>], owed: usize) -> Option<&'static str> {
    let short = |of: usize, wanted: usize| rows.iter().flatten().any(|r| r[of] < wanted);
    let other = |of: usize, wanted: usize| rows.iter().flatten().any(|r| r[of] != wanted);
    [
        (c.receive_bytes > MAX_HALF, "receive buffer over the most"),
        (c.send_bytes > MAX_HALF, "send buffer over the most"),
        (rows.len() < c.connections, "too few places"),
        (owed < c.resets, "too few resets"),
        (owed == 0, "no reset"),
        (other(0, c.receive_bytes), "another receive buffer"),
        (other(1, c.send_bytes), "another send buffer"),
        (short(2, c.early_runs), "a short early table"),
        (short(3, c.runs), "a short scoreboard"),
    ]
    .into_iter()
    .find_map(|(met, why)| met.then_some(why))
}

/// Whether `Tcp::new` gives a host on arenas of these lengths. One it gives
/// tells the configured buffer sizes.
fn gives(config: &Config, rows: &[Option<Lengths>], owed: usize, seed: u32) -> bool {
    let table = rows
        .iter()
        .map(|r| {
            r.map(|[receive, send, early, runs]| {
                Conn::closed(
                    vec![0; receive],
                    vec![0; send],
                    vec![Run::EMPTY; early],
                    vec![Run::EMPTY; runs],
                )
            })
        })
        .collect();
    let arenas = Arenas::<Sparse> {
        rows: Table(table),
        owed: vec![NO_RESET; owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    let host = Tcp::new(config, arenas, key);
    if let Some(host) = &host {
        let configured = BufferSizes {
            receive_bytes: config.receive_bytes,
            send_bytes: config.send_bytes,
        };
        assert_eq!(host.buffer_sizes(), configured);
    }
    host.is_some()
}

#[test]
fn a_host_is_given_exactly_when_the_arenas_fit() {
    const OCTETS: [usize; 8] = [0, 1, 512, 65535, 65536, 131_070, 131_071, 262_140];
    let mut tally = BTreeMap::<String, u64>::new();
    let mut draw = 0x9e37_79b9_7f4a_7c15_u64;
    let mut below = |n: usize| {
        draw ^= draw << 13;
        draw ^= draw >> 7;
        draw ^= draw << 17;
        (draw % n as u64) as usize
    };
    for round in 0..40_000_u32 {
        // Most draws are what fits, with one thing changed or none.
        let mut config = Config {
            connections: below(4),
            receive_bytes: OCTETS[below(8)],
            send_bytes: OCTETS[below(8)],
            runs: below(5),
            early_runs: below(5),
            resets: below(5),
        };
        let fit = [
            config.receive_bytes,
            config.send_bytes,
            config.early_runs,
            config.runs,
        ];
        let mut rows: Vec<Option<Lengths>> = (0..config.connections + below(2))
            .map(|_| (below(6) != 0).then_some(fit))
            .collect();
        let mut owed = config.resets.max(1) + below(2);
        let at = below(rows.len().max(1));
        match below(12) {
            0 => config.receive_bytes = MAX_HALF + below(2),
            1 => config.send_bytes = MAX_HALF + below(2),
            2 => config.connections += below(3),
            3 => config.resets += below(3),
            4 => owed = 0,
            n @ 5..=8 => {
                if let Some(Some(row)) = rows.get_mut(at) {
                    row[n - 5] = row[n - 5].saturating_sub(1);
                }
            }
            n @ 9..=10 => {
                if let Some(Some(row)) = rows.get_mut(at) {
                    row[n - 9] += [1, 65535][below(2)];
                }
            }
            _ => {}
        }
        let given = gives(&config, &rows, owed, round);
        let why = cause(&config, &rows, owed);
        assert_eq!(given, why.is_none(), "{config:?} {rows:?} {owed}: {why:?}");
        let arm = match why {
            Some(why) => why,
            None if rows.iter().any(Option::is_none) => "given, with an empty place",
            None if rows.iter().any(Option::is_some) => "given",
            None => "given, with no place",
        };
        *tally.entry(arm.to_owned()).or_default() += 1;
    }
    for (what, n) in &tally {
        println!("{n:>8} {what}");
    }
    assert_eq!(tally.len(), 12, "not every arm was reached");
}
