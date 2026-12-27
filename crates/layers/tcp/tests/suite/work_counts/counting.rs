//! The counting host the per-call work counts share.
//!
//! Every storage callback a call makes is counted: a buffer's or a run
//! table's `as_ref` / `as_mut`, the rows' `count` / `row` / `row_mut` /
//! `place` / `take`, the owed ring's `as_ref` / `as_mut`. Each is one step
//! of the call's counted run (`cargo xtask counted`), so a call's callbacks
//! are at most its bound in `crates/stack/verification/work/StackWork/Tcp/Bounds.lean`.
//! Only the callbacks made inside `counted` are counted, so a test sets up
//! its host (OPENs, segments) without counting them. A test makes one
//! `Tally` and hands it to every storage value it makes, so a counted call
//! counts the callbacks on all of them.
#![allow(clippy::pedantic, clippy::nursery)]

use std::cell::Cell;
use std::rc::Rc;

use fictionet_core::layer::{Places, Rows};

use crate::{Arenas, Config, Conn, EARLY_RUNS, Memory, NO_RESET, Owed, RESETS, Run, Tcp, layout};

/// The callbacks counted so far, and whether callbacks count now (only
/// inside `counted`).
#[derive(Default)]
pub struct Counts {
    calls: Cell<usize>,
    on: Cell<bool>,
}

/// One test's counts, shared by every storage value the test makes.
pub type Tally = Rc<Counts>;

fn hit(tally: &Counts) {
    if tally.on.get() {
        tally.calls.set(tally.calls.get() + 1);
    }
}

/// The storage callbacks `f` makes on storage holding `tally`, and what it
/// returns.
pub fn counted<T>(tally: &Counts, f: impl FnOnce() -> T) -> (usize, T) {
    tally.calls.set(0);
    tally.on.set(true);
    let out = f();
    tally.on.set(false);
    (tally.calls.get(), out)
}

/// The tally a host's storage counts into.
pub fn tally_of(h: &Host) -> Tally {
    h.rows.1.clone()
}

/// A byte buffer whose callbacks are counted.
pub struct Bytes(pub Vec<u8>, pub Tally);
impl AsRef<[u8]> for Bytes {
    fn as_ref(&self) -> &[u8] {
        hit(&self.1);
        &self.0
    }
}
impl AsMut<[u8]> for Bytes {
    fn as_mut(&mut self) -> &mut [u8] {
        hit(&self.1);
        &mut self.0
    }
}

/// A run table whose callbacks are counted.
pub struct Runs(pub Vec<Run>, pub Tally);
impl AsRef<[Run]> for Runs {
    fn as_ref(&self) -> &[Run] {
        hit(&self.1);
        &self.0
    }
}
impl AsMut<[Run]> for Runs {
    fn as_mut(&mut self) -> &mut [Run] {
        hit(&self.1);
        &mut self.0
    }
}

/// The owed ring, its callbacks counted.
pub struct OwedRing(pub Vec<Owed>, pub Tally);
impl AsRef<[Owed]> for OwedRing {
    fn as_ref(&self) -> &[Owed] {
        hit(&self.1);
        &self.0
    }
}
impl AsMut<[Owed]> for OwedRing {
    fn as_mut(&mut self) -> &mut [Owed] {
        hit(&self.1);
        &mut self.0
    }
}

pub type Row = Conn<Bytes, Runs>;

/// The rows: places that may be empty, every callback counted.
pub struct CountRows(pub Vec<Option<Row>>, pub Tally);
impl Rows<Row> for CountRows {
    fn count(&self) -> usize {
        hit(&self.1);
        self.0.len()
    }
    fn row(&self, at: usize) -> Option<&Row> {
        hit(&self.1);
        self.0.get(at).and_then(Option::as_ref)
    }
    fn row_mut(&mut self, at: usize) -> Option<&mut Row> {
        hit(&self.1);
        self.0.get_mut(at).and_then(Option::as_mut)
    }
}
impl Places<Row> for CountRows {
    fn place(&mut self, at: usize, row: Row) -> Result<(), Row> {
        hit(&self.1);
        match self.0.get_mut(at) {
            Some(place @ None) => {
                *place = Some(row);
                Ok(())
            }
            _ => Err(row),
        }
    }
    fn take(&mut self, at: usize) -> Option<Row> {
        hit(&self.1);
        self.0.get_mut(at).and_then(Option::take)
    }
}

pub struct Counting;
impl Memory for Counting {
    type Buffer = Bytes;
    type Runs = Runs;
    type Rows = CountRows;
    type Owed = OwedRing;
}

pub type Host = Tcp<Counting>;

/// The sizes a host is made with: `rows` connections, buffers of `bytes`
/// octets each way, `runs` and `early` places in each row's two run tables,
/// `owed` places in the owed ring.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    pub rows: usize,
    pub bytes: usize,
    pub runs: usize,
    pub early: usize,
    pub owed: usize,
}

impl Sizes {
    /// `rows` rows on the default sizes otherwise: 4096-octet buffers,
    /// `runs_for(4096)` scoreboard runs, `EARLY_RUNS` early runs, `RESETS` owed.
    pub const fn rows(rows: usize) -> Self {
        Self {
            rows,
            bytes: 4096,
            runs: crate::runs_for(4096),
            early: EARLY_RUNS,
            owed: RESETS,
        }
    }

    pub const fn config(&self) -> Config {
        Config {
            connections: self.rows,
            receive_bytes: self.bytes,
            send_bytes: self.bytes,
            runs: self.runs,
            early_runs: self.early,
            resets: self.owed,
        }
    }
}

/// A CLOSED row of the sizes.
pub fn row(sizes: Sizes, tally: &Tally) -> Row {
    let need = layout(&sizes.config());
    Conn::closed(
        Bytes(vec![0; need.receive_bytes], tally.clone()),
        Bytes(vec![0; need.send_bytes], tally.clone()),
        Runs(vec![Run::EMPTY; need.early], tally.clone()),
        Runs(vec![Run::EMPTY; need.runs], tally.clone()),
    )
}

/// The arenas of the sizes, every place holding a CLOSED row.
pub fn arenas(sizes: Sizes, tally: &Tally) -> Arenas<Counting> {
    let need = layout(&sizes.config());
    Arenas {
        rows: CountRows(
            (0..need.rows).map(|_| Some(row(sizes, tally))).collect(),
            tally.clone(),
        ),
        owed: OwedRing(vec![NO_RESET; need.owed], tally.clone()),
    }
}

/// A host of the sizes, its key from `seed`, its storage counting into `tally`.
pub fn host(sizes: Sizes, seed: u32, tally: &Tally) -> Host {
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&sizes.config(), arenas(sizes, tally), key).expect("the arenas fit the layout")
}

/// The callbacks of one call on two sizes, printed, each at most its bound,
/// and the bound's growth from the smaller size to the larger at least the
/// callbacks' growth.
pub fn check(name: &str, small: (usize, usize), large: (usize, usize)) {
    let ((c0, b0), (c1, b1)) = (small, large);
    std::println!("{name}: small: {c0} callbacks (bound {b0}), large: {c1} callbacks (bound {b1})");
    assert!(
        c0 <= b0,
        "{name}: {c0} callbacks over the bound {b0} on the small size"
    );
    assert!(
        c1 <= b1,
        "{name}: {c1} callbacks over the bound {b1} on the large size"
    );
    assert!(
        c1.saturating_sub(c0) <= b1 - b0,
        "{name}: callbacks grew by {} from the small size to the large, the bound by {}",
        c1.saturating_sub(c0),
        b1 - b0
    );
}

#[test]
fn the_counting_host_counts_its_callbacks() {
    let tally = Tally::default();
    let h = host(Sizes::rows(4), 1, &tally);
    let (c, n) = counted(&tally, || h.rows.count());
    assert_eq!((c, n), (1, 4));
}
