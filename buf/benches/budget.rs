//! A budget's charge and release, on one thread and with several threads
//! charging one budget at once.
//!
//! Each iteration charges a small amount and drops the charge, which gives
//! it back. The limit leaves room for every thread's charge at once, so no
//! charge is refused and the cost measured is that of the count's updates.

use std::sync::LazyLock;

use divan::black_box;
use fictionet_buf::Budget;

fn main() {
    divan::main();
}

/// Room for every thread's charge at once.
const LIMIT: usize = 1 << 20;

/// What each iteration charges.
const BYTES: usize = 64;

/// One charge and its release.
fn charge_and_release(budget: &Budget) {
    let charge = budget.charge(black_box(BYTES));
    assert!(charge.is_some(), "the limit leaves room for every charge");
    drop(black_box(charge));
}

/// One thread alone on its budget.
#[divan::bench]
fn one_thread(bencher: divan::Bencher) {
    let budget = Budget::new(LIMIT);
    bencher.bench_local(|| charge_and_release(&budget));
}

/// Every thread on one budget: each charge and release contends for the
/// shared count.
#[divan::bench(threads = [2, 4, 8])]
fn contended(bencher: divan::Bencher) {
    static BUDGET: LazyLock<Budget> = LazyLock::new(|| Budget::new(LIMIT));
    bencher.bench(|| charge_and_release(&BUDGET));
}
