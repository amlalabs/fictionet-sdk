//! The neighbor table of 64 rows with 4 pending packets each. One call is
//! one operation: learning a known, a new or a changed address, confirming
//! one, retaining a packet in a full queue, or retaining and releasing one.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_link::neighbor::{Neighbor, Neighbors};
use std::hint::black_box;

fn main() {
    println!("neighbor row bytes: {}", size_of::<Neighbor>());
    println!(
        "table item bytes: {}",
        size_of::<Option<([u8; 16], Neighbor)>>()
    );
    fictionet_bench_support::main();
}

const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

type Table = Neighbors<(usize, usize), 64, 4>;

fn address(last: u8) -> [u8; 16] {
    let mut address = [0; 16];
    address[0] = 0xfe;
    address[1] = 0x80;
    address[15] = last;
    address
}

/// A table holding `rows` addresses, 0 to `rows - 1`.
fn table(rows: u8) -> Box<Table> {
    let mut neighbors = Box::new(Neighbors::new());
    for key in 0..rows {
        assert!(neighbors.learn(address(key), MAC, None, 0).is_some());
    }
    neighbors
}

/// Learning the one known address of a table of one, or of a full table.
#[divan::bench(args = [1, 64])]
fn learn_known(bencher: Bencher, rows: u8) {
    let mut neighbors = table(rows);
    let mut now = 0u64;
    let mut found = 0u64;
    let calls = Bench::new(bencher).steady_state().case(rows).run(|| {
        let at = black_box(&mut *neighbors).learn(black_box(address(0)), MAC, None, now);
        if black_box(at).is_some() {
            found += 1;
        }
        now += 1;
    });
    assert_eq!(found, calls, "the known address keeps its row");
}

/// Learning a new address in a full table, which refuses it.
#[divan::bench]
fn learn_unknown_full(bencher: Bencher) {
    let mut neighbors = table(64);
    let mut now = 0u64;
    let mut refused = 0u64;
    let calls = Bench::new(bencher).steady_state().run(|| {
        let at = black_box(&mut *neighbors).learn(black_box(address(64)), MAC, None, now);
        if black_box(at).is_none() {
            refused += 1;
        }
        now += 1;
    });
    assert_eq!(refused, calls, "a full table refuses a new address");
}

/// Learning a known address whose link address changes every call.
#[divan::bench]
fn learn_changed(bencher: Bencher) {
    let mut neighbors = table(64);
    let mut now = 0u64;
    let mut found = 0u64;
    let calls = Bench::new(bencher).steady_state().run(|| {
        let mut mac = MAC;
        mac[5] = (now & 1) as u8;
        let at = black_box(&mut *neighbors).learn(black_box(address(0)), mac, None, now);
        if black_box(at).is_some() {
            found += 1;
        }
        now += 1;
    });
    assert_eq!(found, calls, "the changed address keeps its row");
}

/// Confirming a known neighbor in a full table.
#[divan::bench]
fn confirm(bencher: Bencher) {
    let mut neighbors = table(64);
    let mut now = 0u64;
    Bench::new(bencher).steady_state().run(|| {
        black_box(&mut *neighbors).confirm(black_box(address(0)), now, 30_000);
        now += 1;
    });
    // Confirming moved the row to the back of the order; a learn finds it.
    assert!(neighbors.learn(address(0), MAC, None, now).is_some());
}

/// Retaining a packet in a queue that is already full.
#[divan::bench]
fn retain_full(bencher: Bencher) {
    let mut neighbors = table(64);
    let at = neighbors.learn(address(0), MAC, None, 0).expect("live row");
    for offset in 0..4 {
        neighbors
            .retain(at, (offset, 1500))
            .expect("pending packet");
    }
    let mut returned = 0u64;
    let calls = Bench::new(bencher).steady_state().run(|| {
        if black_box(black_box(&mut *neighbors).retain(at, black_box((4, 1500)))).is_err() {
            returned += 1;
        }
    });
    assert_eq!(returned, calls, "a full queue gives the packet back");
}

/// Retaining a packet and releasing it.
#[divan::bench]
fn retain_release(bencher: Bencher) {
    let mut neighbors = table(64);
    let at = neighbors.learn(address(0), MAC, None, 0).expect("live row");
    let mut released = 0u64;
    let calls = Bench::new(bencher).steady_state().run(|| {
        let kept = black_box(&mut *neighbors).retain(at, black_box((0, 1500)));
        let back = black_box(black_box(&mut *neighbors).release(at));
        if kept.is_ok() && back == Some((0, 1500)) {
            released += 1;
        }
    });
    assert_eq!(released, calls, "every packet was kept and released");
}
