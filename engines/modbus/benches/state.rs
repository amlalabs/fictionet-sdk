//! Modbus TCP connection and transaction state: picking a fresh
//! transaction identifier, reserving and releasing one, and opening and
//! closing a connection.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_modbus::{ClientPending, Connection, Connections, Role};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// A fresh identifier from an empty table, or from one with all sixteen
/// identifiers pending.
#[divan::bench(args = ["empty", "sixteen pending"])]
fn fresh_identifier(bencher: Bencher<'_, '_>, pending: &str) {
    let mut table: ClientPending<()> = ClientPending::new();
    let expected = if pending == "empty" {
        0
    } else {
        for tid in 0_u16..16 {
            assert_eq!(table.reserve(u64::from(tid), ()), Some(tid));
        }
        16
    };
    let mut wrong = 0u64;
    Bench::new(bencher).steady_state().case(pending).run(|| {
        if black_box(black_box(&table).fresh_tid(black_box(0))) != expected {
            wrong += 1;
        }
    });
    assert_eq!(wrong, 0, "every call found the expected identifier");
}

#[divan::bench]
fn reserve_and_release(bencher: Bencher<'_, '_>) {
    let mut table: ClientPending<()> = ClientPending::new();
    let mut released = 0u64;
    let calls = Bench::new(bencher).steady_state().run(|| {
        let tid = black_box(&mut table).reserve(0, ()).unwrap();
        if black_box(black_box(&mut table).release(tid)) {
            released += 1;
        }
    });
    assert_eq!(released, calls, "every reserved identifier was released");
}

#[divan::bench]
fn open_and_close_connection(bencher: Bencher<'_, '_>) {
    let mut connections: Connections<16> = Connections::new();
    let template = Connection {
        id: 0,
        remote: 0,
        local_port: 502,
        remote_port: 1025,
        role: Role::Server,
    };
    let mut next = 0;
    let mut cycled = 0u64;
    let calls = Bench::new(bencher).steady_state().run(|| {
        let connection = Connection {
            id: next,
            ..template
        };
        let opened = black_box(black_box(&mut connections).opened(connection));
        let closed = black_box(black_box(&mut connections).closed(next));
        if opened && closed {
            cycled += 1;
        }
        next += 1;
    });
    assert_eq!(cycled, calls, "every connection opened and closed");
}
