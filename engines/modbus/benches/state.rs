use fictionet_engine_modbus::{ClientPending, Connection, Connections, Pending, Role};
use std::hint::black_box;

fn cpu_ns() -> u64 {
    std::fs::read_to_string("/proc/thread-self/schedstat")
        .expect("Linux thread CPU accounting")
        .split_whitespace()
        .next()
        .expect("CPU time field")
        .parse()
        .expect("nanosecond count")
}

fn measure(name: &str, mut call: impl FnMut()) {
    let iterations = 5_000_000;
    for _ in 0..10_000 {
        call();
    }
    let start = cpu_ns();
    for _ in 0..iterations {
        call();
    }
    let elapsed = cpu_ns() - start;
    println!(
        "{name}: {iterations} calls, {elapsed} CPU ns, {:.3} CPU ns/call",
        elapsed as f64 / iterations as f64
    );
}

fn main() {
    let mut empty: ClientPending<()> = ClientPending::new();
    let mut busy: ClientPending<()> = ClientPending::new();
    for connection in 0..16 {
        assert_eq!(
            busy.reserve(Pending {
                connection,
                request: ()
            }),
            Some(connection as u16)
        );
    }
    measure("fresh identifier empty", || {
        black_box(black_box(&empty).fresh_tid(black_box(0)));
    });
    measure("fresh identifier sixteen pending", || {
        black_box(black_box(&busy).fresh_tid(black_box(0)));
    });
    measure("reserve and release", || {
        let tid = black_box(&mut empty)
            .reserve(Pending {
                connection: 0,
                request: (),
            })
            .unwrap();
        black_box(black_box(&mut empty).release(tid));
    });

    let mut connections: Connections<16> = Connections::new();
    let template = Connection {
        id: 0,
        remote: 0,
        local_port: 502,
        remote_port: 1025,
        role: Role::Server,
    };
    let mut next = 0;
    measure("open and close connection", || {
        let connection = Connection {
            id: next,
            ..template
        };
        black_box(black_box(&mut connections).opened(connection));
        black_box(black_box(&mut connections).closed(next));
        next += 1;
    });
}
