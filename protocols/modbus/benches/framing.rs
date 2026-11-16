use fictionet_proto_modbus::modbus::frame;
use std::hint::black_box;

// Linux reports the running thread's scheduled CPU time in nanoseconds.
// Reading outside the timed loop excludes time spent descheduled under load.
fn cpu_ns() -> u64 {
    std::fs::read_to_string("/proc/thread-self/schedstat")
        .expect("Linux thread CPU accounting")
        .split_whitespace()
        .next()
        .expect("CPU time field")
        .parse()
        .expect("nanosecond count")
}

fn measure(name: &str, bytes: &[u8]) {
    let iterations = 5_000_000;
    for _ in 0..10_000 {
        black_box(frame(black_box(bytes)));
    }
    let start = cpu_ns();
    for _ in 0..iterations {
        black_box(frame(black_box(bytes)));
    }
    let elapsed = cpu_ns() - start;
    println!(
        "{name}: {iterations} calls, {elapsed} CPU ns, {:.3} CPU ns/call, {} input bytes",
        elapsed as f64 / iterations as f64,
        bytes.len()
    );
}

fn main() {
    let read = [0x15, 1, 0, 0, 0, 6, 255, 3, 0, 4, 0, 1];
    let mut maximum = [255; 260];
    maximum[..7].copy_from_slice(&[0x15, 1, 0, 0, 0, 254, 255]);
    let mut trailing = vec![255; 65_536];
    trailing[..read.len()].copy_from_slice(&read);
    measure("read request", &read);
    measure("maximum frame", &maximum);
    measure("large trailing buffer", &trailing);
    measure("partial header", &read[..6]);
    measure("partial payload", &maximum[..259]);
    measure("length zero", &[0, 1, 0, 0, 0, 0, 255]);
    measure("length one", &[0, 1, 0, 0, 0, 1, 255]);
    measure("length maximum integer", &[0, 1, 0, 0, 255, 255, 255]);
    measure("nonzero protocol", &[0, 1, 255, 255, 0, 2, 255, 3]);
}
