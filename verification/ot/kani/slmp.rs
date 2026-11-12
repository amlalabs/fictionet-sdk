//! Kani proofs of the MELSEC 3E codec's readers and writers, compiled
//! into `src/stdlib/protocols/slmp.rs` under `cfg(kani)`. No stubs.

use super::*;

/// Up to `M` bytes of anything.
fn any_bytes<const M: usize>() -> ([u8; M], usize) {
    let bytes: [u8; M] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= M);
    (bytes, n)
}

/// Any input of up to twenty bytes reads without a panic, and a frame
/// read from it writes back as the bytes it took.
#[kani::proof]
#[kani::unwind(22)]
#[kani::solver(cadical)]
fn frames_read_without_panic_and_write_back() {
    let (bytes, n) = any_bytes::<20>();
    if let Ok(Some((frame, used))) = Frame::parse_prefix(&bytes[..n]) {
        assert!(used <= n);
        let mut out = Vec::new();
        match frame.write(&mut out) {
            Ok(()) => assert!(out == bytes[..used]),
            // Only a request too short for its command is unwritable.
            Err(_) => assert!(matches!(
                frame,
                Frame::Request(Request { command: SHORT, .. })
            )),
        }
    }
}

/// Any request with up to eight bytes of data, and any command and
/// subcommand, reads as a command without a panic.
#[kani::proof]
#[kani::unwind(10)]
#[kani::solver(cadical)]
fn commands_read_without_panic() {
    let (data, n) = any_bytes::<8>();
    let request = Request {
        route: Route::default(),
        timer: kani::any(),
        command: kani::any(),
        subcommand: kani::any(),
        data: data[..n].to_vec(),
    };
    let _ = Command::parse(&request);
}

/// A batch read, a batch write of one word or of one or two bits, a CPU
/// model read, remote RUN and STOP, with every byte of their data free,
/// write back as the same request when they read: these commands have
/// one encoding.
#[kani::proof]
#[kani::unwind(10)]
#[kani::solver(cadical)]
fn commands_write_back() {
    // Each command's data lengths: a batch read and write's six, a write
    // of one word (eight) or of one or two bits (seven), RUN's four,
    // STOP's two, the model read's none.
    let shapes: [(u16, u16, usize); 7] = [
        (READ, 0, 6),
        (READ, 1, 6),
        (WRITE, 0, 8),
        (WRITE, 1, 7),
        (CPU_MODEL, 0, 0),
        (RUN, 0, 4),
        (STOP, 0, 2),
    ];
    let (command, subcommand, n) = shapes[kani::any::<usize>() % shapes.len()];
    let data: [u8; 8] = kani::any();
    let request = Request {
        route: Route::default(),
        timer: kani::any(),
        command,
        subcommand,
        data: data[..n].to_vec(),
    };
    if let Ok(parsed) = Command::parse(&request) {
        assert!(parsed.to_request(request.route, request.timer).as_ref() == Ok(&request));
    }
}
