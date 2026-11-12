//! Kani proofs of the FINS codec's readers and writers, compiled into
//! `src/stdlib/protocols/fins.rs` under `cfg(kani)`. No stubs.
//!
//! As in the Modbus proofs, a reader that copies what the input sizes is
//! checked twice: never to panic over every input up to a length, and to
//! write back over the shapes it reads with every field free.

use super::tcp::Message;
use super::*;

/// Up to `M` bytes of anything.
fn any_bytes<const M: usize>() -> ([u8; M], usize) {
    let bytes: [u8; M] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= M);
    (bytes, n)
}

/// Any frame of up to sixteen bytes reads without a panic, and a frame
/// that reads writes back as the same bytes.
#[kani::proof]
#[kani::unwind(18)]
fn frames_read_without_panic_and_write_back() {
    let (bytes, n) = any_bytes::<16>();
    if let Ok(frame) = Frame::parse(&bytes[..n]) {
        assert!(frame.to_bytes().as_deref() == Ok(&bytes[..n]));
    }
}

/// Any command code with up to eight bytes of text reads without a
/// panic.
#[kani::proof]
#[kani::unwind(10)]
#[kani::solver(cadical)]
fn commands_read_without_panic() {
    let code = CommandCode(kani::any(), kani::any());
    let (text, n) = any_bytes::<8>();
    let _ = Command::parse(code, &text[..n]);
}

/// Every typed command but RUN and STOP, with text of any length its
/// forms take (none, the data part, a memory command's six bytes, a write
/// of one word or two bits), every byte free, writes back as the same
/// bytes when it reads: these commands have one encoding.
#[kani::proof]
#[kani::unwind(10)]
#[kani::solver(cadical)]
fn commands_write_back() {
    let codes = [
        CommandCode::MEMORY_AREA_READ,
        CommandCode::MEMORY_AREA_WRITE,
        CommandCode::CONTROLLER_DATA_READ,
        CommandCode::CONTROLLER_STATUS_READ,
        CommandCode::CLOCK_READ,
    ];
    let code = codes[kani::any::<usize>() % codes.len()];
    let n = [0, 1, 6, 8][kani::any::<usize>() % 4];
    let text: [u8; 8] = kani::any();
    if let Ok(command) = Command::parse(code, &text[..n]) {
        assert!(command.to_text().as_deref() == Ok(&text[..n]));
    }
}

/// RUN and STOP, in each of their short and long forms with every byte
/// free, write text that reads back as the same command when they read.
#[kani::proof]
#[kani::unwind(5)]
#[kani::solver(cadical)]
fn run_and_stop_write_back() {
    let code = if kani::any() {
        CommandCode::RUN
    } else {
        CommandCode::STOP
    };
    let n = kani::any::<usize>() % 4;
    let text: [u8; 3] = kani::any();
    if let Ok(command) = Command::parse(code, &text[..n]) {
        let Ok(written) = command.to_text() else {
            panic!("a command that reads is one a writer writes");
        };
        assert!(Command::parse(code, &written) == Ok(command));
    }
}

/// A response of up to ten bytes of text (a clock's is nine) to any typed
/// command or another reads without a panic.
#[kani::proof]
#[kani::unwind(12)]
#[kani::solver(cadical)]
fn responses_read_without_panic() {
    let code = CommandCode(kani::any(), kani::any());
    let (text, n) = any_bytes::<10>();
    let _ = Response::parse(code, &text[..n]);
}

/// A clock of any seven bytes reads only from valid BCD in range, and one
/// that reads writes back as the same bytes.
#[kani::proof]
#[kani::unwind(9)]
#[kani::solver(cadical)]
fn clocks_write_back() {
    let bytes: [u8; 7] = kani::any();
    if let Ok(clock) = Clock::parse(&bytes) {
        assert!(clock.is_valid());
        let mut out = Vec::with_capacity(7);
        clock.write(&mut out);
        assert!(out == bytes);
    }
}

/// A status of any 26 bytes reads without a panic, and one that reads
/// writes back as the same bytes.
#[kani::proof]
#[kani::unwind(28)]
#[kani::solver(cadical)]
fn statuses_write_back() {
    let bytes: [u8; STATUS_LEN] = kani::any();
    if let Ok(status) = ControllerStatus::parse(&bytes) {
        let mut out = Vec::with_capacity(STATUS_LEN);
        status.write(&mut out);
        assert!(out == bytes);
    }
}

/// Any FINS/TCP input of up to twenty-eight bytes reads without a panic,
/// and a message read from it writes back as the bytes it took.
#[kani::proof]
#[kani::unwind(30)]
fn tcp_messages_read_without_panic_and_write_back() {
    let (bytes, n) = any_bytes::<28>();
    if let Ok(Some((message, used))) = Message::parse_prefix(&bytes[..n]) {
        assert!(used <= n);
        assert!(message.to_bytes().as_deref() == Ok(&bytes[..used]));
    }
}
