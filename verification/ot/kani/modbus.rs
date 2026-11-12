//! Kani proofs of the Modbus codec's readers and writers, compiled into
//! `src/stdlib/protocols/modbus.rs` under `cfg(kani)`, so they call the
//! production functions. No stubs.
//!
//! A reader that copies values into vectors of a length the input picks
//! is costly to check over every input at once, so each reader has two
//! harnesses: one over every input up to a length, which checks it never
//! panics, and one over the shapes it reads, with every field and value
//! free, which checks what it reads writes back.

use super::*;

/// Up to `M` bytes of anything.
fn any_bytes<const M: usize>() -> ([u8; M], usize) {
    let bytes: [u8; M] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= M);
    (bytes, n)
}

/// Any request PDU of up to seven bytes, enough for a write of eight
/// coils, reads without a panic.
#[kani::proof]
#[kani::unwind(10)]
#[kani::solver(cadical)]
fn requests_read_without_panic() {
    let (bytes, n) = any_bytes::<7>();
    let _ = Request::parse(&bytes[..n]);
}

/// A request of any function but the two multiple writes, of up to five
/// bytes (every such request's length), writes back as the same bytes:
/// these requests have one encoding.
#[kani::proof]
#[kani::unwind(8)]
#[kani::solver(cadical)]
fn single_requests_write_back() {
    let (bytes, n) = any_bytes::<5>();
    kani::assume(n == 0 || !matches!(bytes[0], 0x0f | 0x10));
    if let Ok(request) = Request::parse(&bytes[..n]) {
        assert!(request.to_pdu().as_deref() == Ok(&bytes[..n]));
    }
}

/// A write of one or two registers at any address with any values reads
/// without a panic and writes back as the same bytes.
#[kani::proof]
#[kani::unwind(8)]
#[kani::solver(cadical)]
fn register_writes_write_back() {
    let quantity = 1 + kani::any::<u16>() % 2;
    let mut pdu = [0u8; 10];
    let address: [u8; 2] = kani::any();
    let values: [u8; 4] = kani::any();
    pdu[0] = function::WRITE_MULTIPLE_REGISTERS;
    pdu[1..3].copy_from_slice(&address);
    pdu[3..5].copy_from_slice(&quantity.to_be_bytes());
    pdu[5] = 2 * quantity as u8;
    pdu[6..].copy_from_slice(&values);
    let pdu = &pdu[..6 + 2 * usize::from(quantity)];
    if let Ok(request) = Request::parse(pdu) {
        assert!(request.to_pdu().as_deref() == Ok(pdu));
    }
}

/// A write of one to sixteen coils at any address with any bits writes
/// back as the same bytes but for the padding bits past the last coil,
/// which a writer sets to zero.
#[kani::proof]
#[kani::unwind(18)]
#[kani::solver(cadical)]
fn coil_writes_write_back() {
    let quantity = 1 + kani::any::<u16>() % 16;
    let count = usize::from(quantity).div_ceil(8);
    let address: [u8; 2] = kani::any();
    let bits: [u8; 2] = kani::any();
    let mut pdu = [0u8; 8];
    pdu[0] = function::WRITE_MULTIPLE_COILS;
    pdu[1..3].copy_from_slice(&address);
    pdu[3..5].copy_from_slice(&quantity.to_be_bytes());
    pdu[5] = count as u8;
    pdu[6..].copy_from_slice(&bits);
    let pdu = &pdu[..6 + count];
    if let Ok(request) = Request::parse(pdu) {
        let mut expected = [0u8; 8];
        expected[..pdu.len()].copy_from_slice(pdu);
        let spare = 8 * count - usize::from(quantity);
        expected[5 + count] &= 0xff >> spare;
        assert!(request.to_pdu().as_deref() == Ok(&expected[..pdu.len()]));
    }
}

/// Every read device identification request writes and reads back as
/// itself, and reading never takes it for another function's request.
#[kani::proof]
fn identification_requests_write_and_read_back() {
    let code: u8 = kani::any();
    let object: u8 = kani::any();
    let Some(code) = ReadDeviceId::from_code(code) else {
        return;
    };
    let request = Request::ReadDeviceIdentification {
        code,
        object: ObjectId(object),
    };
    let Ok(pdu) = request.to_pdu() else {
        panic!("every identification request is written");
    };
    assert!(Request::parse(&pdu) == Ok(request));
}

/// Any device identification response of up to eight bytes after its
/// MEI type (its head and an object of up to one byte) reads without a
/// panic.
#[kani::proof]
#[kani::unwind(10)]
#[kani::solver(cadical)]
fn identification_responses_read_without_panic() {
    let (bytes, n) = any_bytes::<8>();
    let mut pdu = [0u8; 10];
    pdu[0] = function::ENCAPSULATED_INTERFACE;
    pdu[1] = function::MEI_DEVICE_IDENTIFICATION;
    pdu[2..].copy_from_slice(&bytes);
    let _ = Response::parse(&pdu[..2 + n]);
}

/// A device identification response of no object or one of up to one
/// byte, with any code, conformity level, more follows, next object, id
/// and value, writes back as the same bytes when it reads: a response has
/// one encoding.
#[kani::proof]
#[kani::unwind(6)]
#[kani::solver(cadical)]
fn identification_responses_write_back() {
    // The object lengths of each shape.
    let shapes: [&[u8]; 3] = [&[], &[0], &[1]];
    let lengths = shapes[kani::any::<usize>() % shapes.len()];
    let head: [u8; 4] = kani::any();
    let mut pdu = [0u8; 16];
    pdu[0] = function::ENCAPSULATED_INTERFACE;
    pdu[1] = function::MEI_DEVICE_IDENTIFICATION;
    pdu[2..6].copy_from_slice(&head);
    pdu[6] = lengths.len() as u8;
    let mut at = 7;
    for &length in lengths {
        pdu[at] = kani::any();
        pdu[at + 1] = length;
        for i in 0..usize::from(length) {
            pdu[at + 2 + i] = kani::any();
        }
        at += 2 + usize::from(length);
    }
    let pdu = &pdu[..at];
    if let Ok((function, response)) = Response::parse(pdu) {
        assert!(response.to_pdu(function).as_deref() == Ok(pdu));
    }
}

/// For a device with the three basic objects and maybe a regular and an
/// extended one, each one byte or the longest a device may hold, every
/// request gets either a response a
/// device may send, of objects the device holds, next to each other and
/// within one PDU, or the exception for a single object the device lacks.
#[kani::proof]
#[kani::unwind(7)]
#[kani::solver(cadical)]
fn every_answer_is_a_response_a_device_may_send() {
    // Lengths from a few fixed ones keep each allocation's size constant
    // on its path; together they reach both sides of a response's limit.
    let length = || {
        if kani::any() { 1 } else { MAX_OBJECT_VALUE }
    };
    let mut device = Identification::new(
        vec![b'v'; length()],
        vec![b'p'; length()],
        vec![b'r'; length()],
    )
    .unwrap();
    if kani::any() {
        device = device.model_name(vec![b'm'; length()]).unwrap();
    }
    if kani::any() {
        let id: u8 = kani::any();
        kani::assume(id >= 0x80);
        device = device.extended(id, vec![b'e'; length()]).unwrap();
    }
    let Some(code) = ReadDeviceId::from_code(kani::any()) else {
        return;
    };
    let object = ObjectId(kani::any());
    match device.answer(code, object) {
        Ok(answer) => {
            assert!(answer.check().is_ok());
            let held = device.objects().as_ptr_range();
            let given = answer.objects.as_ptr_range();
            assert!(held.start <= given.start && given.end <= held.end);
            if code == ReadDeviceId::Individual {
                assert!(answer.objects[0].id == object);
            }
        }
        Err(exception) => {
            assert!(code == ReadDeviceId::Individual);
            assert!(exception == Exception::IllegalDataAddress);
            assert!(device.get(object).is_none());
        }
    }
}
