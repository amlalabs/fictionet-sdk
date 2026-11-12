//! Counted Kani proofs of the Modbus server's answers, compiled into
//! `src/stdlib/services/ot/modbus.rs` under `cfg(kani)`. The allocation
//! functions are stubbed by `verification/resources/kani/counting.rs`.
//!
//! The responder charges [`MOST_HELD`] before each answer. Each harness
//! builds a server inside `measure`, answers one request of a fixed shape
//! (the largest of its function, so the sizes on its path are constants),
//! and states two bounds: no moment of the answer holds more than
//! `MOST_HELD`, and the bytes it asks the allocator for come to at most
//! `MOST_HELD` too (per input byte 0, fixed `MOST_HELD`: an answer copies
//! a write's values once into its request and reads into one scratch, so
//! what it asks for does not grow with what it holds).

use super::*;
use crate::counting::{counted_proof, measure, so_far};
use fictionet::stdlib::protocols::modbus::{MAX_WRITE_BITS, ObjectId, ReadDeviceId, function};

/// A device whose every read gives the same values and every write
/// succeeds, with identification objects that take two responses.
struct Echo {
    identification: Identification,
}

impl Device for Echo {
    fn read_coils(&mut self, _: u16, out: &mut [bool]) -> Result<(), Exception> {
        out.fill(true);
        Ok(())
    }
    fn read_holding_registers(&mut self, _: u16, out: &mut [u16]) -> Result<(), Exception> {
        out.fill(0x1234);
        Ok(())
    }
    fn write_coils(&mut self, _: u16, _: &[bool]) -> Result<(), Exception> {
        Ok(())
    }
    fn write_registers(&mut self, _: u16, _: &[u16]) -> Result<(), Exception> {
        Ok(())
    }
    fn identification(&self) -> Option<&Identification> {
        Some(&self.identification)
    }
}

fn echo() -> Echo {
    Echo {
        identification: Identification::new("v", "p", "r")
            .unwrap()
            .extended(0x80, [b'e'; 200])
            .unwrap()
            .extended(0x81, [b'f'; 200])
            .unwrap(),
    }
}

/// Answers `pdu` on a server built inside the measure, and checks both
/// bounds on the answer alone.
fn answer_within_charge(pdu: &[u8]) {
    let (_, _) = measure(|| {
        let mut server = Server::new(echo());
        let before = so_far();
        let reply = server.respond(pdu);
        let after = so_far();
        assert!(after.peak - before.live <= MOST_HELD);
        assert!(after.requested - before.requested <= MOST_HELD);
        core::mem::forget(reply);
        core::mem::forget(server);
    });
}

counted_proof! {
    /// A read of 2000 coils: the scratch, the packed coils and the reply.
    #[kani::unwind(2002)]
    fn a_coil_read_stays_within_its_charge() {
        answer_within_charge(&[function::READ_COILS, kani::any(), kani::any(), 0x07, 0xd0]);
    }
}

counted_proof! {
    /// A write of 1968 coils: the values read from the request and the
    /// reply.
    #[kani::unwind(1970)]
    fn a_coil_write_stays_within_its_charge() {
        let mut pdu = [0u8; 6 + 246];
        pdu[0] = function::WRITE_MULTIPLE_COILS;
        pdu[3..5].copy_from_slice(&MAX_WRITE_BITS.to_be_bytes());
        pdu[5] = 246;
        let values: [u8; 246] = kani::any();
        pdu[6..].copy_from_slice(&values);
        answer_within_charge(&pdu);
    }
}

counted_proof! {
    /// A read of 125 registers, and a write of 123.
    #[kani::unwind(128)]
    fn register_reads_and_writes_stay_within_their_charge() {
        if kani::any() {
            answer_within_charge(&[function::READ_HOLDING_REGISTERS, 0, 0, 0, 125]);
        } else {
            let mut pdu = [0u8; 6 + 246];
            pdu[0] = function::WRITE_MULTIPLE_REGISTERS;
            pdu[4] = 123;
            pdu[5] = 246;
            answer_within_charge(&pdu);
        }
    }
}

counted_proof! {
    /// Any read device identification request: it borrows the device's
    /// objects and writes one reply.
    #[kani::unwind(8)]
    fn identification_answers_stay_within_their_charge() {
        let code: u8 = kani::any();
        kani::assume(ReadDeviceId::from_code(code).is_some());
        let object: ObjectId = ObjectId(kani::any());
        answer_within_charge(&[
            function::ENCAPSULATED_INTERFACE,
            function::MEI_DEVICE_IDENTIFICATION,
            code,
            object.0,
        ]);
    }
}
