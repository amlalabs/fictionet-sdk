//! Counted Kani proofs of the MELSEC 3E server's answers, compiled into
//! `src/stdlib/services/ot/slmp.rs` under `cfg(kani)`, with the counting
//! stubs of `verification/resources/kani/counting.rs`.
//!
//! The responder charges [`MOST_HELD`] before each answer. Each harness
//! builds a server inside `measure`, answers one request of a fixed shape,
//! the largest of its command, and states the two bounds: no moment holds
//! more than `MOST_HELD`, and the bytes asked for come to at most
//! `MOST_HELD` too (per input byte 0, fixed `MOST_HELD`: an answer reads
//! into one scratch, packs it into one data buffer, and copies a write's
//! values once).

use super::*;
use crate::counting::{counted_proof, measure, so_far};
use fictionet::stdlib::protocols::slmp::{MAX_BIT_POINTS, MAX_WORD_POINTS, Route};

/// A station whose every read gives the same values and every write
/// succeeds.
struct Echo;

impl Station for Echo {
    fn read_words(&mut self, _: Device, _: u32, out: &mut [u16]) -> Result<(), EndCode> {
        out.fill(0x1234);
        Ok(())
    }
    fn read_bits(&mut self, _: Device, _: u32, out: &mut [bool]) -> Result<(), EndCode> {
        out.fill(true);
        Ok(())
    }
    fn write_words(&mut self, _: Device, _: u32, _: &[u16]) -> Result<(), EndCode> {
        Ok(())
    }
    fn write_bits(&mut self, _: Device, _: u32, _: &[bool]) -> Result<(), EndCode> {
        Ok(())
    }
    fn cpu_model(&self) -> CpuModel {
        CpuModel {
            name: *b"R08CPU          ",
            code: 0x4801,
        }
    }
    fn run(&mut self, _: bool, _: Clear) -> Result<(), EndCode> {
        Ok(())
    }
    fn stop(&mut self) -> Result<(), EndCode> {
        Ok(())
    }
}

fn answer_within_charge(command: u16, subcommand: u16, data: &[u8]) {
    let request = Request {
        route: Route::default(),
        timer: 4,
        command,
        subcommand,
        data: data.to_vec(),
    };
    let (_, _) = measure(|| {
        let mut server = Server::new(Echo);
        let before = so_far();
        let reply = server.answer(Frame::Request(request));
        let after = so_far();
        assert!(after.peak - before.live <= MOST_HELD);
        assert!(after.requested - before.requested <= MOST_HELD);
        core::mem::forget(reply);
        core::mem::forget(server);
    });
}

counted_proof! {
    /// A read of 7168 bits, the most a batch read in bit units moves.
    #[kani::unwind(7170)]
    fn a_bit_read_stays_within_its_charge() {
        let [p0, p1] = MAX_BIT_POINTS.to_le_bytes();
        answer_within_charge(0x0401, 1, &[0, 0, 0, 0x90, p0, p1]);
    }
}

counted_proof! {
    /// A read and a write of 960 words.
    #[kani::unwind(962)]
    fn word_reads_and_writes_stay_within_their_charge() {
        let [p0, p1] = MAX_WORD_POINTS.to_le_bytes();
        if kani::any() {
            answer_within_charge(0x0401, 0, &[0, 0, 0, 0xa8, p0, p1]);
        } else {
            let mut data = [0u8; 6 + 1920];
            data[..6].copy_from_slice(&[0, 0, 0, 0xa8, p0, p1]);
            answer_within_charge(0x1401, 0, &data);
        }
    }
}

counted_proof! {
    /// The CPU model, remote control, and a command the station lacks.
    #[kani::unwind(12)]
    fn other_answers_stay_within_their_charge() {
        match kani::any::<u8>() % 4 {
            0 => answer_within_charge(0x0101, 0, &[]),
            1 => answer_within_charge(0x1001, 0, &[1, 0, 0, 0]),
            2 => answer_within_charge(0x1002, 0, &[1, 0]),
            _ => answer_within_charge(0x0619, 0, &[1, 0, 0x41]),
        }
    }
}
