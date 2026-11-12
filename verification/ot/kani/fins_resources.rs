//! Counted Kani proofs of the FINS/TCP server's answers, compiled into
//! `src/stdlib/services/ot/fins.rs` under `cfg(kani)`, with the counting
//! stubs of `verification/resources/kani/counting.rs`.
//!
//! The responder charges [`MOST_HELD`] before each answer. Each harness
//! builds a connection's server inside `measure`, opens it, and answers
//! one frame of a fixed shape, the largest of its command, then states
//! the two bounds: no moment holds more than `MOST_HELD`, and the bytes
//! asked for come to at most `MOST_HELD` too (per input byte 0, fixed
//! `MOST_HELD`: an answer copies a frame's text once, a write's data once,
//! and its reply's text once into a frame and once into a message).

use super::*;
use crate::counting::{counted_proof, measure, so_far};
use fictionet::stdlib::protocols::fins::{AreaData, CommandCode, Mode};

struct Quiet {
    identity: ControllerIdentity,
    configuration: ControllerConfiguration,
}

impl Controller for Quiet {
    fn read(&mut self, _: Area, _: MemoryAddress, out: &mut [u8]) -> Result<(), EndCode> {
        out.fill(0x5a);
        Ok(())
    }
    fn write(&mut self, _: Area, _: MemoryAddress, _: &[u8]) -> Result<(), EndCode> {
        Ok(())
    }
    fn run(&mut self, _: RunMode) -> Result<(), EndCode> {
        Ok(())
    }
    fn stop(&mut self) -> Result<(), EndCode> {
        Ok(())
    }
    fn identity(&self) -> &ControllerIdentity {
        &self.identity
    }
    fn configuration(&self) -> &ControllerConfiguration {
        &self.configuration
    }
    fn status(&self) -> ControllerStatus {
        ControllerStatus::new(Mode::Run)
    }
    fn node(&self) -> u8 {
        1
    }
}

/// Answers a frame of `code` and `text` on an opened connection built
/// inside the measure, and checks both bounds on the answer alone.
fn answer_within_charge(code: CommandCode, text: &[u8]) {
    let mut bytes = Vec::with_capacity(12 + text.len());
    bytes.extend_from_slice(&[0x80, 0, 2, 0, 0, 0, 0, 0, 0, 0, code.0, code.1]);
    bytes.extend_from_slice(text);
    let (_, _) = measure(|| {
        let mut server = TcpServer::new(Quiet {
            identity: ControllerIdentity::new(b"CJ2M-CPU32", b"02.01", AreaData::default())
                .unwrap(),
            configuration: ControllerConfiguration {
                bus_units: [0; 16],
                reserved: [0; 32],
                bus_masters: 0,
                racks: 1,
            },
        });
        server.opening = Opening::Open { client: 2 };
        let message = Message {
            error: ErrorCode::NORMAL,
            body: Body::Frame(bytes),
        };
        let before = so_far();
        let reply = server.answer(message);
        let after = so_far();
        assert!(after.peak - before.live <= MOST_HELD);
        assert!(after.requested - before.requested <= MOST_HELD);
        core::mem::forget(reply);
        core::mem::forget(server);
    });
}

counted_proof! {
    /// A read of 999 DM words, the most a response carries.
    #[kani::unwind(3)]
    fn a_memory_read_stays_within_its_charge() {
        answer_within_charge(CommandCode::MEMORY_AREA_READ, &[0x82, 0, 0, 0, 0x03, 0xe7]);
    }
}

counted_proof! {
    /// A write of 997 DM words, the most a command carries.
    #[kani::unwind(3)]
    fn a_memory_write_stays_within_its_charge() {
        let mut text = [0u8; 6 + 1994];
        text[..6].copy_from_slice(&[0x82, 0, 0, 0, 0x03, 0xe5]);
        answer_within_charge(CommandCode::MEMORY_AREA_WRITE, &text);
    }
}

counted_proof! {
    /// Every part of the controller's data, and its status and clock.
    #[kani::unwind(3)]
    fn controller_reads_stay_within_their_charge() {
        match kani::any::<u8>() % 5 {
            0 => answer_within_charge(CommandCode::CONTROLLER_DATA_READ, &[]),
            1 => answer_within_charge(CommandCode::CONTROLLER_DATA_READ, &[0]),
            2 => answer_within_charge(CommandCode::CONTROLLER_DATA_READ, &[1]),
            3 => answer_within_charge(CommandCode::CONTROLLER_STATUS_READ, &[]),
            _ => answer_within_charge(CommandCode::CLOCK_READ, &[]),
        }
    }
}
