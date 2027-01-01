//! Send through the public ports, reporting every packet while the connection is open.

use super::{Below, Buf, Command, Engine, Msg, Out, Time, TransportOutput};
use std::vec::Vec;

pub fn accepted(e: &mut Engine, command: Command<Buf, u64>) {
    assert!(e.take_above(e.now(), command).is_ok());
}

pub fn sent(e: &mut Engine) -> Option<Out> {
    let out = e.give_below()?;
    if let TransportOutput::Packet(p) = &out {
        if !e.is_closed() {
            assert!(
                e.take_below(
                    e.now(),
                    Below::Transmitted {
                        epoch: p.epoch,
                        bytes: 64
                    }
                )
                .is_ok()
            );
        }
    }
    Some(out)
}

pub fn flush(e: &mut Engine) -> Vec<Out> {
    let mut result = Vec::new();
    loop {
        let ran = e.wake() == Some(Time::ZERO) && e.step(e.now());
        while let Some(out) = sent(e) {
            result.push(out);
        }
        if !ran {
            return result;
        }
    }
}

pub fn messages(e: &mut Engine) -> Vec<Msg<Buf, u64>> {
    flush(e)
        .into_iter()
        .filter_map(|out| match out {
            TransportOutput::Packet(p) => Some(p.message),
            _ => None,
        })
        .collect()
}
