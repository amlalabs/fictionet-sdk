//! The goodput bench's recovery check, run with the tests: on 10M/200ms,
//! 1G/1ms and two flows at 100M/50ms, this crate's Reno repairs the losses
//! of its first slow-start overshoot without a retransmission timeout, and
//! its goodput is at least smoltcp Reno's (`check_recovery` in
//! `benches/goodput.rs`, which also runs it under `cargo test --benches`).
#![cfg(feature = "socket-tcp-cubic")]
#![allow(missing_docs)]

#[allow(dead_code)]
#[path = "../benches/goodput.rs"]
mod goodput;

#[test]
fn reno_repairs_the_first_loss_episode_without_a_timeout() {
    goodput::check_recovery();
}
