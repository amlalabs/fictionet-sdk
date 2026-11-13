//! A world with two sandboxes and no route out keeps what the agent's
//! sandbox sends inside the world and away from the other sandbox. See
//! `src/sandbox.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::sandbox::run(data));
