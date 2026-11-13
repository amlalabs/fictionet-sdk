//! The stream and datagram runners deliver every byte and datagram once and
//! in order, fire due timers, and end on cancellation. See `src/runners.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(&fictionet_fv::runners::Runners, data));
