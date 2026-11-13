//! The world's budget tree, the flat budgets of `fictionet-buf` and the
//! charged containers count what their holders hold, never more than a
//! limit, under any program of calls. See `src/budget.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::budget::run(data));
