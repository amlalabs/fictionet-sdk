//! Children over a mux keeps its credit, slots and jobs. See
//! `src/children.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(&fictionet_fv::children::ChildrenSpec, data));
