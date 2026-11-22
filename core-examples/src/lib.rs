#![no_std]
//! A small engine on core's pool, translated and proved with it: an engine
//! whose connections own the buffers they were opened with ([`pool`]). The
//! proofs are in `verification`.

pub mod pool;
