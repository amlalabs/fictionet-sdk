#![no_std]
//! A small engine on core's parts, translated and proved with them: an
//! engine on a pool whose connections own the buffers they were opened
//! with ([`pool`]). The proofs are in `verification`.

pub mod pool;
