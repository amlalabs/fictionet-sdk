#![no_std]
//! Small machines on core's parts, translated and proved with them: a stack
//! of three layers ([`stack`]) and an engine on a pool whose connections own
//! the buffers they were opened with ([`pool`]). The proofs are in
//! `verification`.

pub mod pool;
pub mod stack;
