#![no_std]
//! Small engines on core's parts, translated and proved with them: an
//! engine on a pool whose connections own the buffers they were opened
//! with ([`pool`]), and RFC 863's Discard service as a layer, whose top
//! theorem shows the shape `#stack_shape` accepts ([`discard`]), and a
//! four-layer stack over it whose top theorem shows the stack's shape
//! ([`quiet_stack`]). The proofs are in `verification`.

pub mod discard;
pub mod pool;
pub mod quiet_stack;
