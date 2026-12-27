#![no_std]
//! Small engines on core's parts, translated and proved with them: RFC
//! 863's Discard service as a layer, whose top theorem shows the shape
//! `#stack_shape` accepts ([`discard`]), and a four-layer stack over it
//! whose top theorem shows the stack's shape ([`quiet_stack`]). The proofs
//! are in `verification`.

pub mod discard;
pub mod quiet_stack;
