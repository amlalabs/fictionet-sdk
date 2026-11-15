#![no_std]

//! QUIC as state machines.
//!
//! [`recovery`] is loss detection and congestion control, RFC 9002: one
//! machine that is told of each packet sent, each acknowledgment, and the
//! time, and says which packets were lost, when it next wants to run, and
//! how much may be in flight.

extern crate alloc;

pub mod recovery;
