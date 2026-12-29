//! Short guides, one for each task. Every program in them is whole or needs
//! only what is said beside it, and runs as a test.

pub mod copies;
pub mod devices;
pub mod main_loop;
pub mod no_heap;
#[doc = include_str!("../docs/porting.md")]
pub mod porting {}
pub mod tcp;
pub mod udp;
