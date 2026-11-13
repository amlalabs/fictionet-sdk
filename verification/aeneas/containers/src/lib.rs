//! Extraction roots that use the shipping fixed container module.

pub use fictionet_buf::{Audit, FIXED_PLACES, Fork, Held};

#[path = "../../../../buf/src/store/fixed.rs"]
pub mod fixed;

pub use fixed::{Fifo, Seq, Table};
