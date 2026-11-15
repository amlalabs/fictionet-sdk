//! Tests of the recovery machine.
//!
//! `model` is RFC 9002 Appendix A and B written out a second time, in the
//! plainest way, as the thing to compare against. `schedule` makes random
//! runs of events. `follows` checks that the machine with NewReno does
//! what the model does on every run, and that the check catches a
//! controller that leaves the window alone on a loss. `holds` states what
//! must hold for every controller. `cases` are single behaviors the RFCs
//! state in words. `link` runs each controller over a simulated
//! bottleneck.

mod cases;
mod follows;
mod holds;
mod link;
mod model;
mod schedule;
