//! The rounds of TCP's loops and the storage callbacks of its calls, counted
//! natively on two sizes, against the loop bounds of
//! `crates/layers/tcp/verification/work/TcpWork/Loops` and the call bounds of
//! `crates/stack/verification/work/StackWork/Tcp/Bounds.lean`.

mod arrive;
mod arrive_row;
mod calls;
mod counting;
mod flight;
mod hosts;
mod plan;
mod prepare;
mod runs;
mod write;
