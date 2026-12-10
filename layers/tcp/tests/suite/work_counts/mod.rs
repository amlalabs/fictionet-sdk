//! The rounds of TCP's loops and the storage callbacks of its calls, counted
//! natively on two sizes, against the loop bounds of
//! `layers/tcp/verification/work/TcpWork/Loops` and the call bounds of
//! `stack/verification/work/StackWork/Tcp/Bounds.lean`.

mod counting;
mod flight;
mod hosts;
mod plan;
mod prepare;
mod runs;
