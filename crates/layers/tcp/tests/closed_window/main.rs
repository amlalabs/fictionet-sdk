//! What a closed send window does to a connection (RFC 9293 section 3.8.6.1),
//! seen from outside: the calls the stack makes on TCP, segments in and
//! segments out.

#[path = "../common/heap.rs"]
mod heap;
#[path = "../wire/mod.rs"]
mod wire;

mod again;
mod budget;
mod ecn;
mod edge;
mod end;
mod opens;
mod peer;
mod probe;
mod put_off;
mod reader;
mod restart;
mod reused;
mod silence;
