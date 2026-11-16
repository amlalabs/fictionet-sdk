//! Async Rust inside a Fictionet world.
//!
//! A [`Runtime`] is one host: its TCP and UDP engines, the tasks that run on
//! it, and their clock. To the world it is a state machine like any engine.
//! It takes TCP segments and UDP datagrams, gives them back, and says when
//! it next wants a step. Tasks are ordinary futures. They hold a [`Handle`]
//! and use [`TcpListener`], [`TcpStream`] and [`UdpSocket`], which have the
//! shape of tokio's types and implement tokio's `AsyncRead` and
//! `AsyncWrite`, so code and libraries written against those traits run
//! unchanged.
//!
//! There is no tokio runtime underneath. Tokio finds its reactor and its
//! timer through a thread-local, and its timer reads the real clock. Here
//! every socket and timer is made from a `Handle` passed in by hand, time is
//! the world's, and a task runs only inside the runtime's `step`. The same
//! world gives the same packets on every run.
//!
//! What a task must not use: `tokio::net`, `tokio::time`, `tokio::spawn`,
//! and libraries that call them inside. They need a tokio runtime and fail
//! without one. `tokio::select!` picks its first branch at random unless it
//! says `biased;`. `tokio::sync` and `tokio::io` need no runtime and work.

mod runtime;
mod shared;
mod tcp;
mod udp;

pub use runtime::{Handle, Runtime};
pub use tcp::{TcpListener, TcpStream};
pub use udp::UdpSocket;
