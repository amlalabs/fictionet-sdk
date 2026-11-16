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
//! Tasks run in one of two ways.
//!
//! Started with [`Handle::spawn`], a task runs only inside the runtime's
//! `step`, on the world's clock. There is no tokio runtime underneath, so
//! the same world gives the same packets on every run. Such a task must not
//! use `tokio::net`, `tokio::time`, `tokio::spawn`, or a library that calls
//! them inside: they need a tokio runtime and fail without one.
//! `tokio::select!` picks its first branch at random unless it says
//! `biased;`. `tokio::sync` and `tokio::io` need no runtime and work.
//!
//! Started with `tokio::spawn` on a real tokio runtime, a task may use all
//! of tokio and any library built on it, and the sockets still carry its
//! bytes over the engines. The world is then stepped on the real clock, as
//! [`Handle::touched`] describes, and a run is not repeatable.
//!
//! In both ways a host that holds tasks cannot be cloned, so a world with a
//! `Runtime` in it cannot be forked. Engines wired as plain state machines
//! keep both properties.

mod runtime;
mod shared;
mod tcp;
mod udp;

pub use runtime::{Handle, Runtime};
pub use tcp::{TcpListener, TcpStream};
pub use udp::UdpSocket;
