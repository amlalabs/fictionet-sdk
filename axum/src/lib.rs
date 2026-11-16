//! Web services inside a Fictionet world.
//!
//! [`serve`] is `axum::serve` for a world: it takes a listener from
//! `fictionet-tokio` and an axum `Router`, or any tower service of HTTP
//! requests. [`serve_connection`] does the same for one byte stream, and
//! [`request`] is the client's side. HTTP/1 is read and written by
//! Fictionet's own engine, `fictionet_engines::http1`, so a service sees
//! exactly the requests the engine accepts.
//!
//! Handlers are ordinary axum handlers. For time they hold the host's
//! `fictionet_tokio::Handle` in their state and call `sleep` on it. To call
//! another service in the world they open a `TcpStream` from the same
//! handle and pass it to [`request`].

mod ask;
mod connection;
mod exchange;
mod head;

pub use ask::request;
pub use exchange::{serve, serve_connection};
