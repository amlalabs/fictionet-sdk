#![no_std]

//! The SSH server engine: the transport (RFC 4253), user authentication
//! (RFC 4252) and connection (RFC 4254) layers of one connection, above a
//! packet adapter, with no I/O.
//!
//! Make the server of a connection with [`Server::builder`], on the caller's
//! microsecond clock.
//! [`Server::take_below`] takes a decoded message and its original payload.
//! The adapter also reports identification, failures and sent packet sizes
//! through [`Below`]. [`Server::take_above`] takes an application [`Command`].
//! Cryptography, codec measurements and local policy remain with [`World`]
//! and [`Accounts`].
//!
//! Call [`Server::step`] after intake, after making room, or at [`Server::wake`].
//! Drain [`Server::give_below`] to the adapter and [`Server::give_above`] to the
//! application. An output packet needs a [`Below::Transmitted`] report
//! before the next normal packet can leave. Call `step` again when
//! `wake` gives zero. An older time never moves the clock backwards.
//!
//! [`Server::room_below`] checks admission for a decoded packet. Adapter
//! reports, including the sent size, have their own ordering checks.
//! [`Server::room_above`] checks space for the most demanding command.
//! A read or an answer can still make progress when a send would wait.
//!
//! Both ports return the original item on [`TakeError::Busy`]. Keep
//! that item for retry before offering a later one on the same port.
//! A protocol refusal is a separate result.
//!
//! ```
//! use fictionet_core::Time;
//! use fictionet_engine_ssh::{Accounts, Bytes, Msg, Server, TakeError, World};
//!
//! # fn offer<B: Bytes, W: World<B>, A: Accounts<B>>(
//! #     server: &mut Server<B, W, A>, now: Time, message: Msg<B, W::Num>, payload: B,
//! # ) -> Result<Option<(Msg<B, W::Num>, B)>, TakeError<(Msg<B, W::Num>, B)>> {
//! let retry = match server.take_below(now, (message, payload)) {
//!     Ok(()) => None,
//!     Err(TakeError::Busy(packet)) => Some(packet),
//!     Err(other) => return Err(other),
//! };
//! server.step(now);
//! # Ok(retry)
//! # }
//! ```
//!
//! Performance: every queue is allocated at setup with the size the spec
//! bounds it to, and nothing in a data step allocates. Message bytes are
//! owned ranges `B` of the adapter's buffers, moved from input to output
//! without copying. There is no dynamic dispatch.

extern crate alloc;

#[cfg(test)]
extern crate std;

mod auth;
mod builder;
mod connection;
mod engine;
mod names;
mod ring;
mod step;
mod types;
mod world;

pub use builder::{BuildError, Builder, Setting};
pub use engine::{
    Authentication, Channel, Exchange, Opening, PendingRequest, Segment, Server, Strict,
};
pub use ring::{Ordered, Ring, Slab};
pub use step::{Below, Command, TakeError, preamble_ok, reason_sendable};
pub use types::{
    AuthMethod, AuthRequest, ChanReq, ChanType, Dimension, GlobalReq, Ident, KexInit, Method,
    Methods, Msg, Negotiated, Notice, Packet, TerminalMode, TransportOutput, number,
};
pub use world::{Accounts, Bytes, Field, Forward, Group, HashAlg, Kex, World};

#[cfg(test)]
mod tests;
