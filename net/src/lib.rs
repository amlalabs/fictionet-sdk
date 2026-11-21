//! Fictionet's stack behind smoltcp's interface.
//!
//! A program written against smoltcp 0.14 (`iface::{Interface, Config,
//! SocketSet}`, `phy::Device`, `socket::{tcp, udp}`, `time`, `wire`) runs on
//! this crate with its imports changed. Underneath are only Fictionet's
//! engines: the IP engine, one TCP connection engine per TCP socket and one
//! UDP engine per UDP socket, stepped by [`iface::Interface::poll`]. The
//! buffers a socket is made with are the ones its engine works in.
//!
//! This crate is the shell around the engines, outside the translated
//! code, as the packet pool is: it reads the device, keeps the sockets in
//! the caller's storage and moves packets between the engines. What differs
//! from smoltcp is listed in [`iface`], [`socket::tcp`] and
//! [`socket::udp`].

pub mod iface;
pub mod phy;
pub mod socket;
pub mod storage;
pub mod time;
pub mod wire;

mod buf;
mod segment;

pub use buf::allocations;
