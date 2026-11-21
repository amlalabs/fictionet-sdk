//! Fictionet's stack behind smoltcp's interface.
//!
//! A program written against smoltcp 0.14 (`iface::{Interface, Config,
//! SocketSet}`, `phy::Device`, `socket::{tcp, udp}`, `time`, `wire`) runs on
//! this crate with its imports changed. Underneath is Fictionet's stack, as
//! Fictionet joins it: the IP engine in the interface; in each socket set,
//! TCP's host with its codec under it and UDP, routed by core's demux, and
//! the socket layer above them. This crate is a shell: it translates
//! smoltcp's calls into the socket layer's and reads back what the stack
//! keeps, moves packets between the device and IP, and moves items between
//! the machines. What differs from smoltcp is listed in [`iface`],
//! [`socket::tcp`] and [`socket::udp`].

pub mod iface;
pub mod phy;
pub mod socket;
pub mod storage;
pub mod time;
pub mod wire;

mod buf;
mod stack;

pub use buf::allocations;
