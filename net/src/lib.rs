//! Fictionet's stack behind smoltcp's interface.
//!
//! A program written against smoltcp 0.14 (`iface::{Interface, Config,
//! SocketSet}`, `phy::Device`, `socket::{tcp, udp}`, `time`, `wire`) runs on
//! this crate with its imports changed. Underneath is Fictionet's fused
//! stack: the link, IP, TCP and UDP layers (`fictionet_layer_*`), each
//! written alone, joined by core's `Chain` and `Pair` and fused by the
//! compiler into one pass per frame. This crate is a shell: it moves frames
//! between the device and the stack, and translates smoltcp's calls into
//! the rows' own. What differs from smoltcp is listed in [`iface`],
//! [`socket::tcp`] and [`socket::udp`].

pub mod iface;
pub mod phy;
pub mod socket;
pub mod storage;
pub mod time;
pub mod wire;
