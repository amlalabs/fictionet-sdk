//! The records on IP's sides for an engine on memory `M`, named by `M`
//! alone: `ip::Up<M>`, `ip::Request<M>` and the rest are the shared
//! interface records with every parameter filled in, so a user never spells
//! them.

use crate::engine::{self, Memory};

/// The packet handle of the network's packet pool.
pub type Packet<M> = <M as Memory>::Packet;

/// A datagram IP hands a transport (RECV), and takes back with a Port
/// Unreachable verdict.
pub type Datagram<M> = engine::Delivery<Packet<M>>;

/// An ICMP error IP hands the transport its quote names.
pub type Error<M> = engine::Errored<Packet<M>>;

/// What IP hands up, each item naming the protocol it is for.
pub type Up<M> = engine::Upward<Packet<M>>;

/// What a transport or the host's ICMP part asks of IP.
pub type Request<M> = engine::Request<Packet<M>>;

/// A SEND.
pub type Send<M> = engine::Send<Packet<M>>;

/// What the link gives IP.
pub type ToIp<M> = engine::Incoming<Packet<M>>;

/// What IP gives the link.
pub type FromIp<M> = engine::Downward<Packet<M>>;
