#![no_std]
#![forbid(unsafe_code)]
// The lints whose fix Aeneas cannot translate (CONTRIBUTING.md, "Lints").
#![allow(
    clippy::question_mark,
    reason = "`?` on an Option translates to the Try axioms of Aeneas's library"
)]
#![allow(
    clippy::option_if_let_else,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    reason = "Option::map_or, map_or_else and unwrap_or are axioms in Aeneas's library"
)]
#![allow(
    clippy::cast_possible_truncation,
    reason = "the checked conversion, TryFrom between integers, is an axiom in Aeneas's library"
)]
#![allow(
    clippy::needless_bitwise_bool,
    reason = "with `&&` or `||` before an early return, Aeneas copies the rest of the \
              function once per operand; `&` and `|` keep one copy"
)]
#![allow(
    clippy::manual_div_ceil,
    clippy::manual_is_multiple_of,
    reason = "div_ceil and is_multiple_of are standard-library calls Aeneas's library lacks"
)]
#![allow(
    clippy::collapsible_if,
    clippy::manual_map,
    reason = "a collapsed `if` is a let chain, a join Charon copies the rest of the function \
              into; `Option::map` takes a closure Aeneas translates to an axiom"
)]
#![allow(
    clippy::manual_let_else,
    clippy::single_match_else,
    reason = "Aeneas translates each `match` arm as written; a let-else with a \
              diverging block is kept where it reads as the spec's `do`"
)]
//! The IP/transport seam (RFC 1122 3.4, the interface between IP and the
//! transport layer): the one machine between the IP engine (`engines/ip`)
//! and the transports above it, the TCP host (`engines/tcp`, `host`) and
//! UDP (`engines/udp`), with no I/O. Written from the seam's spec
//! (`specs/agreement`, `TcpIpAgreement.lean`, unit A1).
//!
//! IP has one upward output, so one machine takes it and matches on the
//! protocol number. The seam has two faces, each written out, as core's
//! byte-stream pipe has two: it gives up the TCP host's inputs and UDP's,
//! and takes from above the TCP host's requests and UDP's. It holds
//! neither host and decides nothing an RFC gives to TCP, UDP or IP.
//!
//! From below: a delivery to TCP is released to IP in the same step; its
//! octets are decoded strictly over IP's pseudo-header (RFC 9293 3.1,
//! MUST-2 and MUST-3) and go up as the host's segment, or are dropped. A
//! delivery to UDP goes up as UDP's datagram and is held until UDP's
//! verdict, one per datagram: a release or a Port Unreachable request
//! (RFC 1122 4.1.3.1). Any other delivery is released. An ICMP error goes to the transport it quotes
//! (RFC 9293 3.9.2.2, RFC 1122 4.1.3.3). A new Path MTU goes to every TCP
//! connection that has sent on that path (RFC 1191 6.2, RFC 8201 5.2).
//! IP's other outputs are no transport's.
//!
//! From above: a segment or a datagram goes down as IP's send of its
//! octets, advice as IP's advice (RFC 1122 3.4 `ADVISE_DELIVPROB`).
//!
//! State is fixed by the types: up to `P` items for the TCP host and the
//! last `P` connections that sent, one item for UDP, `H` deliveries waiting
//! on UDP's verdict, and one message for IP.

#[cfg(test)]
extern crate std;

mod tcp;
mod udp;
mod wire;

#[cfg(test)]
mod tests;

use fictionet_codec::parse::Span;
use fictionet_core::endpoints::{Advice, Ip};
use fictionet_core::net::Address;
use fictionet_core::{Down, Holds, Piece, Queue, Room, SM, Source, Time, Up, Wake};
use fictionet_engine_ip as ip;
use fictionet_engine_ip::{Buffer, Held};
use fictionet_engine_tcp::host as tcp_host;
use fictionet_engine_udp as udp_engine;

/// Why the seam discarded something.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    /// A delivery to TCP that is not a valid segment (`wire::decode`).
    Undecodable,
    /// A segment from the host that has no encoding: its options pass forty
    /// octets, or it passes what IP carries.
    Unencodable,
    /// An ICMP error whose quotation names no pair or addresses, or for TCP
    /// one that is not an error.
    UnreadableReport,
}

impl DropReason {
    const fn index(self) -> usize {
        match self {
            Self::Undecodable => 0,
            Self::Unencodable => 1,
            Self::UnreadableReport => 2,
        }
    }
}

/// A delivery to UDP waiting on UDP's verdict: its handle and family.
#[derive(Clone, Copy)]
struct Waiting {
    handle: ip::Handle,
    ipv6: bool,
}

/// The seam: up to `P` inputs for the TCP host and the last `P`
/// connections that sent, one input for UDP, at most `H` deliveries
/// waiting on UDP's verdict, and IP's view `V` (the one the hosts take).
pub struct IpTransport<B, V, const P: usize, const H: usize> {
    view: V,
    /// What goes up to the TCP host, oldest first.
    tcp_up: Queue<tcp_host::IpInput<B>, P>,
    /// What goes up to UDP.
    udp_up: Option<udp_engine::IpInput<Piece<B>>>,
    /// What goes down to IP: at most the answer to one input.
    down: Option<ip::Message<B>>,
    /// Deliveries to UDP waiting on its verdict, oldest first.
    held: Queue<Waiting, H>,
    pairs: tcp::Pairs<P>,
    drops: [u64; 3],
}

/// The core address an IP address is.
const fn core_address(a: &ip::Address) -> Address {
    match a {
        ip::Address::V4(x) => Address::V4(*x),
        ip::Address::V6(x) => Address::V6(*x),
    }
}

/// The IP address a core address is.
const fn ip_address(a: &Address) -> ip::Address {
    match a {
        Address::V4(x) => ip::Address::V4(*x),
        Address::V6(x) => ip::Address::V6(*x),
    }
}

/// The range from `start` to `end` of `buf`.
fn held<B: Clone>(buf: &B, start: usize, end: usize) -> Held<B> {
    Held {
        buf: buf.clone(),
        span: Span { start, end },
    }
}

/// The octets of `h` from `from` on, as a range of its buffer.
fn piece<B: AsRef<[u8]> + Clone>(h: &Held<B>, from: usize) -> Piece<B> {
    let n = h.bytes().len();
    let mut p = Piece::new(h.buf.clone());
    Source::<u8>::skip(&mut p, h.span.start + from);
    p.truncate(n.saturating_sub(from));
    p
}

/// RFC 1122 3.4 `ADVISE_DELIVPROB`, as a transport passes it on.
const fn advise<B>(a: &Advice) -> ip::Message<B> {
    ip::Message::Advise {
        positive: a.positive,
        local: ip_address(&a.local_address),
        remote: ip_address(&a.remote),
        tos: a.tos,
    }
}

impl<B: Buffer, V: Ip, const P: usize, const H: usize> IpTransport<B, V, P, H> {
    /// A seam over IP's view `view` with nothing held, or none when it could
    /// hold nothing for the TCP host or no delivery for UDP (`P` or `H` is
    /// zero).
    #[must_use]
    pub fn new(view: V) -> Option<Self> {
        if (P == 0) | (H == 0) {
            return None;
        }
        Some(Self {
            view,
            tcp_up: Queue::new(),
            udp_up: None,
            down: None,
            held: Queue::new(),
            pairs: tcp::Pairs::new(),
            drops: [0; 3],
        })
    }

    /// How many items it dropped for `reason`.
    #[must_use]
    pub const fn drops(&self, reason: DropReason) -> u64 {
        self.drops[reason.index()]
    }

    const fn drop_for(&mut self, reason: DropReason) {
        let at = reason.index();
        self.drops[at] = self.drops[at].saturating_add(1);
    }

    /// The spec's `roomBelow`: nothing held for any neighbor, and a place
    /// for a delivery to UDP.
    #[must_use]
    pub const fn room_below(&self) -> bool {
        self.tcp_up.is_empty() & self.udp_up.is_none() & self.down.is_none() & (self.held.len() < H)
    }

    /// The spec's `roomAbove`, for either face: nothing held for IP.
    #[must_use]
    pub const fn room_above(&self) -> bool {
        self.down.is_none()
    }

    /// One of IP's outputs (the spec's `fromBelow`).
    fn below(&mut self, output: ip::Output<B>) {
        match output {
            ip::Output::Deliver(d, handle) => {
                let kept = if d.protocol == wire::UDP {
                    self.udp_deliver(&d, handle)
                } else {
                    if d.protocol == wire::TCP {
                        self.tcp_deliver(&d);
                    }
                    false
                };
                if !kept {
                    self.down = Some(ip::Message::ReleaseDelivery(handle));
                }
            }
            ip::Output::TransportError(e) => {
                if e.protocol == wire::TCP {
                    self.tcp_report(&e);
                } else if e.protocol == wire::UDP {
                    self.udp_report(&e);
                }
            }
            ip::Output::PathMtuChanged(notice) => self.tcp_path(&notice),
            _ => {}
        }
    }
}

/// From below: IP's outputs, one while nothing is held.
impl<B: Buffer, V: Ip, const P: usize, const H: usize> SM<Up<ip::Output<B>>>
    for IpTransport<B, V, P, H>
{
    fn step<I: Source<Up<ip::Output<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        let mut going = self.room_below();
        while going {
            match inputs.next() {
                Some(Up(output)) => {
                    self.below(output);
                    did = true;
                    going = self.room_below();
                }
                None => going = false,
            }
        }
        if did { Some(now) } else { None }
    }
}

/// From above, the TCP face: the host's requests, while nothing is held for
/// IP.
impl<B: Buffer, V: Ip, const P: usize, const H: usize> SM<Down<tcp_host::IpOutput<B>>>
    for IpTransport<B, V, P, H>
{
    fn step<I: Source<Down<tcp_host::IpOutput<B>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        let mut going = self.room_above();
        while going {
            match inputs.next() {
                Some(Down(output)) => {
                    self.tcp_request(output);
                    did = true;
                    going = self.room_above();
                }
                None => going = false,
            }
        }
        if did { Some(now) } else { None }
    }
}

/// From above, the UDP face: UDP's requests, while nothing is held for IP.
impl<B: Buffer, V: Ip, const P: usize, const H: usize> SM<Down<udp_engine::IpOutput<Piece<B>>>>
    for IpTransport<B, V, P, H>
{
    fn step<I: Source<Down<udp_engine::IpOutput<Piece<B>>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        let mut going = self.room_above();
        while going {
            match inputs.next() {
                Some(Down(output)) => {
                    self.udp_request(output);
                    did = true;
                    going = self.room_above();
                }
                None => going = false,
            }
        }
        if did { Some(now) } else { None }
    }
}

/// Upward, the TCP face: the host's inputs, oldest first.
impl<B, V, const P: usize, const H: usize> Source<Up<tcp_host::IpInput<B>>>
    for IpTransport<B, V, P, H>
{
    fn next(&mut self) -> Option<Up<tcp_host::IpInput<B>>> {
        match self.tcp_up.pop() {
            Some(input) => Some(Up(input)),
            None => None,
        }
    }
}

/// Upward, the UDP face: UDP's input.
impl<B, V, const P: usize, const H: usize> Source<Up<udp_engine::IpInput<Piece<B>>>>
    for IpTransport<B, V, P, H>
{
    fn next(&mut self) -> Option<Up<udp_engine::IpInput<Piece<B>>>> {
        match self.udp_up.take() {
            Some(input) => Some(Up(input)),
            None => None,
        }
    }
}

/// Downward: the message for IP.
impl<B, V, const P: usize, const H: usize> Source<Down<ip::Message<B>>>
    for IpTransport<B, V, P, H>
{
    fn next(&mut self) -> Option<Down<ip::Message<B>>> {
        match self.down.take() {
            Some(message) => Some(Down(message)),
            None => None,
        }
    }
}

impl<B, V, const P: usize, const H: usize> Holds<Up<tcp_host::IpInput<B>>>
    for IpTransport<B, V, P, H>
{
    fn holds(&self) -> bool {
        !self.tcp_up.is_empty()
    }
}

impl<B, V, const P: usize, const H: usize> Holds<Up<udp_engine::IpInput<Piece<B>>>>
    for IpTransport<B, V, P, H>
{
    fn holds(&self) -> bool {
        self.udp_up.is_some()
    }
}

impl<B, V, const P: usize, const H: usize> Holds<Down<ip::Message<B>>> for IpTransport<B, V, P, H> {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

impl<B: Buffer, V: Ip, const P: usize, const H: usize> Room<Up<ip::Output<B>>>
    for IpTransport<B, V, P, H>
{
    fn room(&self) -> bool {
        self.room_below()
    }
}

impl<B: Buffer, V: Ip, const P: usize, const H: usize> Room<Down<tcp_host::IpOutput<B>>>
    for IpTransport<B, V, P, H>
{
    fn room(&self) -> bool {
        self.room_above()
    }
}

impl<B: Buffer, V: Ip, const P: usize, const H: usize> Room<Down<udp_engine::IpOutput<Piece<B>>>>
    for IpTransport<B, V, P, H>
{
    fn room(&self) -> bool {
        self.room_above()
    }
}

/// The seam has no timers (the spec's `tick` does nothing).
impl<B, V, const P: usize, const H: usize> Wake for IpTransport<B, V, P, H> {
    fn wake(&self) -> Option<Time> {
        None
    }
}
