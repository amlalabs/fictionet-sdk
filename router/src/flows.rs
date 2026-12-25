//! The conversation a packet is part of: read from it, and written into it.

use fictionet_codec::checksum::{Internet, internet};
use fictionet_core::Address;
use fictionet_net::iface::{address_of, ip_of};
use fictionet_net::wire::{IpEndpoint, IpProtocol};
use fictionet_proto_ip::icmp::valid_v4_quote;
use fictionet_proto_ip::ip::protocol::{ICMP, TCP, UDP};
use fictionet_proto_ip::ipv6::{self, ICMPV6, Tail};

use crate::Refusal;
use crate::header::ipv4_header_len;
use crate::kinds::{same, same_family};

/// The two ends of a conversation, as one packet of it names them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Flow {
    /// TCP, UDP, `Icmp` or `Icmpv6`.
    pub protocol: IpProtocol,
    /// Who sent the packet.
    pub source: IpEndpoint,
    /// Who it is for.
    pub destination: IpEndpoint,
}

impl Flow {
    /// The flow of an answer.
    const fn turned(self) -> Self {
        Self {
            protocol: self.protocol,
            source: self.destination,
            destination: self.source,
        }
    }
}

/// What a packet carries, and where in it.
#[derive(Clone, Copy)]
enum Upper {
    /// A header of this protocol starts at `at`.
    Here { protocol: u8, at: usize },
    /// This protocol, whose header is in another fragment.
    Elsewhere(u8),
    /// The packet does not show it.
    Hidden,
}

/// Where the octets that name ports are.
#[derive(Clone, Copy)]
enum Ports {
    /// The source's, then the destination's.
    Both(usize),
    /// Only the source has one: an echo request.
    Source(usize),
    /// Only the destination has one: an echo reply.
    Destination(usize),
}

/// What `p`, a packet or the front of one, carries.
fn upper(p: &[u8]) -> Upper {
    if valid_v4_quote(p) {
        let protocol = p[9];
        if u16::from_be_bytes([p[6], p[7]]) & 0x1fff != 0 {
            return Upper::Elsewhere(protocol);
        }
        return Upper::Here {
            protocol,
            at: ipv4_header_len(p),
        };
    }
    let Some(fixed) = ipv6::fixed(p) else {
        return Upper::Hidden;
    };
    if let Some((protocol, at)) = ipv6::upper_skipping_ah(p, fixed.next_header, ipv6::HEADER) {
        return Upper::Here { protocol, at };
    }
    match ipv6::decode::<ipv6::Receiver>(p) {
        Ok(ipv6::Packet {
            tail: Tail::Fragment { at },
            ..
        }) => after_fragment(p[at]),
        Ok(ipv6::Packet {
            tail: Tail::NoNext { .. },
            ..
        }) => Upper::Elsewhere(ipv6::NO_NEXT),
        Ok(ipv6::Packet {
            tail:
                Tail::Ipsec {
                    protocol: ipv6::ESP,
                    ..
                },
            ..
        }) => Upper::Elsewhere(ipv6::ESP),
        _ => Upper::Hidden,
    }
}

/// What the fragments of an IPv6 packet carry that start with the header
/// `next`: hidden when that is one more extension header.
const fn after_fragment(next: u8) -> Upper {
    if (next == ipv6::ESP) | (next == ipv6::NO_NEXT) || ipv6::upper(&[], next, 0).is_some() {
        Upper::Elsewhere(next)
    } else {
        Upper::Hidden
    }
}

/// The protocol of the packet `p`.
pub fn protocol(p: &[u8]) -> Result<IpProtocol, Refusal> {
    match upper(p) {
        Upper::Here { protocol, .. } | Upper::Elsewhere(protocol) => Ok(protocol.into()),
        Upper::Hidden => Err(Refusal::Drop),
    }
}

/// Whether `protocol` is ICMP's for the IP version of `p`.
const fn is_icmp(p: &[u8], protocol: u8) -> bool {
    if p[0] >> 4 == 4 {
        protocol == ICMP
    } else {
        protocol == ICMPV6
    }
}

/// Whether an ICMP message of `protocol` and `kind` is an error.
const fn is_error(protocol: u8, kind: u8) -> bool {
    if protocol == ICMP {
        matches!(kind, 3 | 4 | 5 | 11 | 12)
    } else {
        kind < 128
    }
}

/// Where the packet that the ICMP error `p` quotes starts, or its end; `None`
/// for a packet that is no ICMP error.
const fn quote_of(p: &[u8], upper: Upper) -> Option<usize> {
    let Upper::Here { protocol, at } = upper else {
        return None;
    };
    if !is_icmp(p, protocol) || at >= p.len() {
        return None;
    }
    if !is_error(protocol, p[at]) {
        return None;
    }
    Some(if p.len() - at < 8 { p.len() } else { at + 8 })
}

/// Where `p`, a packet or the front of one, names its ports. `None` when it
/// has none.
const fn ports_of(p: &[u8], upper: Upper) -> Result<Option<Ports>, Refusal> {
    let (protocol, at) = match upper {
        Upper::Here { protocol, at } => (protocol, at),
        Upper::Elsewhere(protocol) => (protocol, p.len()),
        Upper::Hidden => return Err(Refusal::Drop),
    };
    let left = p.len().saturating_sub(at);
    if (protocol == TCP) | (protocol == UDP) {
        if left < 4 {
            return Err(Refusal::Drop);
        }
        return Ok(Some(Ports::Both(at)));
    }
    if !is_icmp(p, protocol) {
        return Ok(None);
    }
    if left < 8 {
        return Err(Refusal::Drop);
    }
    Ok(match (protocol, p[at]) {
        (ICMP, 8) | (ICMPV6, 128) => Some(Ports::Source(at + 4)),
        (ICMP, 0) | (ICMPV6, 129) => Some(Ports::Destination(at + 4)),
        _ => None,
    })
}

/// The source and destination addresses of `p`; zero for no IP packet.
pub const fn addresses(p: &[u8]) -> (Address, Address) {
    if let Some(fixed) = ipv6::fixed(p) {
        return (Address::v6(fixed.source), Address::v6(fixed.destination));
    }
    if p.len() < 20 {
        return (Address::v4(0), Address::v4(0));
    }
    (
        Address::V4([p[12], p[13], p[14], p[15]]),
        Address::V4([p[16], p[17], p[18], p[19]]),
    )
}

/// The addresses the packet `p` has once it is part of `changed`.
pub fn addresses_with(p: &[u8], changed: Option<Flow>) -> (Address, Address) {
    let (source, destination) = addresses(p);
    match (changed, read(p)) {
        (Some(new), Ok(Some(old))) => (
            follow(source, old.source, new.source),
            follow(destination, old.destination, new.destination),
        ),
        _ => (source, destination),
    }
}

/// `address`, one of a packet whose flow has `new` where it had `old`: that
/// of `new`, if the flow's changes.
const fn follow(address: Address, old: IpEndpoint, new: IpEndpoint) -> Address {
    let new = address_of(new.addr);
    if same(address_of(old.addr), new) {
        address
    } else {
        new
    }
}

/// The flow of `p`, a packet or the front of one, that is no ICMP error.
fn direct(p: &[u8], upper: Upper) -> Result<Option<Flow>, Refusal> {
    let Some(ports) = ports_of(p, upper)? else {
        return Ok(None);
    };
    let (source, destination) = match ports {
        Ports::Both(at) => (port_at(p, at), port_at(p, at + 2)),
        Ports::Source(at) => (port_at(p, at), 0),
        Ports::Destination(at) => (0, port_at(p, at)),
    };
    let (from, to) = addresses(p);
    Ok(Some(Flow {
        protocol: protocol(p)?,
        source: IpEndpoint::new(ip_of(from), source),
        destination: IpEndpoint::new(ip_of(to), destination),
    }))
}

/// Where the packet starts that says the flow of `p`: the one an ICMP error
/// quotes, else `p` itself, at 0. And what that one carries.
fn speaker(p: &[u8]) -> (usize, Upper) {
    let upper = upper(p);
    match quote_of(p, upper) {
        // It is of the same IP version, or no quote at all.
        Some(at) if at < p.len() && p[at] >> 4 != p[0] >> 4 => (at, Upper::Hidden),
        Some(at) => (at, self::upper(&p[at..])),
        None => (0, upper),
    }
}

/// `flow` of a packet as the one at `speaker` in it says it.
const fn as_said(speaker: usize, flow: Flow) -> Flow {
    if speaker > 0 { flow.turned() } else { flow }
}

/// The flow of the packet `p`.
pub fn read(p: &[u8]) -> Result<Option<Flow>, Refusal> {
    let (at, upper) = speaker(p);
    match direct(&p[at..], upper)? {
        Some(flow) => Ok(Some(as_said(at, flow))),
        None => Ok(None),
    }
}

/// Whether the packet `p` can say that it is part of `flow`.
pub fn may_say(p: &[u8], flow: Flow) -> Result<(), Refusal> {
    let (at, upper) = speaker(p);
    let said = &p[at..];
    let (Some(ports), Some(old)) = (ports_of(said, upper)?, direct(said, upper)?) else {
        return Err(Refusal::Drop);
    };
    let new = as_said(at, flow);
    let has_wrong_side = match ports {
        Ports::Both(_) => false,
        Ports::Source(_) => new.destination.port != 0,
        Ports::Destination(_) => new.source.port != 0,
    };
    let version = address_of(old.source.addr);
    if has_wrong_side
        | (u8::from(old.protocol) != u8::from(new.protocol))
        | !same_family(address_of(new.source.addr), version)
        | !same_family(address_of(new.destination.addr), version)
    {
        return Err(Refusal::Drop);
    }
    Ok(())
}

/// Makes the packet `p` part of `flow`, and changes its checksums with it
/// (RFC 1624), so that a wrong one stays wrong. Nothing changes when it can't
/// say `flow`.
pub fn write(p: &mut [u8], flow: Flow) -> Result<(), Refusal> {
    may_say(p, flow)?;
    let (at, upper) = speaker(p);
    let new = as_said(at, flow);
    if at == 0 {
        return write_direct(p, upper, new);
    }
    let (source, destination) = addresses_with(p, Some(flow));
    let quoted = &mut p[at..];
    let before = sum(quoted);
    write_direct(quoted, upper, new)?;
    let after = sum(quoted);
    // The message starts eight octets before what it quotes.
    let checksum = at - 6;
    amend(p, checksum, before, after);
    let (before, after) = write_addresses(p, source, destination);
    if p[0] >> 4 == 6 {
        amend(p, checksum, before, after);
    }
    Ok(())
}

/// [`write`] for `p`, a packet or the front of one, that is no ICMP error.
fn write_direct(p: &mut [u8], upper: Upper, flow: Flow) -> Result<(), Refusal> {
    let (Upper::Here { protocol, at }, Some(ports)) = (upper, ports_of(p, upper)?) else {
        return Err(Refusal::Drop);
    };
    let (source, destination) = (
        address_of(flow.source.addr),
        address_of(flow.destination.addr),
    );
    let (old, new) = write_addresses(p, source, destination);
    let checksum = match protocol {
        TCP => at + 16,
        UDP => at + 6,
        _ => at + 2,
    };
    let is_there = p.len() >= checksum + 2;
    // A UDP datagram may have none (RFC 768).
    let is_summed = is_there && !((protocol == UDP) & (port_at(p, checksum) == 0));
    if is_summed & (protocol != ICMP) {
        amend(p, checksum, old, new);
    }
    let (from, to) = (flow.source.port, flow.destination.port);
    match ports {
        Ports::Both(at) => {
            write_port(p, at, from, is_summed, checksum);
            write_port(p, at + 2, to, is_summed, checksum);
        }
        Ports::Source(at) => write_port(p, at, from, is_summed, checksum),
        Ports::Destination(at) => write_port(p, at, to, is_summed, checksum),
    }
    if is_summed & (protocol == UDP) && port_at(p, checksum) == 0 {
        put(p, checksum, 0xffff);
    }
    Ok(())
}

/// Writes the addresses into the IP header of `p`, and gives the sums of the
/// octets they took the place of and of theirs.
fn write_addresses(p: &mut [u8], source: Address, destination: Address) -> (u16, u16) {
    match (source, destination) {
        (Address::V4(source), Address::V4(destination)) => {
            let old = sum(&p[12..20]);
            p[12..16].copy_from_slice(&source);
            p[16..20].copy_from_slice(&destination);
            let new = sum(&p[12..20]);
            amend(p, 10, old, new);
            (old, new)
        }
        (Address::V6(source), Address::V6(destination)) => {
            let old = sum(&p[8..40]);
            p[8..24].copy_from_slice(&source);
            p[24..40].copy_from_slice(&destination);
            (old, sum(&p[8..40]))
        }
        _ => (0, 0),
    }
}

/// Writes `port` at `at`, and into the checksum at `checksum` if there is
/// one.
fn write_port(p: &mut [u8], at: usize, port: u16, is_summed: bool, checksum: usize) {
    let old = port_at(p, at);
    put(p, at, port);
    if is_summed {
        amend(p, checksum, old, port);
    }
}

/// The ones' complement sum of `octets`.
fn sum(octets: &[u8]) -> u16 {
    !internet(octets)
}

/// Changes the checksum at `at`, of octets of which those that summed up to
/// `old` now sum up to `new` (RFC 1624 section 3, equation 3).
fn amend(p: &mut [u8], at: usize, old: u16, new: u16) {
    let total = u64::from(!port_at(p, at)) + u64::from(!old) + u64::from(new);
    put(p, at, Internet::of_total(total).value());
}

/// The two octets at `at`.
const fn port_at(p: &[u8], at: usize) -> u16 {
    u16::from_be_bytes([p[at], p[at + 1]])
}

/// Writes `value` into the two octets at `at`.
const fn put(p: &mut [u8], at: usize, value: u16) {
    let [high, low] = value.to_be_bytes();
    p[at] = high;
    p[at + 1] = low;
}
