//! IPv4 and IPv6 addresses, prefixes, the address rules hosts and routers
//! follow, and a route table of fixed capacity that picks the longest
//! matching prefix.
//!
//! The spec is the `AddressesRoutes` package in
//! `core/verification/address-spec` (RFC 791, RFC 1122, RFC 3927, RFC 4007,
//! RFC 4291, RFC 4632); `core/verification/routes` proves this file against
//! its `ImplementationObligations`.
//!
//! Configuration lists (a host's addresses, its groups, the aggregates a
//! router generates) are read through `Source`: a copy of the list is pulled
//! from front to back, so a list of any length works and nothing is copied
//! into the table. Only routes are stored, in `N` fixed rows.

use crate::Source;
use crate::table::Matches;

/// An IPv4 or IPv6 address, as the number its bytes spell big-endian
/// (RFC 791 3.1, RFC 4291 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    /// An IPv4 address.
    V4(u32),
    /// An IPv6 address.
    V6(u128),
}

/// The addresses whose first `length` bits are those of `address`
/// (RFC 4632 3.1, RFC 4291 2.3). The bits after `length` are kept but never
/// read. A length of zero covers every address of its family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prefix {
    address: Address,
    length: u8,
}

/// The number of bits of an address of this family.
const fn width(address: Address) -> u8 {
    match address {
        Address::V4(_) => 32,
        Address::V6(_) => 128,
    }
}

impl Prefix {
    /// The prefix, or `None` when `length` is longer than the address.
    #[must_use]
    pub const fn new(address: Address, length: u8) -> Option<Self> {
        if length > width(address) {
            return None;
        }
        Some(Self { address, length })
    }

    /// The address the prefix was made from.
    #[must_use]
    pub const fn address(&self) -> Address {
        self.address
    }

    /// The number of leading bits that count.
    #[must_use]
    pub const fn length(&self) -> u8 {
        self.length
    }
}

/// Whether the first `length` bits of two IPv4 addresses agree.
const fn same_lead4(a: u32, b: u32, length: u8) -> bool {
    if length == 0 {
        return true;
    }
    if length >= 32 {
        return a == b;
    }
    let shift = 32 - length as u32;
    (a >> shift) == (b >> shift)
}

/// Whether the first `length` bits of two IPv6 addresses agree.
const fn same_lead6(a: u128, b: u128, length: u8) -> bool {
    if length == 0 {
        return true;
    }
    if length >= 128 {
        return a == b;
    }
    let shift = 128 - length as u32;
    (a >> shift) == (b >> shift)
}

/// Whether `address` is in `prefix`. Never across families, so no IPv4
/// address is in an IPv6 prefix, mapped or not (RFC 4632 3.1, RFC 4291 2.3).
#[must_use]
pub const fn contains(prefix: Prefix, address: Address) -> bool {
    match prefix.address {
        Address::V4(network) => match address {
            Address::V4(value) => same_lead4(network, value, prefix.length),
            Address::V6(_) => false,
        },
        Address::V6(network) => match address {
            Address::V4(_) => false,
            Address::V6(value) => same_lead6(network, value, prefix.length),
        },
    }
}

/// The prefix's address with every bit after the prefix cleared.
#[must_use]
pub const fn network(prefix: Prefix) -> Address {
    match prefix.address {
        Address::V4(value) => {
            if prefix.length == 0 {
                return Address::V4(0);
            }
            if prefix.length >= 32 {
                return Address::V4(value);
            }
            let shift = 32 - prefix.length as u32;
            Address::V4((value >> shift) << shift)
        }
        Address::V6(value) => {
            if prefix.length == 0 {
                return Address::V6(0);
            }
            if prefix.length >= 128 {
                return Address::V6(value);
            }
            let shift = 128 - prefix.length as u32;
            Address::V6((value >> shift) << shift)
        }
    }
}

/// Reads an address from exactly 4 bytes (IPv4) or 16 (IPv6), first byte
/// highest. Any other count is `None`: nothing is padded or cut. At most
/// one byte past the address is pulled.
pub fn decode<S: Source<u8>>(ipv6: bool, bytes: &mut S) -> Option<Address> {
    let wanted: u32 = if ipv6 { 16 } else { 4 };
    let mut value: u128 = 0;
    let mut count: u32 = 0;
    loop {
        match bytes.next() {
            None => break,
            Some(byte) => {
                if count == wanted {
                    return None;
                }
                value = value * 256 + u128::from(byte);
                count += 1;
            }
        }
    }
    if count != wanted {
        return None;
    }
    if ipv6 {
        return Some(Address::V6(value));
    }
    Some(Address::V4(value as u32))
}

/// The address ranges hosts treat specially (RFC 1122 3.2.1.3, RFC 3927,
/// RFC 4291 2.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// 0.0.0.0 or `::`.
    Unspecified,
    /// 127.0.0.0/8 or `::1`.
    Loopback,
    /// 224.0.0.0/4 or `FF00::/8`.
    Multicast,
    /// 169.254.0.0/16 or `FE80::/10`.
    LinkLocal,
    /// 255.255.255.255; IPv6 has none.
    LimitedBroadcast,
    /// Any other address.
    Ordinary,
}

const fn classify4(n: u32) -> Class {
    if n == 0 {
        return Class::Unspecified;
    }
    if n >> 24 == 127 {
        return Class::Loopback;
    }
    if n >> 28 == 14 {
        return Class::Multicast;
    }
    if n >> 16 == 0xa9fe {
        return Class::LinkLocal;
    }
    if n == 0xffff_ffff {
        return Class::LimitedBroadcast;
    }
    Class::Ordinary
}

const fn classify6(n: u128) -> Class {
    if n == 0 {
        return Class::Unspecified;
    }
    if n == 1 {
        return Class::Loopback;
    }
    if n >> 120 == 255 {
        return Class::Multicast;
    }
    if n >> 118 == 0x3fa {
        return Class::LinkLocal;
    }
    Class::Ordinary
}

/// The special range `address` is in, `Ordinary` when none. `FE80::/10` is
/// link-local here; site-local `FEC0::/10` is ordinary (RFC 4291 2.5.7).
#[must_use]
pub const fn classify(address: Address) -> Class {
    match address {
        Address::V4(n) => classify4(n),
        Address::V6(n) => classify6(n),
    }
}

const fn is_multicast(class: Class) -> bool {
    matches!(class, Class::Multicast)
}

const fn is_loopback(class: Class) -> bool {
    matches!(class, Class::Loopback)
}

const fn is_link_local(class: Class) -> bool {
    matches!(class, Class::LinkLocal)
}

const fn is_limited_broadcast(class: Class) -> bool {
    matches!(class, Class::LimitedBroadcast)
}

/// Whether `wanted` is in the IPv4 list.
fn holds4<L: Source<u32> + Copy>(list: L, wanted: u32) -> bool {
    let mut rest = list;
    loop {
        match rest.next() {
            None => return false,
            Some(item) => {
                if item == wanted {
                    return true;
                }
            }
        }
    }
}

/// Whether `wanted` is in the IPv6 list.
fn holds6<L: Source<u128> + Copy>(list: L, wanted: u128) -> bool {
    let mut rest = list;
    loop {
        match rest.next() {
            None => return false,
            Some(item) => {
                if item == wanted {
                    return true;
                }
            }
        }
    }
}

/// An IPv4 host's address configuration (RFC 1122 3.2.1.3, 3.3.6).
///
/// Its addresses, the broadcast addresses it recognizes on receive (which
/// may include the 0 forms, 0.0.0.0 among them), the groups it has joined,
/// and its send form for the limited broadcast. The send form is a
/// separate setting from what is recognized on receive.
#[derive(Clone, Copy)]
pub struct Host4<L> {
    /// The host's own addresses.
    pub own: L,
    /// The broadcast addresses it recognizes on receive.
    pub broadcast: L,
    /// The multicast groups it has joined.
    pub groups: L,
    /// `true` when the interface was set to send the limited broadcast in
    /// the 0 form, 0.0.0.0, instead of the standard 255.255.255.255.
    pub zero_form_send: bool,
}

/// 0.0.0.0/8: "this host on this network" (RFC 1122 3.2.1.3 (a), (b)).
const fn this_network4(a: u32) -> bool {
    a >> 24 == 0
}

/// A broadcast destination: 255.255.255.255 or a configured one.
fn broadcast4<L: Source<u32> + Copy>(host: Host4<L>, a: u32) -> bool {
    if a == 0xffff_ffff {
        return true;
    }
    holds4(host.broadcast, a)
}

/// A broadcast address a source must not be; 0.0.0.0 is the initializing
/// host, even where it is also a configured broadcast destination.
fn broadcast_source4<L: Source<u32> + Copy>(host: Host4<L>, a: u32) -> bool {
    if a == 0 {
        return false;
    }
    broadcast4(host, a)
}

/// Whether the host may send from `source` to `destination` (RFC 1122
/// 3.2.1.3, 3.3.6). `outside`: the packet leaves the host;
/// `link_broadcast`: it goes in a link-layer broadcast.
pub fn may_send4<L: Source<u32> + Copy>(
    host: Host4<L>,
    initializing: bool,
    outside: bool,
    link_broadcast: bool,
    source: u32,
    destination: u32,
) -> bool {
    if !source_ok4(host, initializing, source) {
        return false;
    }
    if !destination_ok4(&host, destination) {
        return false;
    }
    if !stays_ok4(outside, source, destination) {
        return false;
    }
    link_ok4(host, link_broadcast, destination)
}

/// The source rule: one of the host's own addresses outside 0.0.0.0/8, or
/// any 0.0.0.0/8 address while initializing; never a broadcast or
/// multicast address (RFC 1122 3.2.1.3 (a)-(f)).
fn source_ok4<L: Source<u32> + Copy>(host: Host4<L>, initializing: bool, source: u32) -> bool {
    let allowed = if this_network4(source) {
        initializing
    } else {
        holds4(host.own, source)
    };
    if !allowed {
        return false;
    }
    if broadcast_source4(host, source) {
        return false;
    }
    !is_multicast(classify4(source))
}

/// 0.0.0.0 on an interface set to send the 0 form of the limited
/// broadcast (RFC 1122 3.3.6).
const fn zero_send4<L>(host: &Host4<L>, a: u32) -> bool {
    if a != 0 {
        return false;
    }
    host.zero_form_send
}

/// The destination rule: nothing in 0.0.0.0/8 except the 0 form of the
/// limited broadcast where it was chosen (RFC 1122 3.2.1.3 (a), 3.3.6).
const fn destination_ok4<L>(host: &Host4<L>, destination: u32) -> bool {
    if !this_network4(destination) {
        return true;
    }
    zero_send4(host, destination)
}

/// A packet that leaves the host has no loopback end (RFC 1122 3.2.1.3 (g)).
const fn stays_ok4(outside: bool, source: u32, destination: u32) -> bool {
    if !outside {
        return true;
    }
    if is_loopback(classify4(source)) {
        return false;
    }
    !is_loopback(classify4(destination))
}

/// A link-layer broadcast carries only an IP broadcast or multicast
/// (RFC 1122 3.3.6).
fn link_ok4<L: Source<u32> + Copy>(host: Host4<L>, link_broadcast: bool, destination: u32) -> bool {
    if !link_broadcast {
        return true;
    }
    if broadcast4(host, destination) {
        return true;
    }
    if zero_send4(&host, destination) {
        return true;
    }
    is_multicast(classify4(destination))
}

/// Whether a packet addressed to `destination` is for this host.
fn destined4<L: Source<u32> + Copy>(host: Host4<L>, external: bool, destination: u32) -> bool {
    let to = classify4(destination);
    let external_loopback = external & is_loopback(to);
    if external_loopback {
        return false;
    }
    if holds4(host.own, destination) {
        return true;
    }
    if broadcast4(host, destination) {
        return true;
    }
    if is_multicast(to) {
        return holds4(host.groups, destination);
    }
    false
}

/// Whether the host delivers a packet from `source` to `destination`;
/// otherwise it discards it silently (RFC 1122 3.2.1.3). `external`: it
/// arrived on an interface other than loopback.
pub fn receive4<L: Source<u32> + Copy>(
    host: Host4<L>,
    external: bool,
    source: u32,
    destination: u32,
) -> bool {
    if !destined4(host, external, destination) {
        return false;
    }
    if broadcast_source4(host, source) {
        return false;
    }
    let from = classify4(source);
    if is_multicast(from) {
        return false;
    }
    let external_loopback = external & is_loopback(from);
    if external_loopback {
        return false;
    }
    true
}

/// Whether the packet must go straight to the destination on the link,
/// through no router: either end is link-local (RFC 3927 2.6.2).
#[must_use]
pub const fn must_send_direct4(source: u32, destination: u32) -> bool {
    if is_link_local(classify4(source)) {
        return true;
    }
    is_link_local(classify4(destination))
}

/// Whether a router may forward the packet: no link-local, loopback or
/// limited broadcast end (RFC 3927 2.7, RFC 1122 3.2.1.3).
#[must_use]
pub const fn may_forward4(source: u32, destination: u32) -> bool {
    if must_send_direct4(source, destination) {
        return false;
    }
    let from = classify4(source);
    let to = classify4(destination);
    if is_loopback(from) {
        return false;
    }
    if is_loopback(to) {
        return false;
    }
    if is_limited_broadcast(from) {
        return false;
    }
    !is_limited_broadcast(to)
}

/// The 4-bit multicast scope (RFC 4291 2.7).
const fn scope6(a: u128) -> u8 {
    ((a >> 112) & 15) as u8
}

/// The scope, with reserved scope 15 as global (14).
const fn effective_scope6(a: u128) -> u8 {
    let scope = scope6(a);
    if scope == 15 {
        return 14;
    }
    scope
}

/// `FF01::1` and `FF02::1` (RFC 4291 2.7.1).
const fn all_nodes6(a: u128) -> bool {
    if a == 0xff01_0000_0000_0000_0000_0000_0000_0001 {
        return true;
    }
    a == 0xff02_0000_0000_0000_0000_0000_0000_0001
}

/// `FF01::2`, `FF02::2` and `FF05::2` (RFC 4291 2.7.1).
const fn all_routers6(a: u128) -> bool {
    if a == 0xff01_0000_0000_0000_0000_0000_0000_0002 {
        return true;
    }
    if a == 0xff02_0000_0000_0000_0000_0000_0000_0002 {
        return true;
    }
    a == 0xff05_0000_0000_0000_0000_0000_0000_0002
}

/// The solicited-node group of `a`: `FF02::1:FF00:0/104` and the last 24
/// bits of `a` (RFC 4291 2.7.1).
#[must_use]
pub const fn solicited_node6(a: u128) -> u128 {
    0xff02_0000_0000_0000_0000_0001_ff00_0000 + (a & 0xff_ffff)
}

/// Whether `a` may be assigned to an interface as unicast or anycast
/// (RFC 4291 2.5.2, 2.5.3, 2.5.6). `physical`: not a loopback interface.
#[must_use]
pub const fn assignable6(physical: bool, a: u128) -> bool {
    if a == 0 {
        return false;
    }
    let class = classify6(a);
    if is_multicast(class) {
        return false;
    }
    let physical_loopback = physical && a == 1;
    if physical_loopback {
        return false;
    }
    if is_link_local(class) {
        return a >> 64 == 0xfe80_0000_0000_0000;
    }
    true
}

/// Whether `a` may be used in a routing header (RFC 4291 2.5.2, 2.7).
#[must_use]
pub const fn routing_address6(a: u128) -> bool {
    if a == 0 {
        return false;
    }
    !is_multicast(classify6(a))
}

/// Whether the multicast address `a` may be a group: the reserved flag is
/// zero, and a permanent group id is neither reserved nor a predefined id
/// at the wrong scope (RFC 4291 2.7, 2.7.1).
#[must_use]
pub const fn multicast_assignment6(a: u128) -> bool {
    if !is_multicast(classify6(a)) {
        return false;
    }
    if (a >> 119) & 1 != 0 {
        return false;
    }
    if (a >> 116) & 1 != 0 {
        return true;
    }
    let group = a & 0xffff_ffff_ffff_ffff_ffff_ffff_ffff;
    if group == 0 {
        return false;
    }
    if group == 1 {
        return all_nodes6(a);
    }
    if group == 2 {
        return all_routers6(a);
    }
    if group >> 24 == 0x1ff {
        return scope6(a) == 2;
    }
    true
}

/// One interface of an IPv6 node (RFC 4291 2.6, 2.8).
///
/// Whether it is physical or loopback, the label of its link (interfaces
/// on one link share it, RFC 4007 5), its unicast and anycast addresses,
/// its groups, and the subnets it routes for.
#[derive(Clone, Copy)]
pub struct Interface6<A, P, K> {
    /// Whether it is a physical interface, not a loopback one.
    pub physical: bool,
    /// Whether it is the loopback interface.
    pub loopback: bool,
    /// The label of its link; interfaces on one link share it.
    pub link: K,
    /// Its unicast addresses.
    pub unicast: A,
    /// Its anycast addresses.
    pub anycast: A,
    /// The multicast groups it has joined.
    pub groups: A,
    /// The subnets it routes for; `node_valid6` allows them only on a router.
    pub router_subnets: P,
}

/// An IPv6 node: whether it is a router, and its interfaces.
#[derive(Clone, Copy)]
pub struct Node6<I> {
    /// Whether the node is a router.
    pub router: bool,
    /// Its interfaces.
    pub interfaces: I,
}

/// Whether `a` is the solicited-node group of an address in the list.
fn solicits6<L: Source<u128> + Copy>(list: L, a: u128) -> bool {
    let mut rest = list;
    loop {
        match rest.next() {
            None => return false,
            Some(item) => {
                if solicited_node6(item) == a {
                    return true;
                }
            }
        }
    }
}

/// Whether `a` is the subnet-router anycast address of a listed subnet.
fn subnet_router6<P: Source<Prefix> + Copy>(subnets: P, a: u128) -> bool {
    let mut rest = subnets;
    loop {
        match rest.next() {
            None => return false,
            Some(prefix) => match network(prefix) {
                Address::V4(_) => {}
                Address::V6(n) => {
                    if n == a {
                        return true;
                    }
                }
            },
        }
    }
}

/// Whether `a` is a unicast or anycast address of the interface.
fn has6<A: Source<u128> + Copy, P, K>(owned: &Interface6<A, P, K>, a: u128) -> bool {
    if holds6(owned.unicast, a) {
        return true;
    }
    holds6(owned.anycast, a)
}

/// Whether an interface on the arrival link (or, for an address that is not
/// link-local, any interface) has `a` as its unicast or anycast address.
fn owned6<A, P, K, I>(interfaces: I, link: K, a: u128) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
    K: Matches<K> + Copy,
    I: Source<Interface6<A, P, K>> + Copy,
{
    let local = is_link_local(classify6(a));
    let mut rest = interfaces;
    loop {
        match rest.next() {
            None => return false,
            Some(owned) => {
                if has6(&owned, a) {
                    if !local {
                        return true;
                    }
                    if owned.link.matches(&link) {
                        return true;
                    }
                }
            }
        }
    }
}

/// Whether a node must recognize `a` as its own on `arrival` (RFC 4291
/// 2.8, RFC 4007 5).
pub fn required6<A, P, K, I>(node: Node6<I>, arrival: Interface6<A, P, K>, a: u128) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
    K: Matches<K> + Copy,
    I: Source<Interface6<A, P, K>> + Copy,
{
    if holds6(arrival.unicast, a) {
        return true;
    }
    if holds6(arrival.anycast, a) {
        return true;
    }
    if a == 1 {
        return true;
    }
    if owned6(node.interfaces, arrival.link, a) {
        return true;
    }
    if all_nodes6(a) {
        return true;
    }
    if holds6(arrival.groups, a) {
        return true;
    }
    if solicits6(arrival.unicast, a) {
        return true;
    }
    if solicits6(arrival.anycast, a) {
        return true;
    }
    if !node.router {
        return false;
    }
    if all_routers6(a) {
        return true;
    }
    subnet_router6(arrival.router_subnets, a)
}

/// Whether a packet to `destination` arriving on `arrival` is for the node.
fn destined6<A, P, K, I>(
    node: Node6<I>,
    arrival: Interface6<A, P, K>,
    external: bool,
    destination: u128,
) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
    K: Matches<K> + Copy,
    I: Source<Interface6<A, P, K>> + Copy,
{
    if destination == 0 {
        return false;
    }
    let external_loopback = external && destination == 1;
    if external_loopback {
        return false;
    }
    let scope_zero = is_multicast(classify6(destination)) && scope6(destination) == 0;
    if scope_zero {
        return false;
    }
    required6(node, arrival, destination)
}

/// Whether the node delivers a packet from `source` to `destination` that
/// arrived on `arrival`. It drops forbidden destinations, and a multicast
/// source or a loopback source from outside (RFC 4291 2.5.3, 2.7).
pub fn receive6<A, P, K, I>(
    node: Node6<I>,
    arrival: Interface6<A, P, K>,
    external: bool,
    source: u128,
    destination: u128,
) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
    K: Matches<K> + Copy,
    I: Source<Interface6<A, P, K>> + Copy,
{
    if !destined6(node, arrival, external, destination) {
        return false;
    }
    if is_multicast(classify6(source)) {
        return false;
    }
    !(external && source == 1)
}

/// Whether an interface of the node has `a` as unicast or anycast.
fn assigned6<A, P, K, I>(interfaces: I, a: u128) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
    K: Matches<K> + Copy,
    I: Source<Interface6<A, P, K>> + Copy,
{
    let mut rest = interfaces;
    loop {
        match rest.next() {
            None => return false,
            Some(owned) => {
                if has6(&owned, a) {
                    return true;
                }
            }
        }
    }
}

/// Whether the node may send from `source` to `destination` (RFC 4291
/// 2.5.2, 2.5.3, 2.7). `outside`: the packet leaves the node.
pub fn may_send6<A, P, K, I>(node: Node6<I>, outside: bool, source: u128, destination: u128) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
    K: Matches<K> + Copy,
    I: Source<Interface6<A, P, K>> + Copy,
{
    if !source_ok6(node, outside, source) {
        return false;
    }
    destination_ok6(outside, destination)
}

/// The source rule: an address of one of the node's interfaces, the
/// unspecified address, or loopback that stays in the node; never
/// multicast (RFC 4291 2.5.2, 2.5.3, 2.7).
fn source_ok6<A, P, K, I>(node: Node6<I>, outside: bool, source: u128) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
    K: Matches<K> + Copy,
    I: Source<Interface6<A, P, K>> + Copy,
{
    let allowed = if source == 0 {
        true
    } else if source == 1 {
        !outside
    } else {
        assigned6(node.interfaces, source)
    };
    if !allowed {
        return false;
    }
    !is_multicast(classify6(source))
}

/// The destination rule: never unspecified, never loopback outside the
/// node, and a multicast destination has a nonzero scope, a zero reserved
/// flag, and interface-local scope only inside the node (RFC 4291 2.5.2,
/// 2.5.3, 2.7).
const fn destination_ok6(outside: bool, destination: u128) -> bool {
    if destination == 0 {
        return false;
    }
    let leaving_loopback = outside && destination == 1;
    if leaving_loopback {
        return false;
    }
    if !is_multicast(classify6(destination)) {
        return true;
    }
    let scope = scope6(destination);
    if scope == 0 {
        return false;
    }
    if (destination >> 119) & 1 != 0 {
        return false;
    }
    !(scope == 1 && outside)
}

/// Whether every address in the list may be assigned, with its
/// solicited-node group joined.
fn assignments_valid6<L: Source<u128> + Copy>(list: L, physical: bool, groups: L) -> bool {
    let mut rest = list;
    loop {
        match rest.next() {
            None => return true,
            Some(a) => {
                if !assignable6(physical, a) {
                    return false;
                }
                if !holds6(groups, solicited_node6(a)) {
                    return false;
                }
            }
        }
    }
}

/// Whether every group may be a group.
fn groups_valid6<L: Source<u128> + Copy>(groups: L) -> bool {
    let mut rest = groups;
    loop {
        match rest.next() {
            None => return true,
            Some(a) => {
                if !multicast_assignment6(a) {
                    return false;
                }
            }
        }
    }
}

/// Whether the subnet-router anycast address of every subnet is configured.
fn subnets_valid6<L: Source<u128> + Copy, P: Source<Prefix> + Copy>(
    subnets: P,
    anycast: L,
) -> bool {
    let mut rest = subnets;
    loop {
        match rest.next() {
            None => return true,
            Some(prefix) => match network(prefix) {
                Address::V4(_) => return false,
                Address::V6(n) => {
                    if !holds6(anycast, n) {
                        return false;
                    }
                }
            },
        }
    }
}

/// Whether the list holds a link-local address.
fn has_link_local6<L: Source<u128> + Copy>(list: L) -> bool {
    let mut rest = list;
    loop {
        match rest.next() {
            None => return false,
            Some(a) => {
                if is_link_local(classify6(a)) {
                    return true;
                }
            }
        }
    }
}

/// Whether the list is empty.
fn empty<T, P: Source<T> + Copy>(list: P) -> bool {
    let mut rest = list;
    rest.next().is_none()
}

/// Whether one interface is configured as RFC 4291 2.5-2.8 requires.
fn interface_valid6<A, P, K>(router: bool, iface: &Interface6<A, P, K>) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
{
    if !assignments_valid6(iface.unicast, iface.physical, iface.groups) {
        return false;
    }
    if !assignments_valid6(iface.anycast, iface.physical, iface.groups) {
        return false;
    }
    if !groups_valid6(iface.groups) {
        return false;
    }
    if !subnets_valid6(iface.router_subnets, iface.anycast) {
        return false;
    }
    let link_ok = if iface.loopback {
        !iface.physical
    } else {
        has_link_local6(iface.unicast)
    };
    if !link_ok {
        return false;
    }
    if router {
        return true;
    }
    empty(iface.router_subnets)
}

/// Whether every interface of the node is configured as RFC 4291 2.5-2.8
/// requires: valid assignments, explicit anycast, joined solicited-node
/// groups, a link-local address on every interface but loopback.
pub fn node_valid6<A, P, K, I>(node: Node6<I>) -> bool
where
    A: Source<u128> + Copy,
    P: Source<Prefix> + Copy,
    I: Source<Interface6<A, P, K>> + Copy,
{
    let mut rest = node.interfaces;
    loop {
        match rest.next() {
            None => return true,
            Some(iface) => {
                if !interface_valid6(node.router, &iface) {
                    return false;
                }
            }
        }
    }
}

/// Where a router would forward a packet, as the world draws its
/// boundaries: whether it leaves on the link it came from, and whether it
/// stays in the region of a scope it came from (RFC 4007 5).
pub trait Zones {
    /// Whether the packet leaves on the link it came from.
    fn same_link(&self) -> bool;
    /// Whether the packet stays in the region of multicast scope `scope`
    /// (RFC 4291 2.7) it came from.
    fn same_region(&self, scope: u8) -> bool;
}

/// Whether a router may forward the packet between the two interfaces
/// `zones` describes (RFC 4291 2.5.2, 2.5.3, 2.5.6, 2.7; RFC 4007 5).
pub fn may_forward6<Z: Zones>(zones: &Z, source: u128, destination: u128) -> bool {
    if source == 0 {
        return false;
    }
    if source == 1 {
        return false;
    }
    if destination == 0 {
        return false;
    }
    if destination == 1 {
        return false;
    }
    let from = classify6(source);
    if is_multicast(from) {
        return false;
    }
    let to = classify6(destination);
    let link_local = is_link_local(from) || is_link_local(to);
    let off_link = if link_local {
        !zones.same_link()
    } else {
        false
    };
    if off_link {
        return false;
    }
    if !is_multicast(to) {
        return true;
    }
    multicast_forward6(zones, destination)
}

/// Whether a multicast destination may cross from one interface to the
/// other: never interface-local or scope 0, link-local only on one link,
/// and other scopes below global only inside their region (RFC 4291 2.7,
/// RFC 4007 5).
fn multicast_forward6<Z: Zones>(zones: &Z, destination: u128) -> bool {
    let scope = scope6(destination);
    if scope == 0 {
        return false;
    }
    if scope == 1 {
        return false;
    }
    let leaves_link = if scope == 2 {
        !zones.same_link()
    } else {
        false
    };
    if leaves_link {
        return false;
    }
    let effective = effective_scope6(destination);
    if effective == 14 {
        return true;
    }
    zones.same_region(effective)
}

/// What a route does with a packet: send it to a next hop, or drop it on
/// purpose (RFC 4632 5.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action<T> {
    /// Send the packet to this next hop.
    Forward(T),
    /// Drop the packet.
    Discard,
}

/// A prefix and what to do with packets it covers (RFC 4632 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route<T> {
    /// The destinations the route covers.
    pub prefix: Prefix,
    /// What to do with a packet for one of them.
    pub action: Action<T>,
}

/// At most `N` routes, in the order they were added.
///
/// A lookup reads each
/// route once and picks the longest prefix that covers the address, the
/// first added among equals (RFC 4632 5.1). An insert into a full table is
/// refused and changes nothing.
pub struct RouteTable<T, const N: usize> {
    rows: [Option<Route<T>>; N],
    count: usize,
}

impl<T: Copy, const N: usize> RouteTable<T, N> {
    /// A table with no routes.
    #[must_use]
    pub fn new() -> Self {
        Self {
            rows: core::array::from_fn(|_| None),
            count: 0,
        }
    }

    /// The number of routes.
    pub const fn len(&self) -> usize {
        self.count
    }

    /// Whether there are no routes.
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The route at `at`, in the order added.
    pub const fn get(&self, at: usize) -> Option<Route<T>> {
        if at >= self.count {
            return None;
        }
        self.rows[at]
    }

    /// Adds `route` after the others, or returns `false` when the table is
    /// full.
    pub const fn insert(&mut self, route: Route<T>) -> bool {
        if self.count >= N {
            return false;
        }
        self.rows[self.count] = Some(route);
        self.count += 1;
        true
    }

    /// Removes the route at `at`, keeping the others in order. Nothing
    /// changes when there is no route there.
    pub const fn erase(&mut self, at: usize) {
        if at >= self.count {
            return;
        }
        let mut to = at;
        while to + 1 < self.count {
            self.rows[to] = self.rows[to + 1];
            to += 1;
        }
        self.rows[to] = None;
        self.count = to;
    }

    /// The longest route covering `wanted`, the first added among equals;
    /// `None` when no route covers it.
    pub const fn lookup(&self, wanted: Address) -> Option<Route<T>> {
        let mut best: Option<Route<T>> = None;
        let mut at = 0;
        while at < self.count {
            best = longer(best, self.rows[at], wanted);
            at += 1;
        }
        best
    }
}

impl<T: Copy, const N: usize> Default for RouteTable<T, N> {
    fn default() -> Self {
        Self::new()
    }
}

/// The route to keep after looking at `row`: `row` when it covers `wanted`
/// with a longer prefix than `best`, else `best`.
const fn longer<T: Copy>(
    best: Option<Route<T>>,
    row: Option<Route<T>>,
    wanted: Address,
) -> Option<Route<T>> {
    match row {
        None => best,
        Some(route) => {
            if !contains(route.prefix, wanted) {
                return best;
            }
            match best {
                None => Some(route),
                Some(kept) => {
                    if route.prefix.length > kept.prefix.length {
                        return Some(route);
                    }
                    best
                }
            }
        }
    }
}

/// Whether forwarding by `selected` keeps a router's duty for the
/// aggregate it generates: a destination inside the aggregate is forwarded
/// only by a longer prefix, else dropped (RFC 4632 5.1 rule 2).
const fn aggregate_safe<T: Copy>(
    aggregate: Prefix,
    wanted: Address,
    selected: Option<Route<T>>,
) -> bool {
    if !contains(aggregate, wanted) {
        return true;
    }
    match selected {
        None => true,
        Some(route) => match route.action {
            Action::Discard => true,
            Action::Forward(_) => aggregate.length < route.prefix.length,
        },
    }
}

/// Whether `selected` is safe for every generated aggregate.
fn aggregates_safe<T: Copy, G: Source<Prefix> + Copy>(
    generated: G,
    wanted: Address,
    selected: Option<Route<T>>,
) -> bool {
    let mut rest = generated;
    loop {
        match rest.next() {
            None => return true,
            Some(aggregate) => {
                if !aggregate_safe(aggregate, wanted, selected) {
                    return false;
                }
            }
        }
    }
}

/// A table holding every route pulled from `rows`, or `None` when they do
/// not fit in `N`.
fn fill<T: Copy, R: Source<Route<T>>, const N: usize>(rows: &mut R) -> Option<RouteTable<T, N>> {
    let mut table = RouteTable::new();
    loop {
        match rows.next() {
            None => return Some(table),
            Some(route) => {
                if !table.insert(route) {
                    return None;
                }
            }
        }
    }
}

/// A router's routes and the aggregates it generates (RFC 4632 5.1, 5.2).
///
/// Its lookup takes the table's longest match and drops a packet inside a
/// generated aggregate unless a longer prefix forwards it, whatever rows
/// the table holds; no discard row is needed. The aggregates change only
/// when the router is configured again.
pub struct Router<T, G, const N: usize> {
    table: RouteTable<T, N>,
    generated: G,
}

impl<T: Copy, G: Source<Prefix> + Copy, const N: usize> Router<T, G, N> {
    /// A router generating `generated` with the routes pulled from `rows`,
    /// or `None` when they do not fit in `N`.
    pub fn configure<R: Source<Route<T>>>(generated: G, rows: &mut R) -> Option<Self> {
        fill(rows).map(|table| Self { table, generated })
    }

    /// Replaces the routes with those pulled from `rows`, keeping the
    /// aggregates; `false`, and nothing changed, when they do not fit.
    pub fn replace<R: Source<Route<T>>>(&mut self, rows: &mut R) -> bool {
        match fill(rows) {
            None => false,
            Some(table) => {
                self.table = table;
                true
            }
        }
    }

    /// The route for `wanted`: the table's longest match when it is safe for
    /// every generated aggregate, else `None` (drop).
    pub fn lookup(&self, wanted: Address) -> Option<Route<T>> {
        let selected = self.table.lookup(wanted);
        if aggregates_safe(self.generated, wanted, selected) {
            return selected;
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A list read front to back.
    #[derive(Clone, Copy)]
    struct List<'a, T>(&'a [T]);

    impl<T: Copy> Source<T> for List<'_, T> {
        fn next(&mut self) -> Option<T> {
            let (first, rest) = self.0.split_first()?;
            self.0 = rest;
            Some(*first)
        }
    }

    #[derive(Clone, Copy)]
    struct Label(u32);

    impl Matches<Self> for Label {
        fn matches(&self, key: &Self) -> bool {
            self.0 == key.0
        }
    }

    fn v4(a: u32, length: u8) -> Prefix {
        Prefix::new(Address::V4(a), length).unwrap()
    }

    fn route(prefix: Prefix, hop: u32) -> Route<u32> {
        Route {
            prefix,
            action: Action::Forward(hop),
        }
    }

    #[test]
    fn the_longest_prefix_wins_and_ties_go_to_the_first() {
        let mut table: RouteTable<u32, 4> = RouteTable::new();
        assert!(table.insert(route(v4(0, 0), 1)));
        assert!(table.insert(route(v4(0xc0a8_0000, 16), 2)));
        assert!(table.insert(route(v4(0xc0a8_4100, 24), 3)));
        assert!(table.insert(route(v4(0xc0a8_41ff, 24), 4)));
        assert!(!table.insert(route(v4(0, 32), 5)));
        let hop = |t: &RouteTable<u32, 4>, a| match t.lookup(Address::V4(a)) {
            Some(Route {
                action: Action::Forward(h),
                ..
            }) => h,
            _ => 0,
        };
        assert_eq!(hop(&table, 0xc0a8_4101), 3);
        assert_eq!(hop(&table, 0xc0a8_0101), 2);
        assert_eq!(hop(&table, 0x0a00_0001), 1);
        table.erase(2);
        assert_eq!(hop(&table, 0xc0a8_4101), 4);
        table.erase(9);
        assert_eq!(table.len(), 3);
        assert_eq!(table.lookup(Address::V6(1)), None);
    }

    #[test]
    fn an_aggregate_drops_what_no_longer_route_forwards() {
        let rows = [route(v4(0xc0a8_0000, 16), 1), route(v4(0xc0a8_4100, 24), 2)];
        let generated = [v4(0xc0a8_4000, 19)];
        let mut router: Router<u32, List<'_, Prefix>, 2> =
            Router::configure(List(&generated), &mut List(&rows)).unwrap();
        assert_eq!(router.lookup(Address::V4(0xc0a8_4101)), Some(rows[1]));
        assert_eq!(router.lookup(Address::V4(0xc0a8_4201)), None);
        assert_eq!(router.lookup(Address::V4(0xc0a8_0101)), Some(rows[0]));
        assert!(!router.replace(&mut List(&[rows[0], rows[1], rows[0]])));
        assert!(router.replace(&mut List(&rows[..1])));
        assert_eq!(router.lookup(Address::V4(0xc0a8_4101)), None);
    }

    #[test]
    fn addresses_decode_from_exact_lengths() {
        assert_eq!(
            decode(false, &mut List(&[192, 0, 2, 1])),
            Some(Address::V4(0xc000_0201))
        );
        assert_eq!(decode(false, &mut List(&[192, 0, 2])), None);
        assert_eq!(decode(false, &mut List(&[192, 0, 2, 1, 0])), None);
        assert_eq!(decode(true, &mut List(&[0; 16])), Some(Address::V6(0)));
        assert!(contains(v4(0xc000_0200, 31), Address::V4(0xc000_0201)));
        assert!(!contains(v4(0, 0), Address::V6(0)));
        assert_eq!(network(v4(0xc000_02ff, 24)), Address::V4(0xc000_0200));
    }

    #[test]
    fn hosts_follow_rfc_1122() {
        let own = [0xc000_0201];
        let broadcast = [0xc000_02ff, 0];
        let host = Host4 {
            own: List(&own),
            broadcast: List(&broadcast),
            groups: List(&[]),
            zero_form_send: false,
        };
        let legacy = Host4 {
            zero_form_send: true,
            ..host
        };
        assert!(may_send4(host, true, true, true, 0, 0xffff_ffff));
        assert!(!may_send4(host, false, true, true, 0xc000_0201, 0));
        assert!(receive4(host, true, 0xc000_0202, 0));
        assert!(may_send4(legacy, false, true, true, 0xc000_0201, 0));
        assert!(may_send4(legacy, true, true, true, 0, 0));
        assert!(!may_send4(host, false, true, false, 0, 0xc000_0202));
        assert!(!may_send4(
            host,
            false,
            true,
            false,
            0xc000_02ff,
            0xc000_0202
        ));
        assert!(receive4(host, true, 0, 0xffff_ffff));
        assert!(!receive4(host, true, 0xc000_02ff, 0xc000_0201));
        assert!(!may_forward4(0xa9fe_0101, 0xc000_0201));
    }

    #[test]
    fn nodes_follow_rfc_4291() {
        let unicast = [0xfe80_0000_0000_0000_0000_0000_0000_0001];
        let groups = [0xff02_0000_0000_0000_0000_0001_ff00_0001];
        let iface = Interface6 {
            physical: true,
            loopback: false,
            link: Label(1),
            unicast: List(&unicast),
            anycast: List(&[]),
            groups: List(&groups),
            router_subnets: List(&[]),
        };
        let ifaces = [iface];
        let node = Node6 {
            router: false,
            interfaces: List(&ifaces),
        };
        assert!(node_valid6(node));
        assert!(required6(node, iface, unicast[0]));
        assert!(!required6(
            node,
            Interface6 {
                link: Label(2),
                unicast: List(&[]),
                groups: List(&[]),
                ..iface
            },
            unicast[0]
        ));
        assert!(receive6(
            node,
            iface,
            true,
            2,
            0xff02_0000_0000_0000_0000_0000_0000_0001
        ));
        assert!(!receive6(node, iface, true, 2, 1));
        assert!(may_send6(
            node,
            true,
            unicast[0],
            0xff0e_0000_0000_0000_0000_0000_0000_0101
        ));
        assert!(!may_send6(
            node,
            true,
            unicast[0],
            0xff01_0000_0000_0000_0000_0000_0000_0101
        ));
        assert_eq!(
            solicited_node6(0x4037_0000_0000_0000_0001_0800_200e_8c6c),
            0xff02_0000_0000_0000_0000_0001_ff0e_8c6c
        );
    }
}
