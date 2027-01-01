//! The endpoints of one host's transport layer.
//!
//! The local addresses and ports applications bind, how an arrival finds
//! its endpoint, and how a port is chosen when the application leaves it to
//! the host (RFC 6056). UDP's bindings and TCP's listeners are both rows of [`Endpoints`].

// The proofs are `crates/base/core/verification/proofs/Endpoints.lean`.

use crate::Address;
use crate::entropy::Generator;
use crate::siphash::{fold_key, siphash24, siphash24_2blocks, siphash24_5blocks};
use crate::table::{Matches, Table};

// What a transport or the IP layer reads of an address. Written here,
// after the rest of the crate, so the translation of everything before
// keeps its groups.
impl Address {
    /// Whether this address belongs to IPv4.
    #[must_use]
    pub const fn is_v4(&self) -> bool {
        match self {
            Self::V4(_) => true,
            Self::V6(_) => false,
        }
    }

    /// Whether this address belongs to IPv6.
    #[must_use]
    pub const fn is_v6(&self) -> bool {
        match self {
            Self::V4(_) => false,
            Self::V6(_) => true,
        }
    }

    /// The number of octets the address takes in an IP header: 4 for IPv4,
    /// 16 for IPv6.
    #[must_use]
    pub const fn byte_len(&self) -> usize {
        match self {
            Self::V4(_) => 4,
            Self::V6(_) => 16,
        }
    }

    /// The same address. Written out: the derived `PartialEq` is not a
    /// `const fn`.
    #[must_use]
    pub const fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::V4(a), Self::V4(b)) => u32::from_be_bytes(*a) == u32::from_be_bytes(*b),
            (Self::V6(a), Self::V6(b)) => u128::from_be_bytes(*a) == u128::from_be_bytes(*b),
            _ => false,
        }
    }

    /// A multicast or limited-broadcast address: IPv4 class D (RFC 1122
    /// 3.2.1.3) and 255.255.255.255, IPv6 `ff00::/8` (RFC 4291 2.7).
    #[must_use]
    pub const fn is_group(&self) -> bool {
        match self {
            Self::V4(a) => {
                let a = u32::from_be_bytes(*a);
                // Class D is 224.0.0.0 to 239.255.255.255: the top four bits
                // are 1110.
                if a >> 28 == 0xe {
                    return true;
                }
                a == u32::MAX
            }
            Self::V6(a) => u128::from_be_bytes(*a) >> 120 == 0xff,
        }
    }
}

/// An endpoint: an address, or every local address (`None`), and a port.
#[derive(Clone, Copy, Debug)]
pub struct Binding {
    /// Local address, or a wildcard for all local addresses.
    pub address: Option<Address>,
    /// Local port.
    pub port: u16,
}

impl Binding {
    /// The same endpoint.
    #[must_use]
    pub const fn same(&self, other: &Self) -> bool {
        if self.port != other.port {
            return false;
        }
        match (&self.address, &other.address) {
            (Some(a), Some(b)) => a.same(b),
            (None, None) => true,
            _ => false,
        }
    }

    /// Two endpoints on one port overlap when either is a wildcard or they
    /// name the same address.
    #[must_use]
    pub const fn overlaps(&self, other: &Self) -> bool {
        if self.port != other.port {
            return false;
        }
        match (&self.address, &other.address) {
            (Some(a), Some(b)) => a.same(b),
            _ => true,
        }
    }
}

/// Written out: the derived `PartialEq` compares the `Option` field with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for Binding {
    fn eq(&self, other: &Self) -> bool {
        self.same(other)
    }
}

impl Eq for Binding {}

/// A test for the endpoint table: the exact endpoint.
#[derive(Debug)]
pub struct Exact(pub Binding);

impl Matches<Binding> for Exact {
    fn matches(&self, key: &Binding) -> bool {
        key.same(&self.0)
    }
}

/// A test for the endpoint table: an endpoint that overlaps this one.
#[derive(Debug)]
pub struct Overlapping(pub Binding);

impl Matches<Binding> for Overlapping {
    fn matches(&self, key: &Binding) -> bool {
        key.overlaps(&self.0)
    }
}

/// Why an endpoint could not be bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindError {
    /// The requested address is absent from this host.
    AddressNotLocal,
    /// A binding already overlaps this endpoint.
    InUse,
    /// No ephemeral port is available for this address.
    NoEphemeral,
    /// Every one of the `N` rows is taken.
    NoRoom,
}

/// RFC 6056 section 3.2: the ephemeral port range, `low` to `high`
/// inclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortRange {
    /// `min_ephemeral`.
    pub low: u16,
    /// `max_ephemeral`.
    pub high: u16,
}

/// RFC 6056 section 2.2, `check_suitable_port`: whether `port` may be used
/// for the endpoint `key` describes.
pub trait Suitable<K> {
    /// Whether `port` is suitable.
    fn suitable(&self, key: &K, port: u16) -> bool;
}

/// RFC 6056 section 3.3.3, Algorithm 3.
///
/// Tries `count` ports, the `i`-th being `low + (next + offset) mod count`
/// with `next` counting up by one per try (32-bit, wrapping), and gives the
/// first suitable one, or `None` (the RFC's ERROR), with `next_ephemeral`
/// after the tries. `offset` is `F()` of the destination; Algorithm 3 with
/// offset 0 and `next` 0 scans upward from `low`. An empty range
/// (`low > high`) gives `None`.
pub fn select_port<K, S: Suitable<K>>(
    range: PortRange,
    offset: u32,
    next: u32,
    suitable: &S,
    key: &K,
) -> (Option<u16>, u32) {
    if range.low > range.high {
        return (None, next);
    }
    let low = u32::from(range.low);
    let count = u32::from(range.high) - low + 1;
    let mut next = next;
    let mut left = count;
    while left > 0 {
        let port = low + next.wrapping_add(offset) % count;
        next = next.wrapping_add(1);
        left -= 1;
        if suitable.suitable(key, port as u16) {
            return (Some(port as u16), next);
        }
    }
    (None, next)
}

/// `N` endpoint rows, each holding a binding and a value of the transport's
/// own (UDP: what the binding's unread datagrams take; TCP: a listener).
#[derive(Debug)]
pub struct Endpoints<V, const N: usize> {
    table: Table<Binding, V, N>,
}

impl<V, const N: usize> Default for Endpoints<V, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V, const N: usize> Endpoints<V, N> {
    /// No endpoints.
    #[must_use]
    pub fn new() -> Self {
        Self {
            table: Table::new(),
        }
    }

    /// The row of exactly `binding`.
    pub fn find(&self, binding: &Binding) -> Option<usize> {
        self.table.find(&Exact(*binding))
    }

    /// Demultiplexing: the endpoint bound to `address` and `port`, then the
    /// wildcard on `port` (RFC 768 Fields; RFC 9293 section 3.9.1.1).
    pub fn lookup(&self, address: &Address, port: u16) -> Option<usize> {
        let exact = Exact(Binding {
            address: Some(*address),
            port,
        });
        match self.table.find(&exact) {
            Some(at) => Some(at),
            None => self.table.find(&Exact(Binding {
                address: None,
                port,
            })),
        }
    }

    /// Whether `binding` overlaps a bound endpoint.
    pub fn conflicts(&self, binding: &Binding) -> bool {
        self.table.find(&Overlapping(*binding)).is_some()
    }

    /// The binding in row `at`.
    pub const fn binding(&self, at: usize) -> Option<&Binding> {
        self.table.key(at)
    }

    /// The value in row `at`.
    pub const fn get(&self, at: usize) -> Option<&V> {
        self.table.get(at)
    }

    /// The value in row `at`, to change in place.
    pub const fn get_mut(&mut self, at: usize) -> Option<&mut V> {
        self.table.get_mut(at)
    }

    /// What a bind of `address` and `port` gets: a foreign address is
    /// refused, a named port is granted exactly when free, and port 0 gets
    /// the RFC 6056 Algorithm 3 choice from `range` (`offset`, `next`), or
    /// `NoEphemeral`. Returns `next_ephemeral` after the selection.
    pub fn bind_result(
        &self,
        address: Option<Address>,
        port: u16,
        foreign: bool,
        range: PortRange,
        offset: u32,
        next: u32,
    ) -> (Result<Binding, BindError>, u32) {
        if foreign {
            return (Err(BindError::AddressNotLocal), next);
        }
        if port != 0 {
            let wanted = Binding { address, port };
            if self.conflicts(&wanted) {
                return (Err(BindError::InUse), next);
            }
            return (Ok(wanted), next);
        }
        let (found, after) = select_port(range, offset, next, self, &address);
        match found {
            Some(port) => (Ok(Binding { address, port }), after),
            None => (Err(BindError::NoEphemeral), after),
        }
    }

    /// Puts `binding` and `value` in a vacant row and returns it, or
    /// `NoRoom` when every row is taken. The caller found the binding free.
    ///
    /// # Errors
    ///
    /// `NoRoom` when every row holds an endpoint.
    pub fn insert(&mut self, binding: Binding, value: V) -> Result<usize, BindError> {
        match self.table.insert(binding, value) {
            Ok(at) => Ok(at),
            Err(_) => Err(BindError::NoRoom),
        }
    }

    /// Makes row `at` vacant and returns what it held.
    pub const fn remove(&mut self, at: usize) -> Option<(Binding, V)> {
        self.table.remove(at)
    }
}

/// A port is suitable for an endpoint on `address` when the endpoint it
/// makes overlaps no bound one.
impl<V, const N: usize> Suitable<Option<Address>> for Endpoints<V, N> {
    fn suitable(&self, key: &Option<Address>, port: u16) -> bool {
        !self.conflicts(&Binding {
            address: *key,
            port,
        })
    }
}

/// The longest message [`prf`] takes: two IPv6 addresses with their lengths
/// and two ports.
pub const PRF_MESSAGE: usize = 40;

/// A keyed pseudorandom function.
///
/// The message's length as 8 octets little-endian, then the message, cut
/// into 8-octet little-endian words (the last padded with zeros); each word
/// in turn keys the next step with the first 32 octets of the generator's
/// block for that word as counter. A message longer than [`PRF_MESSAGE`] is
/// cut there.
// The entropy spec's `EntropySpec.prf`.
pub fn prf<G: Generator>(generator: &G, key: &[u8; 32], message: &[u8]) -> [u8; 32] {
    let length = if message.len() < PRF_MESSAGE {
        message.len()
    } else {
        PRF_MESSAGE
    };
    let mut padded = [0u8; PRF_MESSAGE + 8];
    let mut octet = 0;
    while octet < 8 {
        padded[octet] = ((length as u64) >> (8 * octet)) as u8;
        octet += 1;
    }
    let mut at = 0;
    while at < length {
        padded[8 + at] = message[at];
        at += 1;
    }
    let words = (8 + length).div_ceil(8);
    let mut state = *key;
    let mut done = 0;
    while done < words {
        let mut word: u64 = 0;
        let mut shift = 0;
        while shift < 8 {
            word |= u64::from(padded[8 * done + shift]) << (8 * shift);
            shift += 1;
        }
        let block = generator.block(&state, word);
        let mut copied = 0;
        while copied < 32 {
            state[copied] = block[copied];
            copied += 1;
        }
        done += 1;
    }
    state
}

/// The octets of an address as IP carries them, most significant first,
/// after their count (the entropy spec's encoding of an address), at `at`.
/// Returns the position after them.
const fn put_address(out: &mut [u8; PRF_MESSAGE], at: usize, address: &Address) -> usize {
    match address {
        Address::V4(a) => {
            out[at] = 4;
            let mut i = 0;
            while i < 4 {
                out[at + 1 + i] = a[i];
                i += 1;
            }
            at + 5
        }
        Address::V6(a) => {
            out[at] = 16;
            let mut i = 0;
            while i < 16 {
                out[at + 1 + i] = a[i];
                i += 1;
            }
            at + 17
        }
    }
}

/// A port as two octets, little-endian (the entropy spec's `leBytes 2`).
const fn put_port(out: &mut [u8; PRF_MESSAGE], at: usize, port: u16) -> usize {
    out[at] = port as u8;
    out[at + 1] = (port >> 8) as u8;
    at + 2
}

/// Domain separator for RFC 6528 TCP ISN offsets ([`isn_hash`]).
const DOMAIN_ISN: u8 = 0x01;

/// Domain separator for RFC 7323 / RFC 6191 TCP timestamp offsets ([`ts_offset_hash`]).
const DOMAIN_TS_OFFSET: u8 = 0x02;

/// Domain separator for RFC 6056 ephemeral port selection ([`port_hash`]).
const DOMAIN_PORT: u8 = 0x03;

/// Domain separator for the IPv4 Identification counters ([`ipv4_id_bucket`]).
const DOMAIN_IPV4_ID_BUCKET: u8 = 0x04;

/// Domain separator for the start of an IPv4 Identification counter
/// ([`ipv4_id_start`]).
const DOMAIN_IPV4_ID_START: u8 = 0x05;

/// Domain separator for the IPv6 fragment Identifications ([`ipv6_id_offset`]).
const DOMAIN_IPV6_ID: u8 = 0x06;

/// The IPv4 Identification counter of `(source, destination, protocol)`.
///
/// Domain-separated SipHash-2-4 under the folded key `key`, as Linux
/// `__ip_select_ident` hashes with
/// `siphash_3u32(daddr, saddr, protocol, &net->ipv4.ip_id_key)`.
#[must_use]
pub const fn ipv4_id_bucket(key: (u64, u64), source: u32, destination: u32, protocol: u8) -> u32 {
    let m0 = (DOMAIN_IPV4_ID_BUCKET as u64) | ((protocol as u64) << 8) | ((source as u64) << 32);
    siphash24_2blocks(key.0, key.1, m0, destination as u64) as u32
}

/// The first Identification of counter `bucket` started at `now` under the
/// folded key `key`, via domain-separated SipHash-2-4: secret, so the
/// Identifications do not tell how many datagrams were sent before.
#[must_use]
pub const fn ipv4_id_start(key: (u64, u64), bucket: u32, now: u64) -> u16 {
    let m0 = (DOMAIN_IPV4_ID_START as u64) | ((bucket as u64) << 8);
    siphash24_2blocks(key.0, key.1, m0, now) as u16
}

/// Where the fragment Identifications from `source` to `destination` start.
///
/// Domain-separated SipHash-2-4 under the folded key `key`: secret, so one
/// destination's do not tell another's (RFC 7739 section 5.3).
#[must_use]
pub const fn ipv6_id_offset(key: (u64, u64), source: u128, destination: u128) -> u32 {
    siphash24_5blocks(
        key.0,
        key.1,
        DOMAIN_IPV6_ID as u64,
        (source >> 64) as u64,
        source as u64,
        (destination >> 64) as u64,
        destination as u64,
    ) as u32
}

/// Domain-separated SipHash-2-4 over a 4-tuple `(local, local_port, remote, remote_port)`.
///
/// The same-family IPv4 (`15` octets, 2 blocks) and IPv6 (`39` octets, 5 blocks)
/// paths are bit-for-bit identical to `siphash24` over the canonical byte encoding
/// `[domain] || put_address(local) || put_port(local_port) || put_address(remote) || put_port(remote_port)`.
fn endpoint_4tuple_hash(
    key: &[u8; 32],
    domain: u8,
    local: &Address,
    local_port: u16,
    remote: &Address,
    remote_port: u16,
) -> u32 {
    let (k0, k1) = fold_key(key);
    let tag = match (local, remote) {
        (Address::V4(l), Address::V4(r)) => {
            let m0 = u64::from_le_bytes([
                domain,
                4,
                l[0],
                l[1],
                l[2],
                l[3],
                local_port as u8,
                (local_port >> 8) as u8,
            ]);
            let m1 = u64::from_le_bytes([
                4,
                r[0],
                r[1],
                r[2],
                r[3],
                remote_port as u8,
                (remote_port >> 8) as u8,
                15,
            ]);
            siphash24_2blocks(k0, k1, m0, m1)
        }
        (Address::V6(l), Address::V6(r)) => {
            let m0 = u64::from_le_bytes([domain, 16, l[0], l[1], l[2], l[3], l[4], l[5]]);
            let m1 = u64::from_le_bytes([l[6], l[7], l[8], l[9], l[10], l[11], l[12], l[13]]);
            let m2 = u64::from_le_bytes([
                l[14],
                l[15],
                local_port as u8,
                (local_port >> 8) as u8,
                16,
                r[0],
                r[1],
                r[2],
            ]);
            let m3 = u64::from_le_bytes([r[3], r[4], r[5], r[6], r[7], r[8], r[9], r[10]]);
            let m4 = u64::from_le_bytes([
                r[11],
                r[12],
                r[13],
                r[14],
                r[15],
                remote_port as u8,
                (remote_port >> 8) as u8,
                39,
            ]);
            siphash24_5blocks(k0, k1, m0, m1, m2, m3, m4)
        }
        _ => {
            let mut message = [0u8; PRF_MESSAGE];
            message[0] = domain;
            let at = put_address(&mut message, 1, local);
            let at = put_port(&mut message, at, local_port);
            let at = put_address(&mut message, at, remote);
            let at = put_port(&mut message, at, remote_port);
            siphash24(k0, k1, &message[..at])
        }
    };
    tag as u32
}

/// RFC 6528 section 3 and RFC 9293 section 3.4.1: `F(localip, localport,
/// remoteip, remoteport, secretkey)` via domain-separated SipHash-2-4.
#[must_use]
pub fn isn_hash(
    key: &[u8; 32],
    local: &Address,
    local_port: u16,
    remote: &Address,
    remote_port: u16,
) -> u32 {
    endpoint_4tuple_hash(key, DOMAIN_ISN, local, local_port, remote, remote_port)
}

/// RFC 7323 section 7.1 and RFC 6191 section 3: per-connection TCP timestamp
/// clock offset via domain-separated SipHash-2-4 (disjoint domain from
/// [`isn_hash`], never sharing an unseparated output word).
#[must_use]
pub fn ts_offset_hash(
    key: &[u8; 32],
    local: &Address,
    local_port: u16,
    remote: &Address,
    remote_port: u16,
) -> u32 {
    endpoint_4tuple_hash(
        key,
        DOMAIN_TS_OFFSET,
        local,
        local_port,
        remote,
        remote_port,
    )
}

/// RFC 6056 section 3.3.3: `F(local_IP, remote_IP, remote_port, secret_key)`
/// via domain-separated SipHash-2-4.
#[must_use]
pub fn port_hash(key: &[u8; 32], local: &Address, remote: &Address, remote_port: u16) -> u32 {
    let (k0, k1) = fold_key(key);
    let tag = match (local, remote) {
        (Address::V4(l), Address::V4(r)) => {
            let m0 = u64::from_le_bytes([DOMAIN_PORT, 4, l[0], l[1], l[2], l[3], 4, r[0]]);
            let m1 = u64::from_le_bytes([
                r[1],
                r[2],
                r[3],
                remote_port as u8,
                (remote_port >> 8) as u8,
                0,
                0,
                13,
            ]);
            siphash24_2blocks(k0, k1, m0, m1)
        }
        (Address::V6(l), Address::V6(r)) => {
            let m0 = u64::from_le_bytes([DOMAIN_PORT, 16, l[0], l[1], l[2], l[3], l[4], l[5]]);
            let m1 = u64::from_le_bytes([l[6], l[7], l[8], l[9], l[10], l[11], l[12], l[13]]);
            let m2 = u64::from_le_bytes([l[14], l[15], 16, r[0], r[1], r[2], r[3], r[4]]);
            let m3 = u64::from_le_bytes([r[5], r[6], r[7], r[8], r[9], r[10], r[11], r[12]]);
            let m4 = u64::from_le_bytes([
                r[13],
                r[14],
                r[15],
                remote_port as u8,
                (remote_port >> 8) as u8,
                0,
                0,
                37,
            ]);
            siphash24_5blocks(k0, k1, m0, m1, m2, m3, m4)
        }
        _ => {
            let mut message = [0u8; PRF_MESSAGE];
            message[0] = DOMAIN_PORT;
            let at = put_address(&mut message, 1, local);
            let at = put_address(&mut message, at, remote);
            let at = put_port(&mut message, at, remote_port);
            siphash24(k0, k1, &message[..at])
        }
    };
    tag as u32
}

/// What IP fixes and a transport only reads (RFC 1122 3.4): the view UDP
/// and TCP both take. Each answer depends only on the arguments.
pub trait Ip {
    /// Whether `address` is one of this host's unicast addresses.
    fn is_local(&self, address: &Address) -> bool;
    /// `GET_SRCADDR(remote, TOS)`: a local address of the remote's family.
    fn source(&self, remote: &Address, tos: u8) -> Option<Address>;
    /// `GET_MAXSIZES(local, remote, TOS)`: `MMS_R` and `MMS_S`.
    fn max_sizes(&self, local: &Address, remote: &Address, tos: u8) -> (usize, usize);
    /// Whether IP knows `address` as a directed broadcast (RFC 1122
    /// 3.2.1.3; RFC 9293 section 3.9.1.1 refuses one as a remote).
    fn directed_broadcast(&self, address: &Address) -> bool;
}

/// RFC 1122 3.4 `ADVISE_DELIVPROB(sense, local, remote, TOS)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Advice {
    /// Whether delivery appears possible.
    pub positive: bool,
    /// Local address this advice concerns.
    pub local_address: Address,
    /// Remote address this advice concerns.
    pub remote: Address,
    /// Type of service this advice concerns.
    pub tos: u8,
}

#[cfg(test)]
mod tests {
    use super::*;

    const fn any(port: u16) -> Binding {
        Binding {
            address: None,
            port,
        }
    }

    const RANGE: PortRange = PortRange {
        low: 5000,
        high: 5002,
    };

    #[test]
    fn exact_before_wildcard() {
        let mut e: Endpoints<u8, 4> = Endpoints::new();
        let one = Binding {
            address: Some(Address::v4(1)),
            port: 80,
        };
        assert!(e.insert(any(80), 1).is_ok());
        let named = e.bind_result(Some(Address::v4(1)), 80, false, RANGE, 0, 0);
        assert_eq!(named.0, Err(BindError::InUse));
        let at = e.table.insert(one, 2).unwrap();
        assert_eq!(e.lookup(&Address::v4(1), 80), Some(at));
        assert_eq!(e.lookup(&Address::v4(2), 80), Some(0));
        assert_eq!(e.lookup(&Address::v4(2), 81), None);
        let foreign = e.bind_result(Some(Address::v4(9)), 1, true, RANGE, 0, 0);
        assert_eq!(foreign.0, Err(BindError::AddressNotLocal));
    }

    #[test]
    fn ephemeral_ports_follow_algorithm_3() {
        let mut e: Endpoints<u8, 3> = Endpoints::new();
        assert_eq!(
            e.bind_result(None, 0, false, RANGE, 0, 0),
            (Ok(any(5000)), 1)
        );
        assert!(e.insert(any(5000), 3).is_ok());
        // Offset 7 starts at 5000 + 7 mod 3 = 5001.
        assert_eq!(
            e.bind_result(None, 0, false, RANGE, 7, 0),
            (Ok(any(5001)), 1)
        );
        assert!(e.insert(any(5001), 3).is_ok());
        assert_eq!(
            e.bind_result(None, 0, false, RANGE, 0, 0),
            (Ok(any(5002)), 3)
        );
        assert!(e.insert(any(5002), 4).is_ok());
        assert_eq!(e.insert(any(5003), 4), Err(BindError::NoRoom));
        assert_eq!(
            e.bind_result(None, 0, false, RANGE, 0, 0),
            (Err(BindError::NoEphemeral), 3)
        );
    }

    #[test]
    fn endpoint_hashes_match_canonical_siphash24_and_are_domain_separated() {
        let mut key = [0u8; 32];
        for (i, b) in key.iter_mut().enumerate() {
            *b = i as u8;
        }
        let (k0, k1) = fold_key(&key);
        let pairs = [
            (Address::v4(0x0a00_0001), Address::v4(0x0a00_0002)),
            (
                Address::v6(0x2001_0db8_0000_0000_0000_0000_0000_0001),
                Address::v6(0x2001_0db8_0000_0000_0000_0000_0000_0002),
            ),
            (
                Address::v4(0xc0a8_0101),
                Address::v6(0xfe80_0000_0000_0000_0000_0000_0000_0001),
            ),
            (
                Address::v6(0xfe80_0000_0000_0000_0000_0000_0000_0001),
                Address::v4(0xc0a8_0101),
            ),
        ];
        for (local, remote) in pairs {
            let lp = 0x1234;
            let rp = 0x5678;

            let mut msg_isn = [0u8; PRF_MESSAGE];
            msg_isn[0] = DOMAIN_ISN;
            let at = put_address(&mut msg_isn, 1, &local);
            let at = put_port(&mut msg_isn, at, lp);
            let at = put_address(&mut msg_isn, at, &remote);
            let at = put_port(&mut msg_isn, at, rp);
            let expected_isn = siphash24(k0, k1, &msg_isn[..at]) as u32;
            assert_eq!(isn_hash(&key, &local, lp, &remote, rp), expected_isn);

            let mut msg_ts = msg_isn;
            msg_ts[0] = DOMAIN_TS_OFFSET;
            let expected_ts = siphash24(k0, k1, &msg_ts[..at]) as u32;
            assert_eq!(ts_offset_hash(&key, &local, lp, &remote, rp), expected_ts);
            assert_ne!(
                expected_isn, expected_ts,
                "ISN and TS offset domains must be separated"
            );
            // Also separated even under an all-zero key.
            assert_ne!(
                isn_hash(&[0u8; 32], &local, lp, &remote, rp),
                ts_offset_hash(&[0u8; 32], &local, lp, &remote, rp),
            );

            let mut msg_port = [0u8; PRF_MESSAGE];
            msg_port[0] = DOMAIN_PORT;
            let pat = put_address(&mut msg_port, 1, &local);
            let pat = put_address(&mut msg_port, pat, &remote);
            let pat = put_port(&mut msg_port, pat, rp);
            let expected_port = siphash24(k0, k1, &msg_port[..pat]) as u32;
            assert_eq!(port_hash(&key, &local, &remote, rp), expected_port);
            assert_ne!(expected_port, expected_isn);
            assert_ne!(expected_port, expected_ts);
        }
    }
}
