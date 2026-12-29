//! Whole UDP datagrams after RFC 768.
//!
//! The octets IP delivered are read as a header and its data. The checksum
//! is over the IP pseudo-header (RFC 768 Fields; RFC 8200 section 8.1). A
//! datagram is written with its checksum.
//!
//! The receive and send rules over the IP context (which ports take a zero
//! checksum, the application's choices) are the caller's: [`read`] and
//! [`verify`] give what the octets say, and [`write`](fn@write) writes the Checksum
//! field it is asked for.

use crate::udp::{self, HEADER_LEN, Header};
use fictionet_codec::checksum::{Internet, internet};
use fictionet_codec::parse::Bytewise;
use fictionet_core::Address;

/// UDP's protocol number in IPv4 and its Next Header value in IPv6, in the
/// pseudo-header (RFC 768 Fields; RFC 8200 section 8.1).
const PROTOCOL: u8 = 17;

/// The largest Length: the field has 16 bits (RFC 768 Format).
pub const LENGTH_MAX: usize = 65535;

/// The Source and Destination Address fields of the IP header the
/// pseudo-header carries (RFC 768 Fields; RFC 8200 section 8.1, where the
/// destination is the final one).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Addresses {
    /// IPv4 source and destination.
    V4 {
        /// The source address.
        source: [u8; 4],
        /// The destination address.
        destination: [u8; 4],
    },
    /// IPv6 source and final destination.
    V6 {
        /// The source address.
        source: [u8; 16],
        /// The final destination address.
        destination: [u8; 16],
    },
}

/// Why the octets IP delivered are not a datagram (RFC 768 Format and
/// Fields).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Fewer than 8 octets: no whole header.
    Short,
    /// Length is below 8: "the minimum value of the length is eight".
    Length,
    /// Length is past the octets IP delivered: the datagram is not whole.
    Exceeds,
}

/// A datagram read from the octets IP delivered.
///
/// Its octets are the first Length octets: "Length is the length in octets
/// of this user datagram including this header and the data" (RFC 768
/// Fields). Its data is those octets after the header. Octets past Length
/// are not part of it.
pub struct Datagram<'a> {
    /// The header.
    pub header: Header,
    /// The header and the data, Length octets.
    pub octets: &'a [u8],
    /// The data.
    pub data: &'a [u8],
}

/// The checksum field to write (RFC 768 Fields).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checksum {
    /// The computed checksum, all ones for a computed zero.
    Computed,
    /// Zero: "the transmitter generated no checksum". Whether that is
    /// allowed is the sender's rule (RFC 768; RFC 1122 4.1.3.4; RFC 8200
    /// section 8.1; RFC 6936).
    Omitted,
}

/// The datagram at the front of `bytes`, the octets IP delivered.
///
/// # Errors
///
/// [`Refusal::Short`] below 8 octets, [`Refusal::Length`] for a Length below
/// 8, [`Refusal::Exceeds`] for a Length past the octets.
pub fn read(bytes: &[u8]) -> Result<Datagram<'_>, Refusal> {
    let header = match Header::parse(bytes) {
        Ok((header, _)) => header,
        Err(udp::Error::Short) => return Err(Refusal::Short),
        Err(udp::Error::Length) => return Err(Refusal::Length),
    };
    let length = usize::from(header.length.get());
    if bytes.len() < length {
        return Err(Refusal::Exceeds);
    }
    Ok(Datagram {
        header,
        octets: &bytes[..length],
        data: &bytes[HEADER_LEN..length],
    })
}

/// Four big-endian octets as a 32-bit number widened to `u64`.
const fn quad_be(b: [u8; 4]) -> u64 {
    u32::from_be_bytes(b) as u64
}

/// Sixteen big-endian octets as the sum of their four 32-bit words, equal
/// modulo 65535 to the sum of their eight 16-bit words.
const fn quads16_be(b: [u8; 16]) -> u64 {
    quad_be([b[0], b[1], b[2], b[3]])
        + quad_be([b[4], b[5], b[6], b[7]])
        + quad_be([b[8], b[9], b[10], b[11]])
        + quad_be([b[12], b[13], b[14], b[15]])
}

/// The pseudo-header of a UDP datagram of `length` octets between
/// `addresses`, as a number equal modulo 65535 to the sum of its 16-bit
/// words (RFC 768 Fields; RFC 8200 section 8.1).
#[allow(
    clippy::inline_always,
    reason = "the checksum callers specialize the pseudo-header address family"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
const fn pseudo_sum(addresses: &Addresses, length: usize) -> u64 {
    match addresses {
        Addresses::V4 {
            source,
            destination,
        } => {
            quad_be(*source) + quad_be(*destination) + (PROTOCOL as u64) + ((length as u16) as u64)
        }
        Addresses::V6 {
            source,
            destination,
        } => {
            quads16_be(*source)
                + quads16_be(*destination)
                + (PROTOCOL as u64)
                + ((length as u32) as u64)
        }
    }
}

/// The checksum state over the pseudo-header and UDP header (with zero
/// Checksum field) for a datagram of `length` octets from `source` to
/// `destination` between `addresses`.
#[inline]
#[must_use]
pub const fn begin(
    addresses: &Addresses,
    source: u16,
    destination: u16,
    length: usize,
) -> Internet {
    Internet::of_total(
        pseudo_sum(addresses, length)
            + (source as u64)
            + (destination as u64)
            + ((length as u16) as u64),
    )
}

/// Writes the 8-octet UDP header into the front of `out` in one 64-bit
/// store, using `sum` for the Checksum field when `checksum` is `Computed`.
#[inline]
pub fn seal(
    source: u16,
    destination: u16,
    length: u16,
    checksum: Checksum,
    sum: &Internet,
    out: &mut [u8],
) {
    let field = match checksum {
        Checksum::Computed => transmitted(sum.value()),
        Checksum::Omitted => 0,
    };
    let word = (u64::from(source) << 48)
        + (u64::from(destination) << 32)
        + (u64::from(length) << 16)
        + u64::from(field);
    out[..HEADER_LEN].copy_from_slice(&word.to_be_bytes());
}

/// The checksum of the datagram `octets` between `addresses`.
///
/// It is the 16-bit one's complement of the one's complement sum of the
/// pseudo-header, the header and the data, padded at the end, with the
/// Checksum field taken as zero (RFC 768 Fields; RFC 9293 section 3.1).
///
/// `octets` holds at least the 8 octets of a header.
#[inline]
#[must_use]
pub fn computed(addresses: &Addresses, octets: &[u8]) -> u16 {
    let w0 = u64::from(u16::from_be_bytes([octets[0], octets[1]]));
    let w1 = u64::from(u16::from_be_bytes([octets[2], octets[3]]));
    let w2 = u64::from(u16::from_be_bytes([octets[4], octets[5]]));
    let mut sum = Internet::of_total(pseudo_sum(addresses, octets.len()) + w0 + w1 + w2);
    sum.run(&octets[HEADER_LEN..]);
    sum.value()
}

/// The Checksum field for a computed checksum.
///
/// "If the computed checksum is zero, it is transmitted as all ones" (RFC
/// 768 Fields; RFC 8200 section 8.1).
#[must_use]
pub const fn transmitted(computed: u16) -> u16 {
    if computed == 0 { 0xffff } else { computed }
}

/// Whether the datagram `octets` between `addresses` carries its checksum.
///
/// That is, its Checksum field is the one a sender places for it. A zero
/// field never is: it says no checksum was generated. `octets` holds at
/// least the 8 octets of a header.
#[inline]
#[must_use]
pub fn verify(addresses: &Addresses, octets: &[u8]) -> bool {
    let field = u16::from_be_bytes([octets[6], octets[7]]);
    if field == 0 {
        return false;
    }
    let sum = pseudo_sum(addresses, octets.len()) + u64::from(!internet(octets));
    Internet::of_total(sum).value() == 0
}

/// Writes a datagram's header in front of its data.
///
/// The datagram is from port `source` to port `destination` between
/// `addresses`. The header goes into the first 8 of `octets`, whose other
/// octets are its data. Length is the length of `octets`, and the Checksum
/// field is as `checksum` says (RFC 768 Format and Fields).
///
/// `false`, and nothing is written, when `octets` is shorter than a header
/// or longer than Length can say.
#[must_use]
pub fn write(
    addresses: &Addresses,
    source: u16,
    destination: u16,
    checksum: Checksum,
    octets: &mut [u8],
) -> bool {
    if octets.len() < HEADER_LEN {
        return false;
    }
    let (header, data) = octets.split_at_mut(HEADER_LEN);
    write_header(addresses, source, destination, checksum, header, data)
}

/// Writes an eight-octet header for data in a separate buffer.
/// Returns false without writing when the header or data length is invalid.
#[must_use]
pub fn write_header(
    addresses: &Addresses,
    source: u16,
    destination: u16,
    checksum: Checksum,
    header: &mut [u8],
    data: &[u8],
) -> bool {
    if header.len() != HEADER_LEN || data.len() > LENGTH_MAX - HEADER_LEN {
        return false;
    }
    let length = HEADER_LEN + data.len();
    let mut sum = begin(addresses, source, destination, length);
    if matches!(checksum, Checksum::Computed) {
        sum.run(data);
    }
    seal(source, destination, length as u16, checksum, &sum, header);
    true
}

/// Whether the IP layer classified an IPv4 destination as a subnet-directed
/// broadcast (RFC 1122 section 3.2.1.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BroadcastKind {
    /// Not a subnet-directed broadcast.
    Other,
    /// A subnet-directed broadcast.
    DirectedBroadcast,
}

/// Whether the IP layer considers a received datagram's source address valid
/// for UDP (RFC 1122 section 4.1.3.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceAddress {
    /// The source address is valid.
    Valid,
    /// The source address is invalid (e.g. broadcast or multicast).
    Invalid,
}

/// Whether an IPv4 application asks to discard datagrams without a checksum
/// (RFC 1122 section 4.1.3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoChecksumPolicy {
    /// Pass datagrams with a zero Checksum field up (RFC 768 default).
    Accept,
    /// Discard IPv4 datagrams with a zero Checksum field.
    Refuse,
}

/// Whether an IPv4 application turned UDP checksum generation off
/// (RFC 1122 section 4.1.3.4, where checksumming defaults to on).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ipv4Checksum {
    /// Generate UDP checksums (default).
    On,
    /// Omit UDP checksums over IPv4 unless overridden per datagram.
    Off,
}

/// Per-datagram checksum override (RFC 6936 section 4, item 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChecksumRequirement {
    /// Follow the port and address-family settings.
    Default,
    /// Require a calculated checksum on this individual datagram.
    Required,
}

/// One port or port range enabled for IPv6 zero-checksum tunnel mode
/// (RFC 6936 section 4, items 3 and 6; section 5, item 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TunnelRange {
    /// Lowest port in the enabled range (inclusive).
    pub low: u16,
    /// Highest port in the enabled range (inclusive).
    pub high: u16,
    /// Opaque identifier of the transported tunnel protocol.
    pub protocol: u32,
}

/// Per-port IPv6 zero-checksum tunnel receive view (RFC 8200 section 8.1;
/// RFC 6936 section 4, items 5 and 6; RFC 8085 section 3.4.1).
pub trait ReceiveTunnels {
    /// Whether `destination_port` is explicitly enabled to receive IPv6
    /// datagrams with a zero UDP checksum.
    fn port_enabled(&self, destination_port: u16) -> bool;

    /// Whether the tunnel application enabled on `destination_port` finds
    /// `addresses` valid for a zero-checksum IPv6 datagram (RFC 8085 3.4.1).
    fn addresses_valid(&self, destination_port: u16, addresses: &Addresses) -> bool;
}

/// Per-port IPv6 zero-checksum tunnel send view (RFC 6936 section 4, item 3;
/// section 5, item 1).
pub trait SendTunnels {
    /// Protocol identifier if `port` is enabled at the sending endpoint, or
    /// `None` if not enabled.
    fn sender_protocol(&self, port: u16) -> Option<u32>;

    /// Protocol identifier if `destination_port` is enabled at the receiving
    /// endpoint of the flow, or `None` if not enabled.
    fn receiver_protocol(&self, destination_port: u16) -> Option<u32>;
}

/// Local sending-port view used to verify whether a packet quoted in an
/// `ICMPv6` error originated from this node (RFC 6936 section 4, item 10).
pub trait LocalPorts {
    /// Whether this node sends from `source_port`.
    fn sends_from(&self, source_port: u16) -> bool;
}

/// Default empty tunnel configuration: no port is enabled for IPv6
/// zero-checksum mode (RFC 6936 section 4, items 2 and 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoTunnels;

impl ReceiveTunnels for NoTunnels {
    fn port_enabled(&self, _destination_port: u16) -> bool {
        false
    }

    fn addresses_valid(&self, _destination_port: u16, _addresses: &Addresses) -> bool {
        false
    }
}

impl SendTunnels for NoTunnels {
    fn sender_protocol(&self, _port: u16) -> Option<u32> {
        None
    }

    fn receiver_protocol(&self, _destination_port: u16) -> Option<u32> {
        None
    }
}

/// Receive context supplied by IP and the application (RFC 768 IP Interface;
/// RFC 1122 sections 4.1.3.4 to 4.1.3.6).
#[derive(Clone, Copy, Debug, Eq)]
pub struct ReceiveContext {
    /// Source and destination addresses from the IP header.
    pub addresses: Addresses,
    /// Whether IP considers the source address valid for UDP.
    pub source: SourceAddress,
    /// Application policy for IPv4 datagrams without a checksum.
    pub no_checksum: NoChecksumPolicy,
    /// The specific-destination address supplied by IP (RFC 1122 sections
    /// 3.2.1.3 and 4.1.3.5; RFC 2131 section 2); none when the arrival
    /// interface has no IPv4 address.
    pub specific_destination: Option<Address>,
}

/// Written out: the derived `PartialEq` compares the `Option` field with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for ReceiveContext {
    fn eq(&self, other: &Self) -> bool {
        let same_destination = match (self.specific_destination, other.specific_destination) {
            (Some(a), Some(b)) => a == b,
            (None, None) => true,
            _ => false,
        };
        self.addresses == other.addresses
            && self.source == other.source
            && self.no_checksum == other.no_checksum
            && same_destination
    }
}

/// Why a received UDP datagram was discarded (RFC 768; RFC 1122 4.1.3.4,
/// 4.1.3.6; RFC 8200 8.1; RFC 6936 section 4; RFC 8085 3.4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiveError {
    /// Fewer than 8 octets: no complete header (RFC 768 Format).
    TruncatedHeader,
    /// Length below 8 (RFC 768 Fields).
    LengthBelowMinimum,
    /// Length larger than the octets IP delivered (RFC 768 Fields).
    LengthExceedsPayload,
    /// Nonzero checksum failed verification (RFC 1122 4.1.3.4).
    ChecksumMismatch,
    /// Zero checksum on an IPv6 port not enabled for tunnel mode (RFC 8200 8.1).
    ZeroChecksumIpv6,
    /// Zero checksum on an enabled IPv6 tunnel port whose address check failed
    /// (RFC 8085 3.4.1).
    ZeroChecksumAddresses,
    /// Zero checksum over IPv4 refused by the application (RFC 1122 4.1.3.4).
    NoChecksumRefused,
    /// Invalid IP source address (RFC 1122 4.1.3.6).
    InvalidSource,
}

/// A discard decision with its logging observations (RFC 8200 8.1; RFC 6936
/// section 4, items 8 and 9).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rejection {
    /// The selected discard reason.
    pub error: ReceiveError,
    /// Whether the discard is added to the standard log.
    pub logged: bool,
    /// Whether the prohibited IPv6 zero-checksum error is logged separately.
    pub zero_checksum_logged: bool,
}

/// An accepted UDP datagram ready for delivery (RFC 768 User Interface;
/// RFC 1122 4.1.3.5).
pub struct Received<'a> {
    /// Reply source port, or `None` when the header Source Port field is zero.
    pub source_port: Option<u16>,
    /// Destination port.
    pub destination_port: u16,
    /// Data octets after the 8-octet header, up to Length.
    pub data: &'a [u8],
    /// Addresses from the IP header.
    pub addresses: Addresses,
    /// Whether the datagram carried a verified nonzero checksum.
    pub checksummed: bool,
    /// Specific-destination address passed up from IP.
    pub specific_destination: Option<Address>,
}

/// The outcome of receiving one UDP datagram.
pub enum ReceiveOutcome<'a> {
    /// The datagram is accepted for delivery.
    Accept(Received<'a>),
    /// The datagram is discarded.
    Reject(Rejection),
}

/// Send context supplied by IP and the application (RFC 768 IP Interface;
/// RFC 1122 4.1.3.4; RFC 8200 8.1; RFC 6936 section 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SendContext {
    /// Actual Source and Destination Address fields of the sending IP header,
    /// before Routing header destination selection.
    pub addresses: Addresses,
    /// IPv4 application checksum setting (defaults to on).
    pub ipv4_checksum: Ipv4Checksum,
    /// Per-datagram checksum requirement (RFC 6936 section 4, item 4).
    pub require_checksum: ChecksumRequirement,
}

/// Ports and checksum choice for sending one UDP datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SendRequest {
    /// Source port (nonzero under RFC 8085 section 5.1).
    pub source_port: u16,
    /// Destination port.
    pub destination_port: u16,
    /// Requested Checksum field behavior.
    pub checksum: Checksum,
}

/// Quoted packet fields carried by an `ICMPv6` error message (RFC 4443
/// section 2.4 (c); RFC 6936 section 4, item 10).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IcmpQuote {
    /// Source and destination IP addresses of the quoted packet.
    pub addresses: Addresses,
    /// Quoted UDP source port.
    pub source_port: u16,
    /// Quoted UDP destination port.
    pub destination_port: u16,
}

/// Bytewise equality of two 4-octet IPv4 addresses.
const fn eq_v4(a: [u8; 4], b: [u8; 4]) -> bool {
    u32::from_be_bytes(a) == u32::from_be_bytes(b)
}

/// Bytewise equality of two 16-octet IPv6 addresses.
const fn eq_v6(a: [u8; 16], b: [u8; 16]) -> bool {
    let mut i = 0;
    while i < 16 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `port` is covered by any enabled tunnel port range
/// (RFC 8200 section 8.1; RFC 6936 section 4, items 3 and 6).
#[must_use]
pub const fn tunnel_enabled(entries: &[TunnelRange], port: u16) -> bool {
    let mut i = 0;
    while i < entries.len() {
        let entry = entries[i];
        if (entry.low <= port) & (port <= entry.high) {
            return true;
        }
        i += 1;
    }
    false
}

/// The protocol identifier of the first tunnel port range covering `port`,
/// or `None` if no range covers `port` (RFC 6936 section 4, items 3 and 6).
#[must_use]
pub const fn tunnel_protocol(entries: &[TunnelRange], port: u16) -> Option<u32> {
    let mut i = 0;
    while i < entries.len() {
        let entry = entries[i];
        if (entry.low <= port) & (port <= entry.high) {
            return Some(entry.protocol);
        }
        i += 1;
    }
    None
}

/// Whether a zero Checksum field is permitted on reception for `addresses` and
/// `destination_port` (RFC 768; RFC 8200 section 8.1; RFC 6936 section 4,
/// items 5 and 6).
#[must_use]
pub fn zero_checksum_permitted<T: ReceiveTunnels>(
    addresses: &Addresses,
    destination_port: u16,
    tunnels: &T,
) -> bool {
    match addresses {
        Addresses::V4 { .. } => true,
        Addresses::V6 { .. } => tunnels.port_enabled(destination_port),
    }
}

/// Whether the tunnel application's address check passes for a zero-checksum
/// packet on `destination_port` (RFC 8085 section 3.4.1).
///
/// Always `true` for IPv4, which has no tunnel zero-checksum address check.
#[must_use]
pub fn zero_checksum_addresses_valid<T: ReceiveTunnels>(
    addresses: &Addresses,
    destination_port: u16,
    tunnels: &T,
) -> bool {
    match addresses {
        Addresses::V4 { .. } => true,
        Addresses::V6 { .. } => tunnels.addresses_valid(destination_port, addresses),
    }
}

/// Whether `bytes` carries a prohibited IPv6 zero checksum.
///
/// Follows RFC 8200 section 8.1 and RFC 6936 section 4, item 8: at least 8
/// octets, a zero Checksum field, IPv6, and a destination port not enabled for
/// zero-checksum mode.
#[must_use]
pub fn is_zero_checksum_error<T: ReceiveTunnels>(
    bytes: &[u8],
    addresses: &Addresses,
    tunnels: &T,
) -> bool {
    if !matches!(addresses, Addresses::V6 { .. }) {
        return false;
    }
    if bytes.len() < HEADER_LEN {
        return false;
    }
    let checksum = u16::from_be_bytes([bytes[6], bytes[7]]);
    if checksum != 0 {
        return false;
    }
    let dst_port = u16::from_be_bytes([bytes[2], bytes[3]]);
    !tunnels.port_enabled(dst_port)
}

/// Whether `entry` is the IPv4 address `target`.
const fn is_v4_eq(entry: &Address, target: [u8; 4]) -> bool {
    match *entry {
        Address::V4(addr) => eq_v4(addr, target),
        Address::V6(_) => false,
    }
}

/// Whether `entry` is the IPv6 address `target`.
const fn is_v6_eq(entry: &Address, target: [u8; 16]) -> bool {
    match *entry {
        Address::V4(_) => false,
        Address::V6(addr) => eq_v6(addr, target),
    }
}

/// Whether `entry` is an IPv4 address.
const fn is_v4_addr(entry: &Address) -> bool {
    matches!(*entry, Address::V4(_))
}

/// Whether `target` appears as an IPv4 address in `addresses`.
const fn contains_v4(addresses: &[Address], target: [u8; 4]) -> bool {
    let mut i = 0;
    while i < addresses.len() {
        if is_v4_eq(&addresses[i], target) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `target` appears as an IPv6 address in `addresses`.
const fn contains_v6(addresses: &[Address], target: [u8; 16]) -> bool {
    let mut i = 0;
    while i < addresses.len() {
        if is_v6_eq(&addresses[i], target) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether any address in `addresses` is an IPv4 address.
const fn has_any_v4(addresses: &[Address]) -> bool {
    let mut i = 0;
    while i < addresses.len() {
        if is_v4_addr(&addresses[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `specific_destination` satisfies the IP-to-UDP delivery contract
/// for `addresses` arriving on an interface with `interface_addresses`
/// (RFC 1122 sections 3.2.1.3 and 4.1.3.5; RFC 2131 section 2).
#[must_use]
pub const fn specific_destination_valid(
    addresses: &Addresses,
    broadcast: BroadcastKind,
    specific_destination: Option<Address>,
    interface_addresses: &[Address],
) -> bool {
    match addresses {
        Addresses::V6 { destination, .. } => match specific_destination {
            Some(Address::V6(sd)) => eq_v6(sd, *destination),
            None | Some(Address::V4(_)) => false,
        },
        Addresses::V4 { destination, .. } => {
            let is_directed = matches!(broadcast, BroadcastKind::DirectedBroadcast);
            let is_limited = eq_v4(*destination, [255, 255, 255, 255]);
            let first = destination[0];
            let is_multicast = (224 <= first) & (first < 240);
            if is_directed | is_limited | is_multicast {
                match specific_destination {
                    Some(Address::V4(sd)) => contains_v4(interface_addresses, sd),
                    None => !has_any_v4(interface_addresses),
                    Some(Address::V6(_)) => false,
                }
            } else {
                match specific_destination {
                    Some(Address::V4(sd)) => eq_v4(sd, *destination),
                    None | Some(Address::V6(_)) => false,
                }
            }
        }
    }
}

/// Builds a rejection outcome with recommended zero-checksum logging
/// (RFC 8200 section 8.1; RFC 6936 section 4, items 8 and 9).
const fn reject(error: ReceiveError, zero_checksum_logged: bool) -> ReceiveOutcome<'static> {
    ReceiveOutcome::Reject(Rejection {
        error,
        logged: false,
        zero_checksum_logged,
    })
}

/// Whether `context` refuses IPv4 datagrams that carry no checksum
/// (RFC 1122 section 4.1.3.4).
const fn refuses_no_checksum(context: &ReceiveContext) -> bool {
    let policy = context.no_checksum;
    match context.addresses {
        Addresses::V4 { .. } => matches!(policy, NoChecksumPolicy::Refuse),
        Addresses::V6 { .. } => false,
    }
}

/// Receives one UDP datagram from `bytes` under `context` and `tunnels`
/// (RFC 768; RFC 1122 4.1.3.4 to 4.1.3.6; RFC 8200 8.1; RFC 6936 section 4;
/// RFC 8085 3.4.1).
///
/// Follows the recommended logging rules: prohibited IPv6 zero checksums set
/// `zero_checksum_logged` independently of the selected discard reason, and
/// `ZeroChecksumIpv6` discards are kept out of the standard log.
#[must_use]
pub fn receive<'a, T: ReceiveTunnels>(
    bytes: &'a [u8],
    context: &ReceiveContext,
    tunnels: &T,
) -> ReceiveOutcome<'a> {
    let zero_log = is_zero_checksum_error(bytes, &context.addresses, tunnels);
    let source = context.source;
    if matches!(source, SourceAddress::Invalid) {
        return reject(ReceiveError::InvalidSource, zero_log);
    }
    let datagram = match read(bytes) {
        Ok(d) => d,
        Err(Refusal::Short) => return reject(ReceiveError::TruncatedHeader, zero_log),
        Err(Refusal::Length) => return reject(ReceiveError::LengthBelowMinimum, zero_log),
        Err(Refusal::Exceeds) => return reject(ReceiveError::LengthExceedsPayload, zero_log),
    };
    let checksum_field = datagram.header.checksum.get();
    let dst_port = datagram.header.destination.get();
    let src_port = datagram.header.source.get();
    let reply_port = if src_port == 0 { None } else { Some(src_port) };
    if checksum_field == 0 {
        if !zero_checksum_permitted(&context.addresses, dst_port, tunnels) {
            return reject(ReceiveError::ZeroChecksumIpv6, zero_log);
        }
        if !zero_checksum_addresses_valid(&context.addresses, dst_port, tunnels) {
            return reject(ReceiveError::ZeroChecksumAddresses, zero_log);
        }
        if refuses_no_checksum(context) {
            return reject(ReceiveError::NoChecksumRefused, zero_log);
        }
        return ReceiveOutcome::Accept(Received {
            source_port: reply_port,
            destination_port: dst_port,
            data: datagram.data,
            addresses: context.addresses,
            checksummed: false,
            specific_destination: context.specific_destination,
        });
    }
    if !verify(&context.addresses, datagram.octets) {
        return reject(ReceiveError::ChecksumMismatch, zero_log);
    }
    ReceiveOutcome::Accept(Received {
        source_port: reply_port,
        destination_port: dst_port,
        data: datagram.data,
        addresses: context.addresses,
        checksummed: true,
        specific_destination: context.specific_destination,
    })
}

/// Derives the pseudo-header addresses at an originating node from the IP
/// header addresses and any active IPv6 Routing header (RFC 8200 sections 4.4
/// and 8.1).
#[must_use]
pub const fn routing_addresses(
    addresses: &Addresses,
    route: &[[u8; 16]],
    segments_left: usize,
) -> Addresses {
    if segments_left == 0 {
        return *addresses;
    }
    if route.is_empty() {
        return *addresses;
    }
    match *addresses {
        Addresses::V6 { source, .. } => Addresses::V6 {
            source,
            destination: route[route.len() - 1],
        },
        Addresses::V4 { .. } => *addresses,
    }
}

/// Whether omitting the UDP checksum is permitted on transmission.
///
/// Follows RFC 768, RFC 1122 4.1.3.4, RFC 8200 8.1, RFC 6936 section 4 items
/// 3-4, and RFC 6936 section 5 item 1.
#[must_use]
pub fn may_omit_checksum<T: SendTunnels>(
    context: &SendContext,
    tunnels: &T,
    source_port: u16,
    destination_port: u16,
) -> bool {
    let req = context.require_checksum;
    if matches!(req, ChecksumRequirement::Required) {
        return false;
    }
    match context.addresses {
        Addresses::V4 { .. } => {
            let v4 = context.ipv4_checksum;
            matches!(v4, Ipv4Checksum::Off)
        }
        Addresses::V6 { .. } => {
            let Some(recv_proto) = tunnels.receiver_protocol(destination_port) else {
                return false;
            };
            let src_match = match tunnels.sender_protocol(source_port) {
                Some(send_proto) => send_proto == recv_proto,
                None => false,
            };
            if src_match {
                return true;
            }
            match tunnels.sender_protocol(destination_port) {
                Some(send_proto) => send_proto == recv_proto,
                None => false,
            }
        }
    }
}

/// Writes a UDP datagram following RFC 8085 section 5.1 (nonzero source port),
/// RFC 8200 section 8.1 (Routing header final destination), and the checksum
/// omission rules (`may_omit_checksum`).
///
/// Returns `false` (leaving `octets` unchanged) if `request.source_port == 0`,
/// if `request.checksum` is [`Checksum::Omitted`] where omission is not
/// permitted, or if `octets` does not fit a UDP datagram.
#[must_use]
pub fn write_recommended<T: SendTunnels>(
    context: &SendContext,
    route: &[[u8; 16]],
    segments_left: usize,
    tunnels: &T,
    request: SendRequest,
    octets: &mut [u8],
) -> bool {
    if request.source_port == 0 {
        return false;
    }
    let ck = request.checksum;
    match ck {
        Checksum::Computed => {}
        Checksum::Omitted => {
            if !may_omit_checksum(
                context,
                tunnels,
                request.source_port,
                request.destination_port,
            ) {
                return false;
            }
        }
    }
    let checksum_addrs = routing_addresses(&context.addresses, route, segments_left);
    write(
        &checksum_addrs,
        request.source_port,
        request.destination_port,
        ck,
        octets,
    )
}

/// Whether the packet quoted in an `ICMPv6` error message originated from this
/// node: its source address is in `local_addresses` and `ports` sends from its
/// source port (RFC 6936 section 4, item 10).
#[must_use]
pub fn quote_originated<T: LocalPorts>(
    quote: &IcmpQuote,
    local_addresses: &[Address],
    ports: &T,
) -> bool {
    let owned = match quote.addresses {
        Addresses::V4 { source, .. } => contains_v4(local_addresses, source),
        Addresses::V6 { source, .. } => contains_v6(local_addresses, source),
    };
    if !owned {
        return false;
    }
    ports.sends_from(quote.source_port)
}

/// Whether this node is allowed to act on an ICMP error quoting `quote`
/// (RFC 6936 section 4, item 10).
///
/// For IPv6 packets that carried a zero UDP checksum (`Checksum::Omitted`),
/// the node must first verify that the quoted packet originated from it.
#[must_use]
pub fn icmp_act_allowed<T: LocalPorts>(
    quote: &IcmpQuote,
    checksum: Checksum,
    local_addresses: &[Address],
    ports: &T,
) -> bool {
    if !matches!(quote.addresses, Addresses::V6 { .. }) {
        return true;
    }
    if !matches!(checksum, Checksum::Omitted) {
        return true;
    }
    quote_originated(quote, local_addresses, ports)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_pz::IntoBytes;

    /// The IPv4 addresses of the tests.
    const V4: Addresses = Addresses::V4 {
        source: [192, 0, 2, 1],
        destination: [198, 51, 100, 7],
    };

    /// The IPv6 addresses of the tests.
    const V6: Addresses = Addresses::V6 {
        source: [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        destination: [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    };

    fn etherparse_checksum(addresses: &Addresses, header: Header, data: &[u8]) -> u16 {
        let theirs = etherparse::UdpHeader {
            source_port: header.source.get(),
            destination_port: header.destination.get(),
            length: header.length.get(),
            checksum: 0,
        };
        let sum = match addresses {
            Addresses::V4 {
                source,
                destination,
            } => theirs.calc_checksum_ipv4_raw(*source, *destination, data),
            Addresses::V6 {
                source,
                destination,
            } => theirs.calc_checksum_ipv6_raw(*source, *destination, data),
        };
        sum.unwrap_or(0)
    }

    #[test]
    fn written_datagrams_read_back_with_etherparse_checksums() {
        for addresses in [V4, V6] {
            for size in [0usize, 1, 2, 7, 64, 1471] {
                let mut octets = std::vec![0u8; HEADER_LEN + size];
                for (i, b) in octets[HEADER_LEN..].iter_mut().enumerate() {
                    *b = (i * 37 + 11) as u8;
                }
                assert!(write(&addresses, 5353, 53, Checksum::Computed, &mut octets));
                let found = read(&octets).ok();
                let Some(found) = found else {
                    panic!("a written datagram reads back");
                };
                assert_eq!(found.octets, &octets[..]);
                assert_eq!(found.data, &octets[HEADER_LEN..]);
                assert_eq!(usize::from(found.header.length.get()), octets.len());
                let theirs = etherparse_checksum(&addresses, found.header, found.data);
                assert_eq!(found.header.checksum.get(), theirs);
                assert!(verify(&addresses, found.octets));
                let flipped = HEADER_LEN.min(octets.len() - 1);
                octets[flipped] ^= 1;
                assert!(!verify(&addresses, &octets));
            }
        }
    }

    #[test]
    fn octets_past_length_are_not_the_datagram() {
        let mut octets = [9u8; 20];
        assert!(write(&V4, 1, 2, Checksum::Computed, &mut octets[..12]));
        let Ok(found) = read(&octets) else {
            panic!("the datagram reads");
        };
        assert_eq!(found.octets, &octets[..12]);
        assert_eq!(found.data, &[9; 4]);
        assert!(verify(&V4, found.octets));
    }

    #[test]
    fn refusals() {
        assert!(matches!(read(&[0; 7]), Err(Refusal::Short)));
        assert!(matches!(
            read(&Header::new(1, 2, 7, 0).as_bytes()),
            Err(Refusal::Length)
        ));
        let mut octets = std::vec::Vec::from(Header::new(1, 2, 9, 0).as_bytes());
        assert!(matches!(read(&octets), Err(Refusal::Exceeds)));
        octets.push(0);
        assert!(read(&octets).is_ok());
        assert!(!write(&V4, 1, 2, Checksum::Computed, &mut [0; 7]));
        assert!(!write(
            &V4,
            1,
            2,
            Checksum::Computed,
            &mut std::vec![0; LENGTH_MAX + 1]
        ));
    }

    #[test]
    fn an_omitted_checksum_is_zero_and_never_verifies() {
        let mut octets = [5u8; 13];
        assert!(write(&V6, 7, 8, Checksum::Omitted, &mut octets));
        assert_eq!(&octets[..HEADER_LEN], &[0, 7, 0, 8, 0, 13, 0, 0]);
        assert!(!verify(&V6, &octets));
    }

    #[test]
    fn a_computed_zero_goes_out_as_all_ones() {
        assert_eq!(transmitted(0), 0xffff);
        assert_eq!(transmitted(0x1234), 0x1234);
    }

    struct SingleTunnel {
        port: u16,
        valid_addrs: bool,
    }

    impl ReceiveTunnels for SingleTunnel {
        fn port_enabled(&self, destination_port: u16) -> bool {
            destination_port == self.port
        }

        fn addresses_valid(&self, destination_port: u16, _addresses: &Addresses) -> bool {
            destination_port == self.port && self.valid_addrs
        }
    }

    struct PairTunnels {
        send: &'static [TunnelRange],
        recv: &'static [TunnelRange],
    }

    impl SendTunnels for PairTunnels {
        fn sender_protocol(&self, port: u16) -> Option<u32> {
            tunnel_protocol(self.send, port)
        }

        fn receiver_protocol(&self, destination_port: u16) -> Option<u32> {
            tunnel_protocol(self.recv, destination_port)
        }
    }

    struct OnePort(u16);

    impl LocalPorts for OnePort {
        fn sends_from(&self, source_port: u16) -> bool {
            source_port == self.0
        }
    }

    #[test]
    fn tunnel_range_lookup() {
        let ranges = [
            TunnelRange {
                low: 4789,
                high: 4789,
                protocol: 1,
            },
            TunnelRange {
                low: 6080,
                high: 6082,
                protocol: 2,
            },
        ];
        assert!(tunnel_enabled(&ranges, 4789));
        assert_eq!(tunnel_protocol(&ranges, 4789), Some(1));
        assert!(!tunnel_enabled(&ranges, 4790));
        assert_eq!(tunnel_protocol(&ranges, 4790), None);
        assert!(tunnel_enabled(&ranges, 6081));
        assert_eq!(tunnel_protocol(&ranges, 6081), Some(2));
        assert!(!tunnel_enabled(&[], 53));
    }

    #[test]
    fn specific_destination_rules() {
        let iface = [
            Address::V4([192, 0, 2, 1]),
            Address::V6([0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
        ];
        let v6_only = [Address::V6([
            0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
        ])];
        // Unicast IPv4: must match header destination.
        assert!(specific_destination_valid(
            &V4,
            BroadcastKind::Other,
            Some(Address::V4([198, 51, 100, 7])),
            &iface
        ));
        assert!(!specific_destination_valid(
            &V4,
            BroadcastKind::Other,
            Some(Address::V4([192, 0, 2, 1])),
            &iface
        ));
        // An IPv6 address: refused, whatever the interface holds.
        assert!(!specific_destination_valid(
            &V4,
            BroadcastKind::Other,
            Some(iface[1]),
            &iface
        ));
        // Multicast IPv4: must be an assigned interface IPv4 address.
        let mcast = Addresses::V4 {
            source: [192, 0, 2, 1],
            destination: [224, 0, 0, 1],
        };
        assert!(specific_destination_valid(
            &mcast,
            BroadcastKind::Other,
            Some(Address::V4([192, 0, 2, 1])),
            &iface
        ));
        assert!(!specific_destination_valid(
            &mcast,
            BroadcastKind::Other,
            Some(Address::V4([224, 0, 0, 1])),
            &iface
        ));
        // Broadcast on interface without IPv4 address (DHCP): None valid.
        let bcast = Addresses::V4 {
            source: [192, 0, 2, 1],
            destination: [255, 255, 255, 255],
        };
        assert!(specific_destination_valid(
            &bcast,
            BroadcastKind::Other,
            None,
            &v6_only
        ));
        assert!(!specific_destination_valid(
            &bcast,
            BroadcastKind::Other,
            None,
            &iface
        ));
        // IPv6: must match header destination.
        assert!(specific_destination_valid(
            &V6,
            BroadcastKind::Other,
            Some(Address::V6([
                0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2
            ])),
            &v6_only
        ));
    }

    #[test]
    fn receive_ipv4_acceptance_and_invalid_source() {
        let mut buf = [0u8; 11];
        buf[8..11].copy_from_slice(b"abc");
        assert!(write(&V4, 1234, 53, Checksum::Computed, &mut buf));
        let ctx4 = ReceiveContext {
            addresses: V4,
            source: SourceAddress::Valid,
            no_checksum: NoChecksumPolicy::Accept,
            specific_destination: Some(Address::V4([198, 51, 100, 7])),
        };
        match receive(&buf, &ctx4, &NoTunnels) {
            ReceiveOutcome::Accept(d) => {
                assert_eq!(d.source_port, Some(1234));
                assert_eq!(d.destination_port, 53);
                assert_eq!(d.data, b"abc");
                assert!(d.checksummed);
            }
            ReceiveOutcome::Reject(_) => panic!("valid IPv4 datagram must be accepted"),
        }
        let bad_src = ReceiveContext {
            source: SourceAddress::Invalid,
            ..ctx4
        };
        assert!(matches!(
            receive(&buf, &bad_src, &NoTunnels),
            ReceiveOutcome::Reject(Rejection {
                error: ReceiveError::InvalidSource,
                logged: false,
                zero_checksum_logged: false,
            })
        ));
    }

    #[test]
    fn receive_ipv6_zero_checksum_and_logging() {
        let mut v6_zero = [0u8; 11];
        v6_zero[8..11].copy_from_slice(b"abc");
        assert!(write(&V6, 0, 53, Checksum::Omitted, &mut v6_zero));
        let ctx6 = ReceiveContext {
            addresses: V6,
            source: SourceAddress::Valid,
            no_checksum: NoChecksumPolicy::Refuse,
            specific_destination: Some(Address::V6([
                0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
            ])),
        };
        assert!(matches!(
            receive(&v6_zero, &ctx6, &NoTunnels),
            ReceiveOutcome::Reject(Rejection {
                error: ReceiveError::ZeroChecksumIpv6,
                logged: false,
                zero_checksum_logged: true,
            })
        ));
        let short_len_v6_zero = [0, 0, 0, 53, 0, 7, 0, 0];
        assert!(matches!(
            receive(&short_len_v6_zero, &ctx6, &NoTunnels),
            ReceiveOutcome::Reject(Rejection {
                error: ReceiveError::LengthBelowMinimum,
                logged: false,
                zero_checksum_logged: true,
            })
        ));
        let tun_ok = SingleTunnel {
            port: 53,
            valid_addrs: true,
        };
        match receive(&v6_zero, &ctx6, &tun_ok) {
            ReceiveOutcome::Accept(d) => {
                assert_eq!(d.source_port, None);
                assert!(!d.checksummed);
            }
            ReceiveOutcome::Reject(_) => panic!("enabled tunnel port must accept"),
        }
        let tun_bad_addr = SingleTunnel {
            port: 53,
            valid_addrs: false,
        };
        assert!(matches!(
            receive(&v6_zero, &ctx6, &tun_bad_addr),
            ReceiveOutcome::Reject(Rejection {
                error: ReceiveError::ZeroChecksumAddresses,
                logged: false,
                zero_checksum_logged: false,
            })
        ));
    }

    static SEND_RANGES: [TunnelRange; 1] = [TunnelRange {
        low: 1234,
        high: 1234,
        protocol: 7,
    }];
    static RECV_RANGES: [TunnelRange; 1] = [TunnelRange {
        low: 4789,
        high: 4789,
        protocol: 7,
    }];
    static OTHER_RANGES: [TunnelRange; 1] = [TunnelRange {
        low: 4789,
        high: 4789,
        protocol: 8,
    }];

    #[test]
    fn send_omission_and_routing_addresses() {
        let matching = PairTunnels {
            send: &SEND_RANGES,
            recv: &RECV_RANGES,
        };
        let mismatched = PairTunnels {
            send: &SEND_RANGES,
            recv: &OTHER_RANGES,
        };
        let ctx6 = SendContext {
            addresses: V6,
            ipv4_checksum: Ipv4Checksum::Off,
            require_checksum: ChecksumRequirement::Default,
        };
        assert!(may_omit_checksum(&ctx6, &matching, 1234, 4789));
        assert!(!may_omit_checksum(&ctx6, &mismatched, 1234, 4789));
        assert!(!may_omit_checksum(&ctx6, &NoTunnels, 1234, 4789));
        let req_ck = SendContext {
            require_checksum: ChecksumRequirement::Required,
            ..ctx6
        };
        assert!(!may_omit_checksum(&req_ck, &matching, 1234, 4789));
        let hop1 = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3];
        let final_dst = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4];
        let route = [hop1, final_dst];
        assert_eq!(
            routing_addresses(&V6, &route, 2),
            Addresses::V6 {
                source: [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
                destination: final_dst,
            }
        );
        assert_eq!(routing_addresses(&V6, &route, 0), V6);
    }

    #[test]
    fn write_recommended_enforces_nonzero_source_and_omission() {
        let matching = PairTunnels {
            send: &SEND_RANGES,
            recv: &RECV_RANGES,
        };
        let ctx6 = SendContext {
            addresses: V6,
            ipv4_checksum: Ipv4Checksum::Off,
            require_checksum: ChecksumRequirement::Default,
        };
        let mut out = [0u8; 11];
        assert!(!write_recommended(
            &ctx6,
            &[],
            0,
            &matching,
            SendRequest {
                source_port: 0,
                destination_port: 4789,
                checksum: Checksum::Computed,
            },
            &mut out
        ));
        assert!(!write_recommended(
            &ctx6,
            &[],
            0,
            &NoTunnels,
            SendRequest {
                source_port: 1234,
                destination_port: 4789,
                checksum: Checksum::Omitted,
            },
            &mut out
        ));
        assert!(write_recommended(
            &ctx6,
            &[],
            0,
            &matching,
            SendRequest {
                source_port: 1234,
                destination_port: 4789,
                checksum: Checksum::Omitted,
            },
            &mut out
        ));
        assert_eq!(&out[6..8], &[0, 0]);
    }

    #[test]
    fn icmp_zero_checksum_origin_check() {
        let local = [Address::V6([
            0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
        ])];
        let quote = IcmpQuote {
            addresses: V6,
            source_port: 1234,
            destination_port: 4789,
        };
        assert!(quote_originated(&quote, &local, &OnePort(1234)));
        assert!(!quote_originated(&quote, &local, &OnePort(9999)));
        assert!(!quote_originated(&quote, &[], &OnePort(1234)));
        assert!(icmp_act_allowed(
            &quote,
            Checksum::Omitted,
            &local,
            &OnePort(1234)
        ));
        assert!(!icmp_act_allowed(
            &quote,
            Checksum::Omitted,
            &[],
            &OnePort(1234)
        ));
        // Non-zero checksum or IPv4 is not gated by RFC 6936 section 4 item 10.
        assert!(icmp_act_allowed(
            &quote,
            Checksum::Computed,
            &[],
            &OnePort(9999)
        ));
    }
}
