//! DHCPv6: reading and writing client, server and relay messages and their
//! options, with no I/O.
//!
//! `Message` reads and writes datagrams, and `codec::Frames<Message>` decodes
//! length-prefixed TCP messages. There is no lease or relay session, server layer,
//! or live transport. The caller owns addresses, lease lifetimes, and
//! retransmissions.
//!
//! DHCPv6 is how a host on an IPv6 network gets addresses, delegated
//! prefixes and settings such as DNS servers. A client sends to UDP port
//! 547 on the multicast address `ff02::1:2`, and servers and relay agents
//! answer to port 546. A client asks with a Solicit, a server offers with an
//! Advertise, the client takes the offer with a Request, and the server
//! confirms it with a Reply. Renew, Rebind, Release and the other messages
//! keep the lease going. A relay agent wraps a client's message in a
//! Relay-forward message to reach a server on another link, and the server
//! answers inside a Relay-reply. This module follows RFC 8415, and reads
//! the DNS options of RFC 3646 too.
//!
//! A client or server message is a type, a 24-bit transaction ID and
//! options. A relay message is a type, a hop count, two addresses and
//! options; the message it carries is the bytes of its Relay Message
//! option, read with [`Message::relayed`]. Each option is a code, a length
//! and a body. Identity associations (IA_NA for addresses, IA_PD for
//! prefixes) hold further options inside their bodies, so options nest.
//!
//! Nothing here reads a socket. A world that plays a DHCPv6 server reads
//! each UDP datagram with [`Message::parse`], starts its reply with
//! [`Message::answer`], adds the addresses and prefixes it hands out, and
//! sends [`Message::to_bytes`] back. Which addresses exist and who gets them
//! is up to world code. For DHCPv6 over TCP, as leasequery uses, a
//! [`Stream<codec::Frames<Message>>`](fictionet::stdlib::codec::Stream) splits the stream into messages.
//!
//! Every reader checks lengths and ranges, because the agent can send any
//! bytes it likes. Options nest at most [`MAX_DEPTH`] deep; deeper ones are
//! kept as raw bytes. Writers refuse fields that cannot be written unchanged.
//! A message that parses writes back to the same bytes. Bounded option
//! body appends return [`Error::Unwritable`] if output storage cannot be
//! reserved.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use std::net::Ipv6Addr;
//! use fictionet::stdlib::protocols::dhcpv6::{msg, opt, DhcpOption, Duid, IaAddr, IaNa, Message};
//!
//! // A client asks for an address: a Solicit with its DUID and one IA_NA.
//! let client = Duid::ll(1, &[0x02, 0, 0, 0, 0, 0x01]);
//! let mut solicit = Message::new(msg::SOLICIT, 0x00ab_cdef);
//! solicit.options.push(DhcpOption::ClientId(client.clone()));
//! solicit.options.push(DhcpOption::ElapsedTime(0));
//! solicit.options.push(DhcpOption::IaNa(IaNa { iaid: 1, t1: 0, t2: 0, options: vec![] }));
//! solicit.options.push(DhcpOption::Oro(vec![opt::DNS_SERVERS]));
//! let datagram = solicit.to_bytes().unwrap();
//!
//! // The server reads it and offers 2001:db8::10 in an Advertise.
//! let server = Duid::en(32473, b"world");
//! let request = Message::parse(&datagram).unwrap();
//! let mut advertise = request.answer(msg::ADVERTISE, &server);
//! for ia in request.ia_na() {
//!     let address = IaAddr { address: "2001:db8::10".parse().unwrap(), preferred: 3600, valid: 7200, options: vec![] };
//!     let options = vec![DhcpOption::IaAddr(address)];
//!     advertise.options.push(DhcpOption::IaNa(IaNa { iaid: ia.iaid, t1: 1800, t2: 2880, options }));
//! }
//! advertise.options.push(DhcpOption::DnsServers(vec!["2001:db8::53".parse().unwrap()]));
//!
//! // The client reads the offer.
//! let offer = Message::parse(&advertise.to_bytes().unwrap()).unwrap();
//! assert_eq!(offer.msg_type, msg::ADVERTISE);
//! assert_eq!(offer.transaction, 0x00ab_cdef);
//! assert_eq!(offer.client_id(), Some(&client));
//! assert_eq!(offer.server_id(), Some(&server));
//! let ia = offer.ia_na().next().unwrap();
//! assert_eq!(ia.iaid, 1);
//! let lease = ia.addresses().next().unwrap();
//! assert_eq!(lease.address, "2001:db8::10".parse::<Ipv6Addr>().unwrap());
//! assert_eq!(lease.valid, 7200);
//! ```

use core::convert::Infallible;
use fictionet::stdlib::codec::{Frames, Reader, append_bounded, be32};
use std::net::Ipv6Addr;

use fictionet::stdlib::codec::{Decode, Step, Wire};

/// The UDP port DHCPv6 clients listen on.
pub const CLIENT_PORT: u16 = 546;
/// The UDP port DHCPv6 servers and relay agents listen on.
pub const SERVER_PORT: u16 = 547;
/// The link-scoped multicast address of every relay agent and server,
/// `ff02::1:2`. Clients send here.
pub const ALL_DHCP_RELAY_AGENTS_AND_SERVERS: Ipv6Addr = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 1, 2);
/// The site-scoped multicast address of every server, `ff05::1:3`.
pub const ALL_DHCP_SERVERS: Ipv6Addr = Ipv6Addr::new(0xff05, 0, 0, 0, 0, 0, 1, 3);

/// The longest message: the most a UDP datagram over IPv6 can carry
/// without jumbograms. Longer bytes are refused, and writers stay within
/// it.
pub const MAX_MESSAGE: usize = 65_527;
/// The longest message over TCP, where a 2-byte length comes before each
/// message (RFC 5460, section 5.1). [`Stream<codec::Frames<Message>>`](fictionet::stdlib::codec::Stream) reads messages this long,
/// and [`Frame`] writes them.
pub const MAX_TCP_MESSAGE: usize = 65_535;
/// The most bytes a [`Stream<codec::Frames<Message>>`](fictionet::stdlib::codec::Stream) holds that have not been taken out: one
/// whole message over TCP and its length.
pub const MAX_BUFFERED: usize = 2 + MAX_TCP_MESSAGE;
/// The length of a client or server message's header: the type and the
/// transaction ID.
pub const CLIENT_HEADER_LEN: usize = 4;
/// The length of a relay message's header: the type, the hop count, the
/// link address and the peer address.
pub const RELAY_HEADER_LEN: usize = 34;
/// How many option lists deep options are read. The options of a message
/// are at depth 0; the options inside an IA_NA are at depth 1, and those
/// inside one of its addresses at depth 2. An option that holds options
/// and sits at this depth or deeper is kept as [`DhcpOption::Other`].
pub const MAX_DEPTH: usize = 8;
/// The shortest DUID read: a 2-byte type and at least one byte of
/// identifier.
pub const MIN_DUID: usize = 3;
/// The longest DUID: a 2-byte type and at most 128 bytes of identifier.
pub const MAX_DUID: usize = 130;
/// The longest domain name in a Domain Search List, in its wire form.
pub const MAX_NAME: usize = 255;
/// The longest label of a domain name.
pub const MAX_LABEL: usize = 63;
/// The hop count past which a relay agent drops a Relay-forward message
/// instead of passing it on.
pub const HOP_COUNT_LIMIT: u8 = 8;
/// A lifetime or time value that means forever.
pub const INFINITY: u32 = 0xffff_ffff;

/// Message types.
pub mod msg {
    /// A client looks for servers.
    pub const SOLICIT: u8 = 1;
    /// A server offers itself, in answer to a Solicit.
    pub const ADVERTISE: u8 = 2;
    /// A client asks one server for addresses and settings.
    pub const REQUEST: u8 = 3;
    /// A client asks whether its addresses still suit the link it is on.
    pub const CONFIRM: u8 = 4;
    /// A client asks the server that gave its leases to extend them.
    pub const RENEW: u8 = 5;
    /// A client asks any server to extend its leases.
    pub const REBIND: u8 = 6;
    /// A server answers a Request, Renew, Rebind, Release, Decline,
    /// Confirm or Information-request, or a Solicit with Rapid Commit.
    pub const REPLY: u8 = 7;
    /// A client gives leases back.
    pub const RELEASE: u8 = 8;
    /// A client says an address it was given is already in use.
    pub const DECLINE: u8 = 9;
    /// A server tells a client to renew or ask for settings again.
    pub const RECONFIGURE: u8 = 10;
    /// A client asks for settings and no addresses.
    pub const INFORMATION_REQUEST: u8 = 11;
    /// A relay agent passes a message on toward the servers.
    pub const RELAY_FORW: u8 = 12;
    /// A server sends a message back through a relay agent.
    pub const RELAY_REPL: u8 = 13;
}

/// Option codes this module reads into typed options.
pub mod opt {
    /// The client's DUID.
    pub const CLIENTID: u16 = 1;
    /// The server's DUID.
    pub const SERVERID: u16 = 2;
    /// An identity association for non-temporary addresses.
    pub const IA_NA: u16 = 3;
    /// An identity association for temporary addresses.
    pub const IA_TA: u16 = 4;
    /// An address inside an IA_NA or IA_TA.
    pub const IAADDR: u16 = 5;
    /// The option codes a client asks for.
    pub const ORO: u16 = 6;
    /// A server's preference, 0 to 255.
    pub const PREFERENCE: u16 = 7;
    /// How long the client has been trying, in hundredths of a second.
    pub const ELAPSED_TIME: u16 = 8;
    /// The message a relay agent carries.
    pub const RELAY_MSG: u16 = 9;
    /// Authentication.
    pub const AUTH: u16 = 11;
    /// A unicast address the client may send to.
    pub const UNICAST: u16 = 12;
    /// A status code and message.
    pub const STATUS_CODE: u16 = 13;
    /// The client takes a Reply to its Solicit at once.
    pub const RAPID_COMMIT: u16 = 14;
    /// The client's user classes.
    pub const USER_CLASS: u16 = 15;
    /// The client's vendor and vendor classes.
    pub const VENDOR_CLASS: u16 = 16;
    /// Vendor-specific information.
    pub const VENDOR_OPTS: u16 = 17;
    /// The relay agent's name for the interface a message came in on.
    pub const INTERFACE_ID: u16 = 18;
    /// The message type a Reconfigure asks the client to send.
    pub const RECONF_MSG: u16 = 19;
    /// The client takes Reconfigure messages.
    pub const RECONF_ACCEPT: u16 = 20;
    /// Recursive DNS servers (RFC 3646).
    pub const DNS_SERVERS: u16 = 23;
    /// The domain search list (RFC 3646).
    pub const DOMAIN_LIST: u16 = 24;
    /// An identity association for prefix delegation.
    pub const IA_PD: u16 = 25;
    /// A prefix inside an IA_PD.
    pub const IAPREFIX: u16 = 26;
    /// How long a client waits before asking for settings again.
    pub const INFORMATION_REFRESH_TIME: u16 = 32;
    /// The longest wait between Solicit retransmissions.
    pub const SOL_MAX_RT: u16 = 82;
    /// The longest wait between Information-request retransmissions.
    pub const INF_MAX_RT: u16 = 83;
}

/// Status codes, carried in a Status Code option.
pub mod status {
    /// It worked.
    pub const SUCCESS: u16 = 0;
    /// It failed for a reason no other code names.
    pub const UNSPEC_FAIL: u16 = 1;
    /// The server has no addresses for this IA.
    pub const NO_ADDRS_AVAIL: u16 = 2;
    /// The server has no lease for this IA.
    pub const NO_BINDING: u16 = 3;
    /// The prefix of the address does not suit the client's link.
    pub const NOT_ON_LINK: u16 = 4;
    /// The client sent by unicast and must use multicast.
    pub const USE_MULTICAST: u16 = 5;
    /// The server has no prefixes for this IA.
    pub const NO_PREFIX_AVAIL: u16 = 6;
}

/// DUID types: the first two bytes of a [`Duid`].
pub mod duid_type {
    /// A link-layer address and a time.
    pub const LLT: u16 = 1;
    /// An enterprise number and an identifier the vendor assigns.
    pub const EN: u16 = 2;
    /// A link-layer address.
    pub const LL: u16 = 3;
    /// A UUID.
    pub const UUID: u16 = 4;
}

/// Hardware types used in DUIDs, from the ARP parameters registry.
pub mod hardware {
    /// Ethernet.
    pub const ETHERNET: u16 = 1;
}

/// A DHCP Unique Identifier: the bytes that name a client or a server,
/// starting with a 2-byte type. A DUID is read only if it is
/// [`MIN_DUID`] to [`MAX_DUID`] bytes long; writers refuse any other.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Duid(pub Vec<u8>);

impl Duid {
    /// A DUID-LLT: a hardware type, a time in seconds since midnight UTC on
    /// 2000-01-01, and a link-layer address.
    pub fn llt(hardware: u16, time: u32, link_layer: &[u8]) -> Duid {
        let mut b = Vec::with_capacity(8 + link_layer.len());
        b.extend_from_slice(&duid_type::LLT.to_be_bytes());
        b.extend_from_slice(&hardware.to_be_bytes());
        b.extend_from_slice(&time.to_be_bytes());
        b.extend_from_slice(link_layer);
        Duid(b)
    }

    /// A DUID-EN: an IANA enterprise number and an identifier.
    pub fn en(enterprise: u32, id: &[u8]) -> Duid {
        let mut b = Vec::with_capacity(6 + id.len());
        b.extend_from_slice(&duid_type::EN.to_be_bytes());
        b.extend_from_slice(&enterprise.to_be_bytes());
        b.extend_from_slice(id);
        Duid(b)
    }

    /// A DUID-LL: a hardware type and a link-layer address.
    pub fn ll(hardware: u16, link_layer: &[u8]) -> Duid {
        let mut b = Vec::with_capacity(4 + link_layer.len());
        b.extend_from_slice(&duid_type::LL.to_be_bytes());
        b.extend_from_slice(&hardware.to_be_bytes());
        b.extend_from_slice(link_layer);
        Duid(b)
    }

    /// A DUID-UUID (RFC 6355).
    pub fn uuid(uuid: [u8; 16]) -> Duid {
        let mut b = Vec::with_capacity(18);
        b.extend_from_slice(&duid_type::UUID.to_be_bytes());
        b.extend_from_slice(&uuid);
        Duid(b)
    }

    /// The DUID's type, if it has two bytes for one.
    pub fn kind(&self) -> Option<u16> {
        match self.0.as_slice() {
            [a, b, ..] => Some(u16::from_be_bytes([*a, *b])),
            _ => None,
        }
    }

    /// Whether the DUID's length is one a message may carry.
    pub fn is_valid(&self) -> bool {
        (MIN_DUID..=MAX_DUID).contains(&self.0.len())
    }
}

impl Wire for Duid {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a DUID. Refuses lengths outside [`MIN_DUID`] through [`MAX_DUID`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if !(MIN_DUID..=MAX_DUID).contains(&bytes.len()) {
            return Err(Error::BadOption(opt::CLIENTID));
        }
        Ok(Self(bytes.to_vec()))
    }

    /// Appends a DUID. Refuses invalid lengths. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if !self.is_valid() {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(&self.0);
        Ok(())
    }
}

/// An identity association for non-temporary addresses (IA_NA): the
/// addresses a server gives a client, under an ID the client picks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IaNa {
    /// The identity association's ID, picked by the client.
    pub iaid: u32,
    /// Seconds until the client should renew with the same server.
    pub t1: u32,
    /// Seconds until the client should rebind with any server.
    pub t2: u32,
    /// The options inside: [`IaAddr`]s and a status code, usually.
    pub options: Vec<DhcpOption>,
}

/// An identity association for temporary addresses (IA_TA).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IaTa {
    /// The identity association's ID, picked by the client.
    pub iaid: u32,
    /// The options inside: [`IaAddr`]s and a status code, usually.
    pub options: Vec<DhcpOption>,
}

/// An address inside an IA_NA or IA_TA (IAADDR), with its lifetimes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IaAddr {
    /// The address.
    pub address: Ipv6Addr,
    /// Seconds the address stays preferred.
    pub preferred: u32,
    /// Seconds the address stays valid.
    pub valid: u32,
    /// The options inside: a status code, usually.
    pub options: Vec<DhcpOption>,
}

/// An identity association for prefix delegation (IA_PD): the prefixes a
/// server delegates to a router, under an ID the router picks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IaPd {
    /// The identity association's ID, picked by the client.
    pub iaid: u32,
    /// Seconds until the client should renew with the same server.
    pub t1: u32,
    /// Seconds until the client should rebind with any server.
    pub t2: u32,
    /// The options inside: [`IaPrefix`]es and a status code, usually.
    pub options: Vec<DhcpOption>,
}

/// A prefix inside an IA_PD (IAPREFIX), with its lifetimes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IaPrefix {
    /// Seconds the prefix stays preferred.
    pub preferred: u32,
    /// Seconds the prefix stays valid.
    pub valid: u32,
    /// The prefix length in bits, 0 to 128.
    pub prefix_len: u8,
    /// The prefix.
    pub prefix: Ipv6Addr,
    /// The options inside: a status code, usually.
    pub options: Vec<DhcpOption>,
}

/// A status code and a message for people to read.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StatusCode {
    /// The code, one of [`status`].
    pub code: u16,
    /// The message, in UTF-8. It may be empty. A message that ends in a
    /// NUL byte is refused, as RFC 8415 does not allow one.
    pub message: String,
}

/// The Authentication option's fields.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Auth {
    /// The authentication protocol: 3 is reconfigure key.
    pub protocol: u8,
    /// The algorithm the protocol uses.
    pub algorithm: u8,
    /// The replay detection method: 0 is a counter.
    pub rdm: u8,
    /// The replay detection value.
    pub replay_detection: u64,
    /// The protocol's own bytes, unread.
    pub info: Vec<u8>,
}

/// One option. Options this module knows are read into their fields;
/// any other is kept as its code and body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DhcpOption {
    /// Option 1: the client's DUID.
    ClientId(Duid),
    /// Option 2: the server's DUID.
    ServerId(Duid),
    /// Option 3: an identity association for non-temporary addresses.
    IaNa(IaNa),
    /// Option 4: an identity association for temporary addresses.
    IaTa(IaTa),
    /// Option 5: an address and its lifetimes.
    IaAddr(IaAddr),
    /// Option 6: the option codes a client asks for.
    Oro(Vec<u16>),
    /// Option 7: a server's preference. 255 tells the client to take this
    /// server at once.
    Preference(u8),
    /// Option 8: how long the client has been trying, in hundredths of a
    /// second.
    ElapsedTime(u16),
    /// Option 9: the message a relay agent carries, as bytes. Read it with
    /// [`Message::parse`] or [`Message::relayed`].
    RelayMessage(Vec<u8>),
    /// Option 11: authentication.
    Auth(Auth),
    /// Option 12: the server's address, which the client may send to
    /// directly.
    Unicast(Ipv6Addr),
    /// Option 13: a status code and message.
    StatusCode(StatusCode),
    /// Option 14: the client takes a Reply to its Solicit at once.
    RapidCommit,
    /// Option 15: the client's user classes, each as bytes. It holds at
    /// least one; readers and writers refuse an empty list.
    UserClass(Vec<Vec<u8>>),
    /// Option 16: the client's vendor and its vendor classes.
    VendorClass {
        /// The vendor's IANA enterprise number.
        enterprise: u32,
        /// The vendor classes, each as bytes. It holds at least one; an
        /// empty list is refused by readers and writers.
        classes: Vec<Vec<u8>>,
    },
    /// Option 17: vendor-specific information.
    VendorOpts {
        /// The vendor's IANA enterprise number.
        enterprise: u32,
        /// The vendor's options, unread. They must be a run of options, each
        /// a 2-byte code, a 2-byte length and that many bytes; other bytes
        /// are refused by readers and writers.
        data: Vec<u8>,
    },
    /// Option 18: the relay agent's name for an interface, as bytes.
    InterfaceId(Vec<u8>),
    /// Option 19: the message type a Reconfigure asks for: Renew, Rebind
    /// or Information-request.
    ReconfigureMessage(u8),
    /// Option 20: the client takes Reconfigure messages.
    ReconfigureAccept,
    /// Option 23: recursive DNS servers. It holds at least one; an empty
    /// list is refused by readers and writers.
    DnsServers(Vec<Ipv6Addr>),
    /// Option 24: the domain search list, each name with dots between its
    /// labels and no dot at the end. The root is the empty string. Labels
    /// hold letters, digits, hyphens and underscores. A list in the right
    /// form with any other byte in a label is kept as
    /// [`DhcpOption::Other`], since a dot inside a label could not be told
    /// apart from one between labels.
    DomainList(Vec<String>),
    /// Option 25: an identity association for prefix delegation.
    IaPd(IaPd),
    /// Option 26: a prefix and its lifetimes.
    IaPrefix(IaPrefix),
    /// Option 32: how long a client waits before asking for settings
    /// again, in seconds.
    InformationRefreshTime(u32),
    /// Option 82: the longest wait between Solicits, in seconds.
    SolMaxRt(u32),
    /// Option 83: the longest wait between Information-requests, in
    /// seconds.
    InfMaxRt(u32),
    /// Any other option, with its body unread.
    Other {
        /// The option code.
        code: u16,
        /// The option body.
        data: Vec<u8>,
    },
}

impl DhcpOption {
    /// The option's code.
    pub fn code(&self) -> u16 {
        match self {
            DhcpOption::ClientId(_) => opt::CLIENTID,
            DhcpOption::ServerId(_) => opt::SERVERID,
            DhcpOption::IaNa(_) => opt::IA_NA,
            DhcpOption::IaTa(_) => opt::IA_TA,
            DhcpOption::IaAddr(_) => opt::IAADDR,
            DhcpOption::Oro(_) => opt::ORO,
            DhcpOption::Preference(_) => opt::PREFERENCE,
            DhcpOption::ElapsedTime(_) => opt::ELAPSED_TIME,
            DhcpOption::RelayMessage(_) => opt::RELAY_MSG,
            DhcpOption::Auth(_) => opt::AUTH,
            DhcpOption::Unicast(_) => opt::UNICAST,
            DhcpOption::StatusCode(_) => opt::STATUS_CODE,
            DhcpOption::RapidCommit => opt::RAPID_COMMIT,
            DhcpOption::UserClass(_) => opt::USER_CLASS,
            DhcpOption::VendorClass { .. } => opt::VENDOR_CLASS,
            DhcpOption::VendorOpts { .. } => opt::VENDOR_OPTS,
            DhcpOption::InterfaceId(_) => opt::INTERFACE_ID,
            DhcpOption::ReconfigureMessage(_) => opt::RECONF_MSG,
            DhcpOption::ReconfigureAccept => opt::RECONF_ACCEPT,
            DhcpOption::DnsServers(_) => opt::DNS_SERVERS,
            DhcpOption::DomainList(_) => opt::DOMAIN_LIST,
            DhcpOption::IaPd(_) => opt::IA_PD,
            DhcpOption::IaPrefix(_) => opt::IAPREFIX,
            DhcpOption::InformationRefreshTime(_) => opt::INFORMATION_REFRESH_TIME,
            DhcpOption::SolMaxRt(_) => opt::SOL_MAX_RT,
            DhcpOption::InfMaxRt(_) => opt::INF_MAX_RT,
            DhcpOption::Other { code, .. } => *code,
        }
    }
}

macro_rules! association_status {
    ($($type:ty),+ $(,)?) => {$(
        impl $type {
            /// The status code inside this association, if present.
            pub fn status(&self) -> Option<&StatusCode> {
                find_status(&self.options)
            }
        }
    )+};
}

association_status!(IaNa, IaTa, IaAddr, IaPd, IaPrefix);

impl IaNa {
    /// The addresses inside.
    pub fn addresses(&self) -> impl Iterator<Item = &IaAddr> {
        self.options.iter().filter_map(|o| {
            if let DhcpOption::IaAddr(a) = o {
                Some(a)
            } else {
                None
            }
        })
    }
}

impl IaTa {
    /// The addresses inside.
    pub fn addresses(&self) -> impl Iterator<Item = &IaAddr> {
        self.options.iter().filter_map(|o| {
            if let DhcpOption::IaAddr(a) = o {
                Some(a)
            } else {
                None
            }
        })
    }
}

impl IaPd {
    /// The prefixes inside.
    pub fn prefixes(&self) -> impl Iterator<Item = &IaPrefix> {
        self.options.iter().filter_map(|o| {
            if let DhcpOption::IaPrefix(p) = o {
                Some(p)
            } else {
                None
            }
        })
    }
}

/// Why bytes are not a DHCPv6 message, or why a value cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bytes are shorter than the message's header.
    Short,
    /// The bytes are longer than [`MAX_MESSAGE`]; the length is given.
    TooLong(usize),
    /// An option's header or body runs past the end of the bytes that hold
    /// it, or a TCP message's length prefix or body ended early.
    Truncated,
    /// The option with this code has a body its definition does not
    /// allow, such as the wrong length.
    BadOption(u16),
    /// Bytes followed the TCP message.
    Trailing,
    /// The value cannot be written without changing it: a field or option
    /// exceeds its limit, an option changes form when read, or a field
    /// unused by the message type is nonzero.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Short => f.write_str("shorter than a DHCPv6 header"),
    Error::TooLong(n) => write!(f, "{n} bytes, longer than a DHCPv6 message may be"),
    Error::Truncated => {
        f.write_str("an option or TCP message runs past the end of its bytes")
    }
    Error::BadOption(c) => write!(f, "option {c} is malformed"),
    Error::Trailing => f.write_str("bytes after the DHCPv6 TCP message"),
    Error::Unwritable => f.write_str("DHCPv6 value cannot be written without changing it"),
});

/// One DHCPv6 message. Client and server messages use `transaction`;
/// relay messages ([`msg::RELAY_FORW`] and [`msg::RELAY_REPL`]) use
/// `hop_count`, `link_address` and `peer_address` instead. Which fields
/// are written depends on `msg_type`, and the fields a message does not
/// use read back as zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    /// The message type, one of [`msg`] or any other value.
    pub msg_type: u8,
    /// The 24-bit transaction ID the client picks. Only its low 24 bits
    /// are written.
    pub transaction: u32,
    /// How many relay agents have passed the message on before this one.
    pub hop_count: u8,
    /// An address the server can use to tell which link the client is on,
    /// or zero.
    pub link_address: Ipv6Addr,
    /// The address of the client or relay agent the message came from, or
    /// goes to.
    pub peer_address: Ipv6Addr,
    /// The options, in order.
    pub options: Vec<DhcpOption>,
}

impl Message {
    /// A client or server message of type `msg_type`, with no options.
    pub fn new(msg_type: u8, transaction: u32) -> Message {
        Message {
            msg_type,
            transaction: transaction & 0x00ff_ffff,
            hop_count: 0,
            link_address: Ipv6Addr::UNSPECIFIED,
            peer_address: Ipv6Addr::UNSPECIFIED,
            options: Vec::new(),
        }
    }

    /// A Relay-forward message that carries `inner`, as a relay agent
    /// sends it, with transaction ID 0. A relay agent that received `inner`
    /// from a client uses hop count 0; one that received a Relay-forward
    /// uses its hop count plus 1.
    ///
    /// Returns [`Error::Unwritable`] when `inner` cannot be written.
    /// The outer message's [`Wire::write`] refuses it if it does not fit
    /// within [`MAX_MESSAGE`].
    pub fn relay_forward(
        inner: &Message,
        hop_count: u8,
        link_address: Ipv6Addr,
        peer_address: Ipv6Addr,
    ) -> Result<Message, Error> {
        Ok(Message {
            msg_type: msg::RELAY_FORW,
            transaction: 0,
            hop_count,
            link_address,
            peer_address,
            options: vec![DhcpOption::RelayMessage(inner.to_bytes()?)],
        })
    }

    /// Reads the message in `b`, refusing more than `limit` bytes.
    fn parse_within(b: &[u8], limit: usize) -> Result<Message, Error> {
        if b.len() > limit {
            return Err(Error::TooLong(b.len()));
        }
        let &msg_type = b.first().ok_or(Error::Short)?;
        let mut m = Message::new(msg_type, 0);
        let rest = if m.is_relay() {
            if b.len() < RELAY_HEADER_LEN {
                return Err(Error::Short);
            }
            m.hop_count = b[1];
            m.link_address = addr(b, 2);
            m.peer_address = addr(b, 18);
            &b[RELAY_HEADER_LEN..]
        } else {
            if b.len() < CLIENT_HEADER_LEN {
                return Err(Error::Short);
            }
            m.transaction = u32::from_be_bytes([0, b[1], b[2], b[3]]);
            &b[CLIENT_HEADER_LEN..]
        };
        m.options = parse_options(rest, 0)?;
        Ok(m)
    }

    /// The message's bytes, in at most `limit` bytes.
    fn write_within(&self, limit: usize) -> Result<Vec<u8>, Error> {
        if (self.is_relay() && self.transaction != 0)
            || (!self.is_relay()
                && (self.transaction > 0x00ff_ffff
                    || self.hop_count != 0
                    || self.link_address != Ipv6Addr::UNSPECIFIED
                    || self.peer_address != Ipv6Addr::UNSPECIFIED))
        {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::new();
        out.push(self.msg_type);
        if self.is_relay() {
            out.push(self.hop_count);
            out.extend_from_slice(&self.link_address.octets());
            out.extend_from_slice(&self.peer_address.octets());
        } else {
            out.extend_from_slice(&self.transaction.to_be_bytes()[1..]);
        }
        let budget = limit - out.len();
        out.extend_from_slice(&encode_options(&self.options, 0, budget).ok_or(Error::Unwritable)?);
        Ok(out)
    }

    /// Whether this is a relay message: Relay-forward or Relay-reply.
    pub fn is_relay(&self) -> bool {
        self.msg_type == msg::RELAY_FORW || self.msg_type == msg::RELAY_REPL
    }

    /// The first option with code `code`.
    pub fn option(&self, code: u16) -> Option<&DhcpOption> {
        self.options.iter().find(|o| o.code() == code)
    }

    /// The client's DUID, from the Client Identifier option.
    pub fn client_id(&self) -> Option<&Duid> {
        self.options.iter().find_map(|o| {
            if let DhcpOption::ClientId(d) = o {
                Some(d)
            } else {
                None
            }
        })
    }

    /// The server's DUID, from the Server Identifier option.
    pub fn server_id(&self) -> Option<&Duid> {
        self.options.iter().find_map(|o| {
            if let DhcpOption::ServerId(d) = o {
                Some(d)
            } else {
                None
            }
        })
    }

    /// The message's own status code, if it has one. Status codes inside
    /// identity associations are read from those.
    pub fn status(&self) -> Option<&StatusCode> {
        find_status(&self.options)
    }

    /// The identity associations for non-temporary addresses.
    pub fn ia_na(&self) -> impl Iterator<Item = &IaNa> {
        self.options.iter().filter_map(|o| {
            if let DhcpOption::IaNa(ia) = o {
                Some(ia)
            } else {
                None
            }
        })
    }

    /// The identity associations for temporary addresses.
    pub fn ia_ta(&self) -> impl Iterator<Item = &IaTa> {
        self.options.iter().filter_map(|o| {
            if let DhcpOption::IaTa(ia) = o {
                Some(ia)
            } else {
                None
            }
        })
    }

    /// The identity associations for prefix delegation.
    pub fn ia_pd(&self) -> impl Iterator<Item = &IaPd> {
        self.options.iter().filter_map(|o| {
            if let DhcpOption::IaPd(ia) = o {
                Some(ia)
            } else {
                None
            }
        })
    }

    /// The option codes the client asks for, from the Option Request
    /// option. It is empty if there is no such option.
    pub fn requested_options(&self) -> &[u16] {
        self.options
            .iter()
            .find_map(|o| {
                if let DhcpOption::Oro(c) = o {
                    Some(c.as_slice())
                } else {
                    None
                }
            })
            .unwrap_or(&[])
    }

    /// The relay agent's name for the interface the message came in on,
    /// from the Interface-Id option.
    pub fn interface_id(&self) -> Option<&[u8]> {
        self.options.iter().find_map(|o| {
            if let DhcpOption::InterfaceId(b) = o {
                Some(b.as_slice())
            } else {
                None
            }
        })
    }

    /// The message a relay message carries, read from its Relay Message
    /// option. It returns `None` if there is no such option, or if this is
    /// not a relay message, since RFC 8415 (section 21.10) puts the option
    /// only in those. That message may be a relay message too; call this
    /// again to unwrap it. Each call reads the inner bytes afresh, so a
    /// server should stop after [`HOP_COUNT_LIMIT`] + 1 layers, the most
    /// that relay agents pass on.
    pub fn relayed(&self) -> Option<Result<Message, Error>> {
        if !self.is_relay() {
            return None;
        }
        self.options.iter().find_map(|o| {
            if let DhcpOption::RelayMessage(b) = o {
                Some(Message::parse(b))
            } else {
                None
            }
        })
    }

    /// The start of a server's answer to this client message: a message of
    /// type `msg_type` (usually [`msg::ADVERTISE`] or [`msg::REPLY`]) with
    /// the same transaction ID, the server's DUID, and the client's DUID
    /// copied if this message has one. The caller adds the rest.
    pub fn answer(&self, msg_type: u8, server_id: &Duid) -> Message {
        let mut m = Message::new(msg_type, self.transaction);
        m.options.push(DhcpOption::ServerId(server_id.clone()));
        if let Some(c) = self.client_id() {
            m.options.push(DhcpOption::ClientId(c.clone()));
        }
        m
    }

    /// The Relay-reply that sends `inner` back through the relay agent
    /// that sent this Relay-forward. It copies the hop count, the link and
    /// peer addresses, and the Interface-Id option if there is one.
    ///
    /// Returns [`Error::Unwritable`] when `inner` cannot be written.
    /// The outer message's [`Wire::write`] refuses it if it does not fit
    /// within [`MAX_MESSAGE`].
    pub fn relay_reply(&self, inner: &Message) -> Result<Message, Error> {
        let mut options = Vec::new();
        if let Some(id) = self.interface_id() {
            options.push(DhcpOption::InterfaceId(id.to_vec()));
        }
        options.push(DhcpOption::RelayMessage(inner.to_bytes()?));
        Ok(Message {
            msg_type: msg::RELAY_REPL,
            transaction: 0,
            hop_count: self.hop_count,
            link_address: self.link_address,
            peer_address: self.peer_address,
            options,
        })
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one UDP message. Refuses short headers, malformed options, and messages above [`MAX_MESSAGE`].
    fn parse(b: &[u8]) -> Result<Message, Error> {
        Message::parse_within(b, MAX_MESSAGE)
    }

    /// Appends a UDP message. Refuses unused nonzero fields, invalid options,
    /// excess nesting, and size limits. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        out.extend_from_slice(&self.write_within(MAX_MESSAGE)?);
        Ok(())
    }
    fn to_bytes(&self) -> Result<Vec<u8>, Self::WriteError> {
        self.write_within(MAX_MESSAGE)
    }
}

/// One DHCPv6 TCP message with its two-byte length prefix.
///
/// [`Wire`] permits up to [`MAX_TCP_MESSAGE`] payload bytes. Use
/// [`Message`]'s [`Wire`] implementation for the smaller UDP limit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame(
    /// The message carried by this frame.
    pub Message,
);

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one length-prefixed TCP message.
    /// Refuses malformed messages, short prefixes or bodies, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let step = match Frames::<Message>::new().decode(bytes, true) {
            Ok(step) => step,
            Err(never) => match never {},
        };
        match step {
            Step::Item(message, used) if used == bytes.len() => message.map(Self),
            Step::Item(_, _) => Err(Error::Trailing),
            _ => Err(Error::Truncated),
        }
    }

    /// Appends a TCP message. Refuses unused nonzero fields, invalid options,
    /// excess nesting, and size limits. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.0.write_within(MAX_TCP_MESSAGE)?;
        let len = u16::try_from(bytes.len()).map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&len.to_be_bytes());
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads DHCPv6 TCP messages without retaining input bytes.
    ///
    /// Use with [`Stream<codec::Frames<Message>>`](fictionet::stdlib::codec::Stream) for at most [`MAX_BUFFERED`] unread bytes. Each
    /// two-byte length delimits one item. Malformed messages are error items,
    /// so the next message can still be read. Framing has no protocol errors.
    /// Partial prefixes and bodies return [`Step::Need`], including at EOF;
    /// the driver reports [`Fail::Truncated`](fictionet::stdlib::codec::Fail::Truncated). UDP uses [`Wire`] on [`Message`].
    ///
    /// ```
    /// use fictionet::stdlib::codec::Frames;
    /// use fictionet::stdlib::protocols::dhcpv6::{Frame, Message, msg};
    /// use fictionet::stdlib::codec::{Stream, Wire};
    ///
    /// let message = Message::new(msg::SOLICIT, 7);
    /// let bytes = Wire::to_bytes(&Frame(message.clone()))?;
    /// let mut stream = Stream::new(Frames::<Message>::new());
    /// assert_eq!(stream.push(&bytes), bytes.len());
    /// assert_eq!(stream.next(), Some(Ok(Ok(message))));
    /// stream.end();
    /// assert_eq!(stream.next(), None);
    /// # Ok::<(), fictionet::stdlib::protocols::dhcpv6::Error>(())
    /// ```
    Message => (Result<Message, Error>, Infallible, ());
    name = "DHCPv6 over TCP";
    default {}
    capacity(_limit) { MAX_BUFFERED }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        _limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let Some(&[a, b]) = input.get(..2) else {
            return Ok(None);
        };
        // The two-byte length is at most MAX_TCP_MESSAGE.
        let used = 2usize.saturating_add(usize::from(u16::from_be_bytes([a, b])));
        let Some(body) = input.get(2..used) else {
            return Ok(None);
        };
        Ok(Some((Message::parse_within(body, MAX_TCP_MESSAGE), used)))
    }
}

fn find_status(options: &[DhcpOption]) -> Option<&StatusCode> {
    options.iter().find_map(|o| {
        if let DhcpOption::StatusCode(s) = o {
            Some(s)
        } else {
            None
        }
    })
}

/// Reads an option list at `depth`.
fn parse_options(b: &[u8], depth: usize) -> Result<Vec<DhcpOption>, Error> {
    let mut out = Vec::new();
    let mut r = Reader::new(b);
    while !r.is_empty() {
        let (code, body) = r.tlv_u16_be().map_err(|_| Error::Truncated)?;
        out.push(parse_option(code, body, depth)?);
    }
    Ok(out)
}

/// Reads one option's body. Options that hold options are read only above
/// [`MAX_DEPTH`]; at it, they are kept as [`DhcpOption::Other`].
fn parse_option(code: u16, b: &[u8], depth: usize) -> Result<DhcpOption, Error> {
    let bad = Error::BadOption(code);
    let fixed = |n: usize| if b.len() == n { Ok(()) } else { Err(bad) };
    let at_least = |n: usize| if b.len() >= n { Ok(()) } else { Err(bad) };
    let nest = depth < MAX_DEPTH;
    Ok(match code {
        opt::CLIENTID | opt::SERVERID => {
            if !(MIN_DUID..=MAX_DUID).contains(&b.len()) {
                return Err(bad);
            }
            let d = Duid(b.to_vec());
            if code == opt::CLIENTID {
                DhcpOption::ClientId(d)
            } else {
                DhcpOption::ServerId(d)
            }
        }
        opt::IA_NA if nest => {
            at_least(12)?;
            let options = parse_options(&b[12..], depth + 1)?;
            DhcpOption::IaNa(IaNa {
                iaid: be32(b, 0).ok_or(bad)?,
                t1: be32(b, 4).ok_or(bad)?,
                t2: be32(b, 8).ok_or(bad)?,
                options,
            })
        }
        opt::IA_TA if nest => {
            at_least(4)?;
            DhcpOption::IaTa(IaTa {
                iaid: be32(b, 0).ok_or(bad)?,
                options: parse_options(&b[4..], depth + 1)?,
            })
        }
        opt::IAADDR if nest => {
            at_least(24)?;
            let options = parse_options(&b[24..], depth + 1)?;
            DhcpOption::IaAddr(IaAddr {
                address: addr(b, 0),
                preferred: be32(b, 16).ok_or(bad)?,
                valid: be32(b, 20).ok_or(bad)?,
                options,
            })
        }
        opt::IA_PD if nest => {
            at_least(12)?;
            let options = parse_options(&b[12..], depth + 1)?;
            DhcpOption::IaPd(IaPd {
                iaid: be32(b, 0).ok_or(bad)?,
                t1: be32(b, 4).ok_or(bad)?,
                t2: be32(b, 8).ok_or(bad)?,
                options,
            })
        }
        opt::IAPREFIX if nest => {
            at_least(25)?;
            if b[8] > 128 {
                return Err(bad);
            }
            let options = parse_options(&b[25..], depth + 1)?;
            DhcpOption::IaPrefix(IaPrefix {
                preferred: be32(b, 0).ok_or(bad)?,
                valid: be32(b, 4).ok_or(bad)?,
                prefix_len: b[8],
                prefix: addr(b, 9),
                options,
            })
        }
        opt::ORO => {
            if !b.len().is_multiple_of(2) {
                return Err(bad);
            }
            DhcpOption::Oro(
                b.as_chunks::<2>()
                    .0
                    .iter()
                    .map(|c| u16::from_be_bytes([c[0], c[1]]))
                    .collect(),
            )
        }
        opt::PREFERENCE => {
            fixed(1)?;
            DhcpOption::Preference(b[0])
        }
        opt::ELAPSED_TIME => {
            fixed(2)?;
            DhcpOption::ElapsedTime(u16::from_be_bytes([b[0], b[1]]))
        }
        opt::RELAY_MSG => DhcpOption::RelayMessage(b.to_vec()),
        opt::AUTH => {
            at_least(11)?;
            let mut replay = [0u8; 8];
            replay.copy_from_slice(&b[3..11]);
            DhcpOption::Auth(Auth {
                protocol: b[0],
                algorithm: b[1],
                rdm: b[2],
                replay_detection: u64::from_be_bytes(replay),
                info: b[11..].to_vec(),
            })
        }
        opt::UNICAST => {
            fixed(16)?;
            DhcpOption::Unicast(addr(b, 0))
        }
        opt::STATUS_CODE => {
            at_least(2)?;
            // RFC 8415, section 21.13: the message is not null-terminated.
            if b.len() > 2 && b[b.len() - 1] == 0 {
                return Err(bad);
            }
            let message = std::str::from_utf8(&b[2..]).map_err(|_| bad)?.to_string();
            DhcpOption::StatusCode(StatusCode {
                code: u16::from_be_bytes([b[0], b[1]]),
                message,
            })
        }
        opt::RAPID_COMMIT => {
            fixed(0)?;
            DhcpOption::RapidCommit
        }
        opt::USER_CLASS => {
            // RFC 8415, section 21.15: one or more user classes.
            at_least(2)?;
            DhcpOption::UserClass(parse_counted(b).ok_or(bad)?)
        }
        opt::VENDOR_CLASS => {
            // RFC 8415, section 21.16: one or more vendor classes.
            at_least(6)?;
            DhcpOption::VendorClass {
                enterprise: be32(b, 0).ok_or(bad)?,
                classes: parse_counted(&b[4..]).ok_or(bad)?,
            }
        }
        opt::VENDOR_OPTS => {
            at_least(4)?;
            // Section 21.17: the vendor's options are code, length, value.
            if !options_in_form(&b[4..]) {
                return Err(bad);
            }
            DhcpOption::VendorOpts {
                enterprise: be32(b, 0).ok_or(bad)?,
                data: b[4..].to_vec(),
            }
        }
        opt::INTERFACE_ID => DhcpOption::InterfaceId(b.to_vec()),
        opt::RECONF_MSG => {
            fixed(1)?;
            DhcpOption::ReconfigureMessage(b[0])
        }
        opt::RECONF_ACCEPT => {
            fixed(0)?;
            DhcpOption::ReconfigureAccept
        }
        opt::DNS_SERVERS => {
            // RFC 3646, section 3: one or more servers.
            if b.is_empty() || !b.len().is_multiple_of(16) {
                return Err(bad);
            }
            DhcpOption::DnsServers(b.as_chunks::<16>().0.iter().map(|c| addr(c, 0)).collect())
        }
        opt::DOMAIN_LIST => match parse_names(b).ok_or(bad)? {
            Names::Hosts(names) => DhcpOption::DomainList(names),
            Names::Other => DhcpOption::Other {
                code,
                data: b.to_vec(),
            },
        },
        opt::INFORMATION_REFRESH_TIME | opt::SOL_MAX_RT | opt::INF_MAX_RT => {
            fixed(4)?;
            let v = be32(b, 0).ok_or(bad)?;
            match code {
                opt::INFORMATION_REFRESH_TIME => DhcpOption::InformationRefreshTime(v),
                opt::SOL_MAX_RT => DhcpOption::SolMaxRt(v),
                _ => DhcpOption::InfMaxRt(v),
            }
        }
        _ => DhcpOption::Other {
            code,
            data: b.to_vec(),
        },
    })
}

/// Items that each follow a 2-byte length, as User Class and Vendor Class
/// carry them. `None` if the last one runs past the end.
fn parse_counted(b: &[u8]) -> Option<Vec<Vec<u8>>> {
    let mut out = Vec::new();
    let mut r = Reader::new(b);
    while !r.is_empty() {
        let Ok(body) = r.length_prefixed_u16_be() else {
            return None;
        };
        out.push(body.to_vec());
    }
    Some(out)
}

/// Whether `b` is a run of options, each a 2-byte code, a 2-byte length
/// and that many bytes, as vendor options are.
fn options_in_form(b: &[u8]) -> bool {
    let mut r = Reader::new(b);
    while !r.is_empty() {
        if r.tlv_u16_be().is_err() {
            return false;
        }
    }
    true
}

/// A domain name list in its wire form, read.
enum Names {
    /// Every label holds only the bytes [`label_byte`] allows.
    Hosts(Vec<String>),
    /// A label holds some other byte.
    Other,
}

/// Whether a domain name label may hold this byte. Names here are host
/// names: letters, digits, hyphens and underscores.
fn label_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'-' || c == b'_'
}

/// Domain names in DNS wire form, uncompressed, one after another, or
/// `None` if the bytes are not in that form.
fn parse_names(b: &[u8]) -> Option<Names> {
    let mut names = Vec::new();
    let mut hosts = true;
    let mut i = 0;
    while i < b.len() {
        let start = i;
        let mut name = String::new();
        loop {
            let len = usize::from(*b.get(i)?);
            i += 1;
            if len == 0 {
                break;
            }
            if len > MAX_LABEL {
                return None;
            }
            let label = b.get(i..i + len)?;
            if hosts && label.iter().all(|&c| label_byte(c)) {
                if !name.is_empty() {
                    name.push('.');
                }
                name.push_str(std::str::from_utf8(label).ok()?);
            } else {
                hosts = false;
            }
            i += len;
            if i - start > MAX_NAME {
                return None;
            }
        }
        if i - start > MAX_NAME {
            return None;
        }
        if hosts {
            names.push(name);
        }
    }
    Some(if hosts {
        Names::Hosts(names)
    } else {
        Names::Other
    })
}

/// A domain name in DNS wire form, or `None` if it cannot be one.
fn encode_name(name: &str) -> Option<Vec<u8>> {
    // A name of n bytes takes n + 2 bytes in wire form.
    let size = name.len().checked_add(2)?;
    if size > MAX_NAME + usize::from(name.is_empty()) {
        return None;
    }
    let mut out = Vec::with_capacity(size);
    if !name.is_empty() {
        for label in name.split('.') {
            if label.is_empty() || label.len() > MAX_LABEL || !label.bytes().all(label_byte) {
                return None;
            }
            out.push(label.len() as u8);
            out.extend_from_slice(label.as_bytes());
        }
    }
    out.push(0);
    if out.len() > MAX_NAME {
        None
    } else {
        Some(out)
    }
}

/// An option list at `depth`, in at most `budget` bytes. Options that are
/// malformed or do not fit are refused.
fn encode_options(options: &[DhcpOption], depth: usize, budget: usize) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    for o in options {
        let max = budget
            .checked_sub(out.len())?
            .checked_sub(4)?
            .min(usize::from(u16::MAX));
        let body = encode_body(o, depth, max)?;
        if body.len() > max {
            return None;
        }
        let code = o.code();
        // A last check, so nothing written fails to read.
        if parse_option(code, &body, depth).ok().as_ref() != Some(o) {
            return None;
        }
        out.extend_from_slice(&code.to_be_bytes());
        out.extend_from_slice(&(body.len() as u16).to_be_bytes());
        out.extend_from_slice(&body);
    }
    Some(out)
}

/// An option's body, or `None` if it is invalid or cannot fit in `max` bytes.
fn encode_body(o: &DhcpOption, depth: usize, max: usize) -> Option<Vec<u8>> {
    let nested = |options: &[DhcpOption], fixed: usize| {
        if depth < MAX_DEPTH {
            encode_options(options, depth + 1, max.checked_sub(fixed)?)
        } else {
            None
        }
    };
    let mut out = Vec::new();
    match o {
        DhcpOption::ClientId(d) | DhcpOption::ServerId(d) => {
            if !d.is_valid() {
                return None;
            }
            out.extend_from_slice(&d.0)
        }
        DhcpOption::IaNa(ia) => {
            out.extend_from_slice(&ia.iaid.to_be_bytes());
            out.extend_from_slice(&ia.t1.to_be_bytes());
            out.extend_from_slice(&ia.t2.to_be_bytes());
            out.extend_from_slice(&nested(&ia.options, 12)?);
        }
        DhcpOption::IaTa(ia) => {
            out.extend_from_slice(&ia.iaid.to_be_bytes());
            out.extend_from_slice(&nested(&ia.options, 4)?);
        }
        DhcpOption::IaAddr(a) => {
            out.extend_from_slice(&a.address.octets());
            out.extend_from_slice(&a.preferred.to_be_bytes());
            out.extend_from_slice(&a.valid.to_be_bytes());
            out.extend_from_slice(&nested(&a.options, 24)?);
        }
        DhcpOption::IaPd(ia) => {
            out.extend_from_slice(&ia.iaid.to_be_bytes());
            out.extend_from_slice(&ia.t1.to_be_bytes());
            out.extend_from_slice(&ia.t2.to_be_bytes());
            out.extend_from_slice(&nested(&ia.options, 12)?);
        }
        DhcpOption::IaPrefix(p) => {
            out.extend_from_slice(&p.preferred.to_be_bytes());
            out.extend_from_slice(&p.valid.to_be_bytes());
            out.push(p.prefix_len);
            out.extend_from_slice(&p.prefix.octets());
            out.extend_from_slice(&nested(&p.options, 25)?);
        }
        DhcpOption::Oro(codes) => {
            if codes.len() > max / 2 {
                return None;
            }
            for c in codes {
                out.extend_from_slice(&c.to_be_bytes());
            }
        }
        DhcpOption::Preference(p) => out.push(*p),
        DhcpOption::ElapsedTime(t) => out.extend_from_slice(&t.to_be_bytes()),
        DhcpOption::RelayMessage(b) | DhcpOption::InterfaceId(b) => push_fitting(&mut out, b, max)?,
        DhcpOption::Auth(a) => {
            out.extend_from_slice(&[a.protocol, a.algorithm, a.rdm]);
            out.extend_from_slice(&a.replay_detection.to_be_bytes());
            push_fitting(&mut out, &a.info, max)?;
        }
        DhcpOption::Unicast(a) => out.extend_from_slice(&a.octets()),
        DhcpOption::StatusCode(s) => {
            out.extend_from_slice(&s.code.to_be_bytes());
            push_fitting(&mut out, s.message.as_bytes(), max)?;
        }
        DhcpOption::RapidCommit | DhcpOption::ReconfigureAccept => {}
        DhcpOption::UserClass(items) => push_counted(&mut out, items, max)?,
        DhcpOption::VendorClass {
            enterprise,
            classes,
        } => {
            out.extend_from_slice(&enterprise.to_be_bytes());
            push_counted(&mut out, classes, max)?;
        }
        DhcpOption::VendorOpts { enterprise, data } => {
            out.extend_from_slice(&enterprise.to_be_bytes());
            push_fitting(&mut out, data, max)?;
        }
        DhcpOption::ReconfigureMessage(m) => out.push(*m),
        DhcpOption::DnsServers(addrs) => {
            if addrs.len() > max / 16 {
                return None;
            }
            for a in addrs {
                out.extend_from_slice(&a.octets());
            }
        }
        DhcpOption::DomainList(names) => {
            for name in names {
                push_fitting(&mut out, &encode_name(name)?, max)?;
            }
        }
        DhcpOption::InformationRefreshTime(v)
        | DhcpOption::SolMaxRt(v)
        | DhcpOption::InfMaxRt(v) => out.extend_from_slice(&v.to_be_bytes()),
        DhcpOption::Other { data, .. } => push_fitting(&mut out, data, max)?,
    }
    Some(out)
}

/// Appends `data` if the body stays within `max` bytes, and otherwise
/// returns `None`. Allocation refusal also returns `None`.
fn push_fitting(out: &mut Vec<u8>, data: &[u8], max: usize) -> Option<()> {
    append_bounded::<()>(data, 1, out, max).ok()
}

/// Appends counted items, refusing invalid lengths or a body over `max`.
fn push_counted(out: &mut Vec<u8>, items: &[Vec<u8>], max: usize) -> Option<()> {
    for item in items {
        let len = u16::try_from(item.len()).ok()?;
        push_fitting(out, &len.to_be_bytes(), max)?;
        push_fitting(out, item, max)?;
    }
    Some(())
}

fn addr(b: &[u8], i: usize) -> Ipv6Addr {
    let mut o = [0u8; 16];
    o.copy_from_slice(&b[i..i + 16]);
    Ipv6Addr::from(o)
}

