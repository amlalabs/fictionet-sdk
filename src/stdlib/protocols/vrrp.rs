//! VRRP: reading and writing virtual router advertisements, with no I/O.
//!
//! Advertisement readers and writers handle complete values, with `Vec<u8>` as
//! the byte representation. There is no protocol stream decoder, master/backup state
//! machine, election timer, router server layer, or live transport.
//!
//! VRRP (the Virtual Router Redundancy Protocol, IP protocol 112) lets
//! several routers on a link share one gateway address. The routers form a
//! virtual router, named by a number from 1 to 255 (the VRID). The one with
//! the highest priority is the master: it answers for the shared addresses
//! and sends an advertisement every interval. The others are backups. Each
//! backup runs a timer, Master_Down_Timer, that each advertisement it heeds
//! restarts. When the timer runs out, the backup takes over. A backup set to
//! preempt ignores advertisements of a lower priority than its own, so its
//! timer runs out and it takes over. A master that shuts down sends one last
//! advertisement with priority 0, which cuts the backups' timers short.
//!
//! VRRP has two versions in use. Version 2 (RFC 3768) is for IPv4 only. It
//! gives the interval in seconds and carries an authentication type and 8
//! bytes of authentication data. Version 3 (RFC 9568, which replaced RFC
//! 5798) works over IPv4 and IPv6. It gives the interval in centiseconds and
//! has no authentication. Over IPv6 its checksum also covers the IPv6
//! pseudo-header, so the source and destination addresses must be known to
//! read or write one. Over IPv4 the checksum covers the message alone, as in
//! version 2. Many routers built to RFC 5798 add an IPv4 pseudo-header
//! instead: see [`checksum_rfc5798`].
//!
//! Nothing here reads a socket. A world that plays a router hands each
//! VRRP payload (the bytes after the IP header) to [`Advertisement::parse`]
//! with the packet's [`Endpoints`], looks at the [`Advertisement`], and
//! prepares the bytes with [`Advertisement::frame`].
//! Use protocol [`PROTOCOL`] and a TTL or hop limit of [`HOP_LIMIT`], to the
//! address [`Advertisement::destination`] gives. For pieces of one payload,
//! use [`codec::Collect::bytes`](fictionet::stdlib::codec::Collect::bytes) in a stream
//! and a limit of [`MAX_MESSAGE`]. Map through [`Advertisement::parse`]
//! and call `end` at the IP boundary. Which virtual routers exist, their
//! priorities, and the timers that decide when a backup takes over are
//! up to world code.
//!
//! Every reader checks the version, type, VRID, address count, length and
//! checksum, because the agent can send any bytes it likes. A version 2
//! advertisement must have a known authentication type (see [`auth`]). Over
//! IPv6, the source and the first address must be link-local. The payload
//! must be exactly as long as its address count says. The reserved bits of
//! a version 3 advertisement are ignored when read and written as zero.
//! Writers check the same rules as readers, so bytes they return always
//! read back.
//!
//! ```
//! use fictionet::stdlib::network::ip::Endpoints;
//! use std::net::{IpAddr, Ipv4Addr};
//! use fictionet::stdlib::protocols::vrrp::{
//!     Addresses, Advertisement, AdvertisementV3, GROUP_V4, PRIORITY_STOP,
//! };
//!
//! /// What a backup router does with its Master_Down_Timer when it hears
//! /// an advertisement (RFC 9568 section 6.4.2). It takes over only when
//! /// that timer runs out, which the world's clock reports.
//! #[derive(Debug, PartialEq)]
//! enum Timer {
//!     /// Leave the timer running: the advertisement is not heeded.
//!     Keep,
//!     /// Restart it at Master_Down_Interval, from the advertised interval.
//!     Restart,
//!     /// Set it to Skew_Time: the master has stopped.
//!     Skew,
//! }
//!
//! /// The timer change for a backup with priority `mine` on virtual router
//! /// `vrid`, which preempts lower priorities if `preempt` is set.
//! fn on_advertisement(vrid: u8, mine: u8, preempt: bool, ad: &Advertisement) -> Timer {
//!     if ad.vrid() != vrid {
//!         Timer::Keep
//!     } else if ad.priority() == PRIORITY_STOP {
//!         Timer::Skew
//!     } else if !preempt || ad.priority() >= mine {
//!         Timer::Restart
//!     } else {
//!         Timer::Keep
//!     }
//! }
//!
//! // The master, 192.168.1.2, advertises 192.168.1.1 for virtual router 1
//! // at priority 100, once a second (100 centiseconds).
//! let master = Endpoints::V4 { source: Ipv4Addr::new(192, 168, 1, 2), destination: GROUP_V4 };
//! let bytes = [0x31, 1, 100, 1, 0, 100, 0xa8, 0xef, 192, 168, 1, 1];
//! let ad = Advertisement::parse(&bytes, &master).unwrap();
//! assert_eq!(
//!     ad,
//!     Advertisement::V3(AdvertisementV3 {
//!         vrid: 1,
//!         priority: 100,
//!         interval: 100,
//!         addresses: Addresses::V4(vec![Ipv4Addr::new(192, 168, 1, 1)]),
//!     })
//! );
//! assert_eq!(ad.destination(), IpAddr::V4(GROUP_V4));
//! assert_eq!(on_advertisement(1, 90, true, &ad), Timer::Restart);
//! assert_eq!(on_advertisement(1, 110, true, &ad), Timer::Keep);
//! assert_eq!(on_advertisement(1, 110, false, &ad), Timer::Restart);
//! assert_eq!(on_advertisement(2, 90, true, &ad), Timer::Keep);
//! // Written back, the advertisement is the same bytes.
//! assert_eq!(ad.frame(&master).unwrap(), bytes);
//! ```

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

/// The IP protocol number of VRRP.
pub const PROTOCOL: u8 = 112;
/// The TTL (IPv4) or hop limit (IPv6) every advertisement is sent with. A
/// receiver drops an advertisement that arrives with any other, since it
/// came from off the link.
pub const HOP_LIMIT: u8 = 255;
/// The IPv4 multicast group advertisements are sent to.
pub const GROUP_V4: Ipv4Addr = Ipv4Addr::new(224, 0, 0, 18);
/// The IPv6 multicast group advertisements are sent to.
pub const GROUP_V6: Ipv6Addr = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 0x12);
/// The length of the fixed header, before the addresses.
pub const HEADER_LEN: usize = 8;
/// The length of the authentication data at the end of a version 2
/// advertisement.
pub const AUTH_DATA_LEN: usize = 8;
/// The most addresses one advertisement can carry: its count is one byte.
pub const MAX_ADDRESSES: usize = 255;
/// The longest advertisement: version 3 with [`MAX_ADDRESSES`] IPv6
/// addresses.
pub const MAX_MESSAGE: usize = HEADER_LEN + MAX_ADDRESSES * 16;
/// The largest version 3 interval, in centiseconds: the field is 12 bits.
pub const MAX_INTERVAL_V3: u16 = 0x0fff;
/// The only message type VRRP defines: an advertisement.
pub const TYPE_ADVERTISEMENT: u8 = 1;
/// The priority of the router that owns the virtual router's addresses.
pub const PRIORITY_OWNER: u8 = 255;
/// The priority a master sends when it stops being master.
pub const PRIORITY_STOP: u8 = 0;
/// The priority a backup router has unless set otherwise.
pub const PRIORITY_DEFAULT: u8 = 100;

/// Version 2 authentication types. These three are the only ones VRRP has
/// defined. Readers and writers reject any other, since no router can be
/// set up to use it (RFC 3768 section 7.1).
pub mod auth {
    /// No authentication. The authentication data is zero.
    pub const NONE: u8 = 0;
    /// A plain-text password in the authentication data (RFC 2338). RFC
    /// 3768 removed it and reserves the value.
    pub const SIMPLE_TEXT: u8 = 1;
    /// The IP Authentication Header (RFC 2338). RFC 3768 removed it and
    /// reserves the value.
    pub const IP_AH: u8 = 2;
}

use fictionet::stdlib::network::ip::{self, Endpoints};

/// A version 2 advertisement (RFC 3768). It is always carried over IPv4.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AdvertisementV2 {
    /// The virtual router: 1 to 255.
    pub vrid: u8,
    /// The sender's priority. See [`PRIORITY_OWNER`], [`PRIORITY_STOP`]
    /// and [`PRIORITY_DEFAULT`].
    pub priority: u8,
    /// The authentication type: one of the values in [`auth`]. A receiver
    /// drops an advertisement whose type differs from its own.
    pub auth_type: u8,
    /// How often the master advertises, in seconds.
    pub interval: u8,
    /// The virtual router's addresses: 1 to [`MAX_ADDRESSES`] of them.
    pub addresses: Vec<Ipv4Addr>,
    /// The authentication data. RFC 3768 sends zeros and ignores what
    /// comes, and RFC 2338 put a plain-text password here.
    pub auth_data: [u8; AUTH_DATA_LEN],
}

/// The addresses of a version 3 advertisement: all IPv4 or all IPv6, the
/// same family as the packet that carries it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Addresses {
    /// IPv4 addresses.
    V4(Vec<Ipv4Addr>),
    /// IPv6 addresses. The first is the virtual router's link-local
    /// address (in fe80::/10), and readers and writers check that it is.
    V6(Vec<Ipv6Addr>),
}

/// The addresses of an advertisement as [`IpAddr`] values, borrowed one at
/// a time, from [`Addresses::iter`] or [`Advertisement::addresses`].
#[derive(Clone, Debug)]
pub enum IpAddrs<'a> {
    /// IPv4 addresses.
    V4(std::slice::Iter<'a, Ipv4Addr>),
    /// IPv6 addresses.
    V6(std::slice::Iter<'a, Ipv6Addr>),
}

impl Iterator for IpAddrs<'_> {
    type Item = IpAddr;

    fn next(&mut self) -> Option<IpAddr> {
        match self {
            IpAddrs::V4(i) => i.next().map(|x| IpAddr::V4(*x)),
            IpAddrs::V6(i) => i.next().map(|x| IpAddr::V6(*x)),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            IpAddrs::V4(i) => i.size_hint(),
            IpAddrs::V6(i) => i.size_hint(),
        }
    }
}

impl ExactSizeIterator for IpAddrs<'_> {}

/// Whether `a` is a unicast link-local IPv6 address: in fe80::/10.
fn is_link_local(a: &Ipv6Addr) -> bool {
    a.segments()[0] & 0xffc0 == 0xfe80
}

impl Addresses {
    /// How many addresses there are.
    pub fn len(&self) -> usize {
        match self {
            Addresses::V4(a) => a.len(),
            Addresses::V6(a) => a.len(),
        }
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The addresses, as [`IpAddr`] values. It borrows them and allocates
    /// nothing.
    pub fn iter(&self) -> IpAddrs<'_> {
        match self {
            Addresses::V4(a) => IpAddrs::V4(a.iter()),
            Addresses::V6(a) => IpAddrs::V6(a.iter()),
        }
    }
}

/// A version 3 advertisement (RFC 5798), over IPv4 or IPv6.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AdvertisementV3 {
    /// The virtual router: 1 to 255.
    pub vrid: u8,
    /// The sender's priority. See [`PRIORITY_OWNER`], [`PRIORITY_STOP`]
    /// and [`PRIORITY_DEFAULT`].
    pub priority: u8,
    /// How often the master advertises, in centiseconds, up to
    /// [`MAX_INTERVAL_V3`].
    pub interval: u16,
    /// The virtual router's addresses: 1 to [`MAX_ADDRESSES`] of them.
    pub addresses: Addresses,
}

/// One VRRP advertisement, version 2 or 3.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Advertisement {
    /// Version 2, IPv4 only, with authentication fields.
    V2(AdvertisementV2),
    /// Version 3, IPv4 or IPv6.
    V3(AdvertisementV3),
}

/// Why bytes are not a VRRP advertisement, or an advertisement cannot be
/// written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The payload exceeds [`MAX_MESSAGE`].
    TooLong,
    /// The bytes end before the advertisement does.
    Truncated,
    /// The bytes go on past the end the address count gives.
    Trailing {
        /// Number of bytes after the VRRP advertisement.
        remaining: usize,
    },
    /// The version was not 2 or 3.
    Version(u8),
    /// The type was not [`TYPE_ADVERTISEMENT`].
    Type(u8),
    /// The VRID was 0. Virtual routers are numbered from 1.
    Vrid,
    /// An advertisement had no addresses. Both versions ask for at least
    /// one.
    NoAddresses,
    /// A version 2 advertisement had an authentication type other than
    /// those in [`auth`].
    AuthType(u8),
    /// A version 3 advertisement over IPv6 came from a source that is not
    /// link-local, or its first address was not link-local.
    LinkLocal,
    /// An advertisement to be written had more than [`MAX_ADDRESSES`].
    TooManyAddresses(usize),
    /// A version 3 interval to be written was above [`MAX_INTERVAL_V3`].
    Interval(u16),
    /// A version 2 advertisement came over IPv6, or an advertisement to be
    /// written had addresses of a different family than its packet.
    Family,
    /// The checksum was wrong.
    Checksum,
}

impl From<AdvertisementV2> for Advertisement {
    fn from(a: AdvertisementV2) -> Advertisement {
        Advertisement::V2(a)
    }
}

impl From<AdvertisementV3> for Advertisement {
    fn from(a: AdvertisementV3) -> Advertisement {
        Advertisement::V3(a)
    }
}

fictionet::error_display!(Error, f, {
    Error::TooLong => write!(f, "VRRP payload exceeds {MAX_MESSAGE} bytes"),
    Error::Truncated => write!(f, "the advertisement is cut short"),
    Error::Trailing { remaining } => {
        write!(f, "{remaining} bytes after the VRRP advertisement")
    }
    Error::Version(v) => write!(f, "version {v}, not 2 or 3"),
    Error::Type(t) => write!(f, "type {t}, not 1 (advertisement)"),
    Error::Vrid => write!(f, "VRID 0, outside 1..=255"),
    Error::NoAddresses => write!(f, "an advertisement with no addresses"),
    Error::AuthType(t) => write!(f, "authentication type {t}, not 0, 1 or 2"),
    Error::LinkLocal => write!(f, "an IPv6 source or first address that is not link-local"),
    Error::TooManyAddresses(n) => write!(f, "{n} addresses, more than {MAX_ADDRESSES}"),
    Error::Interval(i) => write!(f, "interval {i}, above {MAX_INTERVAL_V3}"),
    Error::Family => write!(
        f,
        "the addresses and the IP packet are of different families"
    ),
    Error::Checksum => write!(f, "the checksum is wrong"),
});

/// The checksum the advertisement in `b` should carry (RFC 9568 section
/// 5.2.8), worked out with its checksum field (bytes 6 and 7) taken as
/// zero. A version 3 advertisement (a first byte whose high four bits are
/// 3) over IPv6 includes the pseudo-header of RFC 8200 section 8.1, with
/// next header [`PROTOCOL`]. Over IPv4, and for any other version, the sum
/// covers the message alone. Writers always use this checksum. It returns
/// `None` if `b` is shorter than [`HEADER_LEN`] or longer than
/// [`MAX_MESSAGE`].
pub fn checksum(b: &[u8], endpoints: &Endpoints) -> Option<u16> {
    sum_with(b, endpoints, false)
}

/// The checksum many routers built to RFC 5798 put on a version 3
/// advertisement over IPv4: the sum also covers an IPv4 pseudo-header
/// (source, destination, a zero byte, [`PROTOCOL`] and a 16-bit length).
/// Keepalived does this unless set to `v3_checksum_as_v2`. RFC 9568 left
/// the pseudo-header out. For anything other than version 3 over IPv4 it
/// is the same as [`checksum`].
///
/// [`Advertisement::parse`] takes either checksum on a version 3
/// advertisement over IPv4. To send to a router that wants this one,
/// prepare the bytes with [`Advertisement::frame`] and put this checksum
/// in bytes 6 and 7.
pub fn checksum_rfc5798(b: &[u8], endpoints: &Endpoints) -> Option<u16> {
    sum_with(b, endpoints, true)
}

fn sum_with(b: &[u8], endpoints: &Endpoints, v4_pseudo_header: bool) -> Option<u16> {
    if b.len() < HEADER_LEN || b.len() > MAX_MESSAGE {
        return None;
    }
    let mut sum = ip::sum(0, &b[..6]);
    sum = ip::sum(sum, &b[HEADER_LEN..]);
    if b[0] >> 4 == 3 && (v4_pseudo_header || matches!(endpoints, Endpoints::V6 { .. })) {
        sum = ip::pseudo_header_sum(sum, endpoints, PROTOCOL, b.len());
    }
    Some(ip::fold(sum))
}

/// Whether the checksum field `got` matches `want`. In ones' complement
/// 0xffff and 0x0000 are both zero, so a sum of the whole message passes
/// with either.
fn checksum_matches(got: u16, want: Option<u16>) -> bool {
    match want {
        Some(w) => got == w || (w == 0 && got == 0xffff),
        None => false,
    }
}

/// Checks a complete header and returns the advertisement's full length.
/// Refuses missing fields and invalid version, type, address family,
/// source, VRID, count, or authentication type.
fn check_header(b: &[u8], endpoints: &Endpoints) -> Result<usize, Error> {
    let Some(&first) = b.first() else {
        return Err(Error::Truncated);
    };
    let version = first >> 4;
    if version != 2 && version != 3 {
        return Err(Error::Version(version));
    }
    if first & 0x0f != TYPE_ADVERTISEMENT {
        return Err(Error::Type(first & 0x0f));
    }
    match endpoints {
        Endpoints::V6 { .. } if version == 2 => return Err(Error::Family),
        Endpoints::V6 { source, .. } if !is_link_local(source) => return Err(Error::LinkLocal),
        _ => {}
    }
    if b.len() < HEADER_LEN {
        // Keep field errors ahead of truncation when those fields arrived.
        return Err(match b {
            [_, 0, ..] => Error::Vrid,
            [_, _, _, 0, ..] => Error::NoAddresses,
            [_, _, _, _, t, ..] if version == 2 && *t > auth::IP_AH => Error::AuthType(*t),
            _ => Error::Truncated,
        });
    }
    if b[1] == 0 {
        return Err(Error::Vrid);
    }
    let count = b[3];
    if count == 0 {
        return Err(Error::NoAddresses);
    }
    if version == 2 && b[4] > auth::IP_AH {
        return Err(Error::AuthType(b[4]));
    }
    // At most 8 + 255 * 16, so this cannot overflow.
    let auth = if version == 2 { AUTH_DATA_LEN } else { 0 };
    Ok(HEADER_LEN + usize::from(count) * endpoints.address_len() + auth)
}

impl Advertisement {
    /// Reads the advertisement in `b`, the whole VRRP payload of one IP
    /// packet, sent from and to `endpoints`. The checksum must be right,
    /// and `b` must end where the address count says. A version 3
    /// advertisement over IPv4 may carry either [`checksum`] or
    /// [`checksum_rfc5798`]. A checksum of 0xffff is taken where 0x0000 is
    /// due, since the two are equal in ones' complement.
    pub fn parse(b: &[u8], endpoints: &Endpoints) -> Result<Advertisement, Error> {
        let len = check_header(b, endpoints)?;
        if b.len() < len {
            return Err(Error::Truncated);
        }
        if b.len() > len {
            return Err(Error::Trailing {
                remaining: b.len() - len,
            });
        }
        let got = u16::from_be_bytes([b[6], b[7]]);
        if !checksum_matches(got, checksum(b, endpoints))
            && !checksum_matches(got, checksum_rfc5798(b, endpoints))
        {
            return Err(Error::Checksum);
        }
        let (vrid, priority, count) = (b[1], b[2], usize::from(b[3]));
        let body = &b[HEADER_LEN..];
        if b[0] >> 4 == 2 {
            let (addrs, auth_data) = body.split_at(count * 4);
            let mut data = [0u8; AUTH_DATA_LEN];
            data.copy_from_slice(auth_data);
            return Ok(Advertisement::V2(AdvertisementV2 {
                vrid,
                priority,
                auth_type: b[4],
                interval: b[5],
                addresses: v4_addresses(addrs),
                auth_data: data,
            }));
        }
        let interval = u16::from_be_bytes([b[4] & 0x0f, b[5]]);
        let addresses = match endpoints {
            Endpoints::V4 { .. } => Addresses::V4(v4_addresses(body)),
            Endpoints::V6 { .. } => {
                let v6: Vec<Ipv6Addr> = body
                    .as_chunks::<16>()
                    .0
                    .iter()
                    .map(|c| {
                        let mut o = [0u8; 16];
                        o.copy_from_slice(c);
                        Ipv6Addr::from(o)
                    })
                    .collect();
                // RFC 9568 section 5.2.9: the first address MUST be the
                // virtual router's link-local address.
                if !v6.first().is_some_and(is_link_local) {
                    return Err(Error::LinkLocal);
                }
                Addresses::V6(v6)
            }
        };
        Ok(Advertisement::V3(AdvertisementV3 {
            vrid,
            priority,
            interval,
            addresses,
        }))
    }

    /// The VRRP version: 2 or 3.
    pub fn version(&self) -> u8 {
        match self {
            Advertisement::V2(_) => 2,
            Advertisement::V3(_) => 3,
        }
    }

    /// The virtual router the advertisement is for.
    pub fn vrid(&self) -> u8 {
        match self {
            Advertisement::V2(a) => a.vrid,
            Advertisement::V3(a) => a.vrid,
        }
    }

    /// The sender's priority.
    pub fn priority(&self) -> u8 {
        match self {
            Advertisement::V2(a) => a.priority,
            Advertisement::V3(a) => a.priority,
        }
    }

    /// The interval in centiseconds, for either version. A version 2
    /// interval is in seconds, so it is multiplied by 100.
    pub fn interval_centiseconds(&self) -> u32 {
        match self {
            Advertisement::V2(a) => u32::from(a.interval) * 100,
            Advertisement::V3(a) => u32::from(a.interval),
        }
    }

    /// How many addresses the advertisement carries.
    pub fn address_count(&self) -> usize {
        match self {
            Advertisement::V2(a) => a.addresses.len(),
            Advertisement::V3(a) => a.addresses.len(),
        }
    }

    /// The virtual router's addresses, as [`IpAddr`] values. It borrows
    /// them and allocates nothing.
    pub fn addresses(&self) -> IpAddrs<'_> {
        match self {
            Advertisement::V2(a) => IpAddrs::V4(a.addresses.iter()),
            Advertisement::V3(a) => a.addresses.iter(),
        }
    }

    /// Where the advertisement is sent: [`GROUP_V6`] for a version 3
    /// advertisement of IPv6 addresses, and [`GROUP_V4`] otherwise.
    pub fn destination(&self) -> IpAddr {
        match self {
            Advertisement::V3(AdvertisementV3 {
                addresses: Addresses::V6(_),
                ..
            }) => IpAddr::V6(GROUP_V6),
            _ => IpAddr::V4(GROUP_V4),
        }
    }

    /// The size of the frame prepared for `endpoints`, or why its fields
    /// cannot be encoded. See [`Advertisement::frame`].
    pub fn encoded_len(&self, endpoints: &Endpoints) -> Result<usize, Error> {
        let (vrid, count, auth) = match self {
            Advertisement::V2(a) => {
                if matches!(endpoints, Endpoints::V6 { .. }) {
                    return Err(Error::Family);
                }
                if a.auth_type > auth::IP_AH {
                    return Err(Error::AuthType(a.auth_type));
                }
                (a.vrid, a.addresses.len(), AUTH_DATA_LEN)
            }
            Advertisement::V3(a) => {
                let family_ok = matches!(
                    (&a.addresses, endpoints),
                    (Addresses::V4(_), Endpoints::V4 { .. })
                        | (Addresses::V6(_), Endpoints::V6 { .. })
                );
                if !family_ok {
                    return Err(Error::Family);
                }
                if a.interval > MAX_INTERVAL_V3 {
                    return Err(Error::Interval(a.interval));
                }
                if let (Addresses::V6(v6), Endpoints::V6 { source, .. }) = (&a.addresses, endpoints)
                    && v6
                        .first()
                        .is_some_and(|first| !is_link_local(first) || !is_link_local(source))
                {
                    return Err(Error::LinkLocal);
                }
                (a.vrid, a.addresses.len(), 0)
            }
        };
        if vrid == 0 {
            return Err(Error::Vrid);
        }
        if count == 0 {
            return Err(Error::NoAddresses);
        }
        if count > MAX_ADDRESSES {
            return Err(Error::TooManyAddresses(count));
        }
        Ok(HEADER_LEN + count * endpoints.address_len() + auth)
    }

    /// Prepares an advertisement frame, to go from and to `endpoints`, with the
    /// checksum filled in (see [`checksum`]). It fails if the VRID is 0,
    /// there are no addresses or more than [`MAX_ADDRESSES`], a version 2
    /// authentication type is not in [`auth`], a version 3 interval is
    /// above [`MAX_INTERVAL_V3`], the addresses are not of the packet's
    /// family, or over IPv6 the source or first address is not link-local.
    /// Nothing is allocated before those checks pass.
    pub fn frame(&self, endpoints: &Endpoints) -> Result<Vec<u8>, Error> {
        let len = self.encoded_len(endpoints)?;
        let mut out = Vec::with_capacity(len);
        match self {
            Advertisement::V2(a) => {
                out.extend_from_slice(&[
                    0x20 | TYPE_ADVERTISEMENT,
                    a.vrid,
                    a.priority,
                    a.addresses.len() as u8,
                ]);
                out.extend_from_slice(&[a.auth_type, a.interval, 0, 0]);
                for x in &a.addresses {
                    out.extend_from_slice(&x.octets());
                }
                out.extend_from_slice(&a.auth_data);
            }
            Advertisement::V3(a) => {
                out.extend_from_slice(&[
                    0x30 | TYPE_ADVERTISEMENT,
                    a.vrid,
                    a.priority,
                    a.addresses.len() as u8,
                ]);
                out.extend_from_slice(&a.interval.to_be_bytes());
                out.extend_from_slice(&[0, 0]);
                match &a.addresses {
                    Addresses::V4(v) => v.iter().for_each(|x| out.extend_from_slice(&x.octets())),
                    Addresses::V6(v) => v.iter().for_each(|x| out.extend_from_slice(&x.octets())),
                }
            }
        }
        // The length was checked above, so the checksum is always there.
        let c = checksum(&out, endpoints).unwrap_or(0);
        out[6..8].copy_from_slice(&c.to_be_bytes());
        Ok(out)
    }
}

fn v4_addresses(b: &[u8]) -> Vec<Ipv4Addr> {
    b.as_chunks::<4>()
        .0
        .iter()
        .map(|c| Ipv4Addr::new(c[0], c[1], c[2], c[3]))
        .collect()
}

