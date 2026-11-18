//! IPv4, IPv6, and TCP packet parsing and construction.
//!
//! `Packet` types read and write fields in byte slices. `Repr` types validate
//! headers and emit them. Check packet lengths before reading fields; use
//! unchecked packet wrappers on output buffers before emitting headers.

mod field {
    pub(super) type Field = core::ops::Range<usize>;
}
mod ip;
mod ipv4;
mod ipv6;
mod tcp;

use core::fmt;

pub(crate) use self::ip::Protocol as IpProtocol;
pub use self::ip::Repr as IpRepr;
pub use self::ip::{
    Address as IpAddress, Endpoint as IpEndpoint, ListenEndpoint as IpListenEndpoint,
};
pub(crate) use self::ipv4::AddressExt as Ipv4AddressExt;
pub(crate) use self::ipv4::OptionBytes as Ipv4OptionBytes;
pub(crate) use self::ipv4::{
    Address as Ipv4Address, HEADER_LEN as IPV4_HEADER_LEN, Repr as Ipv4Repr,
};
pub use self::ipv4::{
    Ipv4Option, Ipv4Options, Ipv4OptionsError, Ipv4Timestamp, Packet as Ipv4Packet,
    encode_ipv4_options,
};
pub(crate) use self::ipv6::AddressExt as Ipv6AddressExt;
pub(crate) use self::ipv6::{
    Address as Ipv6Address, HEADER_LEN as IPV6_HEADER_LEN, Packet as Ipv6Packet, Repr as Ipv6Repr,
};
pub use self::tcp::{
    OPTIONS_MAX_LEN as TCP_OPTIONS_MAX_LEN, OptionLayout, OptionOrder, Packet as TcpPacket,
    Repr as TcpRepr, SeqNumber as TcpSeqNumber, Sum as TcpSum, TcpOption, TcpOptions,
    TcpTimestampGenerator,
};

pub(crate) use self::tcp::{Control as TcpControl, HEADER_LEN as TCP_HEADER_LEN, TcpTimestampRepr};

/// Parsing a packet failed.
///
/// Either it is malformed, or it is not supported by smoltcp.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Error;

impl core::error::Error for Error {}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "wire::Error")
    }
}

/// The result of parsing a packet, which fails with [`Error`].
pub type Result<T> = core::result::Result<T, Error>;
