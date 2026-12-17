//! `fnet_err_t`: the one error code every call returns, and its message.

use core::ffi::{CStr, c_char};

use fictionet_net::Error;

/// Why a call was refused, as `fnet_err_t`: zero is success, every
/// refusal is negative. The first group is Rust's [`Error`], variant for
/// variant; the last five are the C boundary's own.
#[repr(i32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// `FNET_OK`.
    Ok = 0,
    /// `FNET_ERR_FULL`: every row (or handle record) able to take a socket
    /// holds one.
    Full = -1,
    /// `FNET_ERR_INVALID_HANDLE`: the handle names no live socket of this
    /// network: it was closed, cleared, or is another network's.
    InvalidHandle = -2,
    /// `FNET_ERR_INVALID_STATE`: the socket's state does not take the call.
    InvalidState = -3,
    /// `FNET_ERR_UNADDRESSABLE`: an address or port is unspecified or
    /// unreachable.
    Unaddressable = -4,
    /// `FNET_ERR_WOULD_BLOCK`: nothing to do now: no data, no room, no
    /// connection to accept.
    WouldBlock = -5,
    /// `FNET_ERR_FINISHED`: the peer closed and every octet was read.
    Finished = -6,
    /// `FNET_ERR_INVALID_COUNT`: a count past the room or data given.
    InvalidCount = -7,
    /// `FNET_ERR_TRUNCATED`: the datagram was longer than the buffer and
    /// remains queued.
    Truncated = -8,
    /// `FNET_ERR_TOO_LARGE`: the datagram is longer than the interface
    /// sends.
    TooLarge = -9,
    /// `FNET_ERR_INVALID_OPTION`: a setting out of range.
    InvalidOption = -10,
    /// `FNET_ERR_PORT_SHARED`: another socket holds the port.
    PortShared = -11,
    /// `FNET_ERR_NOT_BOUND`: the socket is not bound.
    NotBound = -12,
    /// `FNET_ERR_NOT_ANY_IPV4`: the socket is bound to an address.
    NotAnyIpv4 = -13,
    /// `FNET_ERR_NOT_ACQUIRING`: this network's UDP sockets may not
    /// acquire an address.
    NotAcquiring = -14,
    /// `FNET_ERR_LAYOUT`: the limits have no layout.
    Layout = -15,
    /// `FNET_ERR_DEVICE`: the stack refused the device.
    Device = -16,
    /// `FNET_ERR_HARDWARE_ADDRESS`: the hardware address was refused.
    HardwareAddress = -17,
    /// `FNET_ERR_ADDRESS`: an address a host may not hold.
    Address = -18,
    /// `FNET_ERR_ROUTE_TABLE_FULL`: the route table is full.
    RouteTableFull = -19,
    /// `FNET_ERR_PREFIX_TOO_LONG`: a prefix longer than its addresses.
    PrefixTooLong = -20,
    /// `FNET_ERR_NO_UDP_PORTS`: UDP sockets and no UDP port source.
    NoUdpPorts = -21,
    /// `FNET_ERR_INVALID_ID`: the identity given is not below 2^31.
    InvalidId = -22,
    /// `FNET_ERR_ID_REQUIRED`: no identity given, and none can be drawn.
    IdRequired = -23,
    /// `FNET_ERR_IDS_EXHAUSTED`: every identity was drawn.
    IdsExhausted = -24,
    /// `FNET_ERR_MEMORY`: the memory given is shorter than `fnet_layout`
    /// said.
    Memory = -25,
    /// `FNET_ERR_NULL`: a pointer the call needs is null.
    Null = -26,
    /// `FNET_ERR_ARGUMENT`: an argument out of range: an unknown family,
    /// medium or congestion control, a missing callback, or a pointer that
    /// is not a live network.
    Argument = -27,
    /// `FNET_ERR_BUSY`: a buffer is out (`fnet_*_reserve`,
    /// `fnet_*_fill_buf`) and this is not the call that gives it back, or
    /// the network is inside `fnet_poll`.
    Busy = -28,
    /// `FNET_ERR_OTHER`: a refusal this binding does not name.
    Other = -29,
}

impl Code {
    /// The code's sentence.
    #[must_use]
    pub const fn message(self) -> &'static CStr {
        match self {
            Self::Ok => c"success",
            Self::Full => c"no free socket row",
            Self::InvalidHandle => c"the handle names no live socket of this network",
            Self::InvalidState => c"the socket's state does not take the call",
            Self::Unaddressable => c"an address or port is unspecified or unreachable",
            Self::WouldBlock => c"nothing to do now: no data, or no room",
            Self::Finished => c"the peer closed and every octet was read",
            Self::InvalidCount => c"a count past the room or data given",
            Self::Truncated => c"the datagram was longer than the buffer",
            Self::TooLarge => c"the datagram is longer than the interface sends",
            Self::InvalidOption => c"a setting out of range",
            Self::PortShared => c"another socket holds the port",
            Self::NotBound => c"the socket is not bound",
            Self::NotAnyIpv4 => c"the socket is bound to an address or a remote",
            Self::NotAcquiring => c"this network's UDP sockets may not acquire an address",
            Self::Layout => c"the limits have no layout",
            Self::Device => c"the stack refused the device",
            Self::HardwareAddress => c"hardware address refused",
            Self::Address => c"an address a host may not hold",
            Self::RouteTableFull => c"the route table is full",
            Self::PrefixTooLong => c"a prefix longer than its addresses",
            Self::NoUdpPorts => c"no UDP port source for the UDP sockets",
            Self::InvalidId => c"the identity given is not below 2^31",
            Self::IdRequired => c"no identity given, and none can be drawn here",
            Self::IdsExhausted => c"every identity was drawn",
            Self::Memory => c"the memory is shorter than fnet_layout said",
            Self::Null => c"a pointer the call needs is null",
            Self::Argument => c"an argument out of range",
            Self::Busy => c"a buffer is out, or the network is polling",
            Self::Other => c"refused",
        }
    }

    /// Every code, for the message lookup.
    const ALL: [Self; 30] = [
        Self::Ok,
        Self::Full,
        Self::InvalidHandle,
        Self::InvalidState,
        Self::Unaddressable,
        Self::WouldBlock,
        Self::Finished,
        Self::InvalidCount,
        Self::Truncated,
        Self::TooLarge,
        Self::InvalidOption,
        Self::PortShared,
        Self::NotBound,
        Self::NotAnyIpv4,
        Self::NotAcquiring,
        Self::Layout,
        Self::Device,
        Self::HardwareAddress,
        Self::Address,
        Self::RouteTableFull,
        Self::PrefixTooLong,
        Self::NoUdpPorts,
        Self::InvalidId,
        Self::IdRequired,
        Self::IdsExhausted,
        Self::Memory,
        Self::Null,
        Self::Argument,
        Self::Busy,
        Self::Other,
    ];
}

impl From<Error> for Code {
    #[cold]
    fn from(e: Error) -> Self {
        match e {
            Error::Full => Self::Full,
            Error::InvalidHandle => Self::InvalidHandle,
            Error::InvalidState => Self::InvalidState,
            Error::Unaddressable => Self::Unaddressable,
            Error::WouldBlock => Self::WouldBlock,
            Error::Finished => Self::Finished,
            Error::InvalidCount => Self::InvalidCount,
            Error::Truncated => Self::Truncated,
            Error::TooLarge => Self::TooLarge,
            Error::InvalidOption => Self::InvalidOption,
            Error::PortShared => Self::PortShared,
            Error::NotBound => Self::NotBound,
            Error::NotAnyIpv4 => Self::NotAnyIpv4,
            Error::NotAcquiring => Self::NotAcquiring,
            Error::Layout(_) => Self::Layout,
            Error::TooSmall(_) | Error::ArenasRefused => Self::Memory,
            Error::Device => Self::Device,
            Error::HardwareAddress => Self::HardwareAddress,
            Error::Address => Self::Address,
            Error::RouteTableFull => Self::RouteTableFull,
            Error::PrefixTooLong => Self::PrefixTooLong,
            Error::NoUdpPorts => Self::NoUdpPorts,
            Error::InvalidId => Self::InvalidId,
            Error::IdRequired => Self::IdRequired,
            Error::IdsExhausted => Self::IdsExhausted,
            _ => Self::Other,
        }
    }
}

impl<S> From<fictionet_net::SocketError<S>> for Code {
    #[cold]
    fn from(e: fictionet_net::SocketError<S>) -> Self {
        e.error().into()
    }
}

/// A call's result as the code C reads.
pub const fn code(result: Result<(), Code>) -> i32 {
    match result {
        Ok(()) => Code::Ok as i32,
        Err(c) => c as i32,
    }
}

/// The sentence for `code`, a NUL-terminated string that lives as long
/// as the program; "unknown error" for a code no call returns.
#[unsafe(no_mangle)]
pub extern "C" fn fnet_error_message(code: i32) -> *const c_char {
    match Code::ALL.iter().find(|c| **c as i32 == code) {
        Some(c) => c.message().as_ptr(),
        None => c"unknown error".as_ptr(),
    }
}
