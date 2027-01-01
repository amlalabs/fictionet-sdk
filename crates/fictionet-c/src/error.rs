//! `fnet_err_t`: the one error code every call returns, and its message.

use core::ffi::{CStr, c_char};

use fictionet_net::Error;
use fictionet_net::error::RoutesRefused;

/// Why a call was refused, as `fnet_err_t`: zero is success, every
/// refusal is negative. The first group is Rust's [`Error`], variant for
/// variant; the last ones are the C boundary's own.
#[repr(i32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// `FNET_OK`.
    Ok = 0,
    /// `FNET_ERR_FULL`: there is no memory for the socket. The allocator
    /// refused it, or `fnet_limits_t` has no free one as large.
    Full = -1,
    /// `FNET_ERR_INVALID_HANDLE`: the handle names no live socket of this
    /// network: it was closed or cleared.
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
    /// `FNET_ERR_RESET`: the peer reset the connection, and every
    /// octet received before was read.
    Reset = -7,
    /// `FNET_ERR_REFUSED`: the connection was refused: a reset or a hard
    /// ICMP error ended it before its handshake finished.
    Refused = -8,
    /// `FNET_ERR_TIMED_OUT`: the connection gave up, and every octet
    /// received before was read: the user timeout, the retransmission limit
    /// or unanswered keep-alives.
    TimedOut = -9,
    /// `FNET_ERR_INVALID_COUNT`: a count past the room or data given.
    InvalidCount = -10,
    /// `FNET_ERR_TRUNCATED`: the datagram was longer than the buffer and
    /// remains queued.
    Truncated = -11,
    /// `FNET_ERR_TOO_LARGE`: the datagram is longer than the interface
    /// sends, or than the socket's send queue.
    TooLarge = -12,
    /// `FNET_ERR_INVALID_OPTION`: a setting, a size or a backlog out of range.
    InvalidOption = -13,
    /// `FNET_ERR_PORT_SHARED`: another socket holds the port.
    PortShared = -14,
    /// `FNET_ERR_IN_USE`: a UDP bind to a port another socket holds for
    /// the address.
    InUse = -15,
    /// `FNET_ERR_NOT_LOCAL`: a UDP bind to an address the interface does
    /// not hold.
    NotLocal = -16,
    /// `FNET_ERR_NOT_BOUND`: the socket is not bound.
    NotBound = -17,
    /// `FNET_ERR_NOT_ANY_IPV4`: the socket is bound to an address.
    NotAnyIpv4 = -18,
    /// `FNET_ERR_NOT_ACQUIRING`: this network's UDP sockets may not
    /// acquire an address.
    NotAcquiring = -19,
    /// `FNET_ERR_LAYOUT`: the limits, or the capacity, have no layout.
    Layout = -20,
    /// `FNET_ERR_DEVICE`: the stack refused the device.
    Device = -21,
    /// `FNET_ERR_HARDWARE_ADDRESS`: the hardware address was refused.
    HardwareAddress = -22,
    /// `FNET_ERR_ADDRESS`: an address a host may not hold.
    Address = -23,
    /// `FNET_ERR_ROUTES`: more routes than a network holds.
    Routes = -24,
    /// `FNET_ERR_PREFIX_TOO_LONG`: a prefix longer than its addresses.
    PrefixTooLong = -25,
    /// `FNET_ERR_MEMORY`: the memory given is shorter than `fnet_layout`
    /// said.
    Memory = -26,
    /// `FNET_ERR_NULL`: a pointer the call needs is null.
    Null = -27,
    /// `FNET_ERR_ARGUMENT`: an argument out of range: an unknown family,
    /// medium or congestion control, a missing callback, or a pointer that
    /// is not a live network.
    Argument = -28,
    /// `FNET_ERR_BUSY`: a buffer is out (`fnet_*_reserve`,
    /// `fnet_*_peek`) and this is not the call that gives it back, or
    /// the network is inside `fnet_poll`.
    Busy = -29,
    /// `FNET_ERR_ALLOCATION`: the program's allocator refused a request.
    Allocation = -30,
    /// `FNET_ERR_ROUTER`: a router at an address that no router can have.
    Router = -31,
}

impl Code {
    /// The code's sentence.
    #[must_use]
    pub const fn message(self) -> &'static CStr {
        match self {
            Self::Ok => c"success",
            Self::Full => c"there is no memory for the socket: the allocator refused it, or fnet_limits_t has no free one as large",
            Self::InvalidHandle => c"the handle names no live socket of this network",
            Self::InvalidState => c"the socket's state does not take the call",
            Self::Unaddressable => c"an address or port is unspecified or unreachable",
            Self::WouldBlock => c"nothing to do now: no data, or no room",
            Self::Finished => c"the peer closed and every octet was read",
            Self::Reset => c"the peer reset the connection",
            Self::Refused => c"the connection was refused",
            Self::TimedOut => c"the connection timed out",
            Self::InvalidCount => c"a count past the room or data given",
            Self::Truncated => c"the datagram was longer than the buffer",
            Self::TooLarge => c"the datagram is too long to be sent",
            Self::InvalidOption => c"a setting, a size or a backlog out of range",
            Self::PortShared => c"another socket holds the port",
            Self::InUse => c"the port is in use",
            Self::NotLocal => c"the interface does not hold the address",
            Self::NotBound => c"the socket is not bound",
            Self::NotAnyIpv4 => c"the socket is bound to an address or a remote",
            Self::NotAcquiring => c"this network's UDP sockets may not acquire an address",
            Self::Layout => c"the limits have no layout",
            Self::Device => c"the stack refused the device",
            Self::HardwareAddress => c"hardware address refused",
            Self::Address => c"an address a host may not hold",
            Self::Routes => c"more routes than a network holds",
            Self::PrefixTooLong => c"a prefix longer than its addresses",
            Self::Memory => c"the memory is shorter than fnet_layout said",
            Self::Null => c"a pointer the call needs is null",
            Self::Argument => c"an argument out of range",
            Self::Busy => c"a buffer is out, or the network is polling",
            Self::Allocation => c"the allocator refused a request for memory",
            Self::Router => c"a router at an address that no router can have",
        }
    }

    /// Every code, for the message lookup.
    const ALL: [Self; 32] = [
        Self::Ok,
        Self::Full,
        Self::InvalidHandle,
        Self::InvalidState,
        Self::Unaddressable,
        Self::WouldBlock,
        Self::Finished,
        Self::Reset,
        Self::Refused,
        Self::TimedOut,
        Self::InvalidCount,
        Self::Truncated,
        Self::TooLarge,
        Self::InvalidOption,
        Self::PortShared,
        Self::InUse,
        Self::NotLocal,
        Self::NotBound,
        Self::NotAnyIpv4,
        Self::NotAcquiring,
        Self::Layout,
        Self::Device,
        Self::HardwareAddress,
        Self::Address,
        Self::Routes,
        Self::PrefixTooLong,
        Self::Memory,
        Self::Null,
        Self::Argument,
        Self::Busy,
        Self::Allocation,
        Self::Router,
    ];
}

impl<E> From<E> for Code
where
    Error: From<E>,
{
    #[cold]
    fn from(e: E) -> Self {
        match Error::from(e) {
            Error::Full => Self::Full,
            Error::InvalidHandle => Self::InvalidHandle,
            Error::InvalidState => Self::InvalidState,
            Error::Unaddressable => Self::Unaddressable,
            Error::WouldBlock => Self::WouldBlock,
            Error::Finished => Self::Finished,
            Error::Reset => Self::Reset,
            Error::Refused => Self::Refused,
            Error::TimedOut => Self::TimedOut,
            Error::InvalidCount => Self::InvalidCount,
            Error::Truncated => Self::Truncated,
            Error::TooLarge => Self::TooLarge,
            Error::InvalidOption => Self::InvalidOption,
            Error::PortShared => Self::PortShared,
            Error::InUse => Self::InUse,
            Error::NotLocal => Self::NotLocal,
            Error::NotBound => Self::NotBound,
            Error::NotAnyIpv4 => Self::NotAnyIpv4,
            Error::NotAcquiring => Self::NotAcquiring,
            Error::Layout(_) => Self::Layout,
            Error::TooSmall { .. } | Error::ArenasRefused => Self::Memory,
            Error::Allocation => Self::Allocation,
            Error::Device => Self::Device,
            Error::HardwareAddress => Self::HardwareAddress,
            Error::Address | Error::Group => Self::Address,
            Error::Routes(RoutesRefused::TooMany) => Self::Routes,
            Error::Routes(RoutesRefused::Router) => Self::Router,
            Error::PrefixTooLong => Self::PrefixTooLong,
        }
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
