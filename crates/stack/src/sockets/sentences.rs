//! The sentence each refusal of a socket call prints.

use core::fmt;

use fictionet_layer_udp::BootstrapRefusal;

use super::{
    AcceptError, BootstrapError, CloseError, InvalidHandle, LayoutError, OptionsError, RecvError,
    SendError, UdpError, UdpOptionsError, UdpRecvError, UdpSendError,
};

const HANDLE: &str = "the handle names no live socket of this network";
const STATE: &str = "the socket's state does not take the call";
const PLACE: &str = "an address or port is unspecified or unreachable";
const WAIT: &str = "nothing to do now: no data, or no room";
const COUNT: &str = "a count past the room or data given";
const OPTION: &str = "a setting out of range";

impl fmt::Display for UdpError {
    #[cold]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Icmp(message) => message.fmt(f),
            Self::Refused(why) => why.fmt(f),
        }
    }
}

impl core::error::Error for UdpError {}

macro_rules! sentences {
    ($($error:ty { $($case:pat => $sentence:expr),+ $(,)? })+) => {$(
        impl fmt::Display for $error {
            #[cold]
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(match *self { $($case => $sentence),+ })
            }
        }

        impl core::error::Error for $error {}
    )+};
}

sentences! {
    InvalidHandle { Self => HANDLE }
    AcceptError {
        Self::InvalidHandle => HANDLE,
        Self::InvalidState => STATE,
        Self::Unaddressable => PLACE,
        Self::InvalidOption => OPTION,
    }
    CloseError {
        Self::InvalidHandle => HANDLE,
        Self::InvalidState => STATE,
    }
    SendError {
        Self::InvalidHandle => HANDLE,
        Self::InvalidState => STATE,
        Self::WouldBlock => WAIT,
        Self::InvalidCount => COUNT,
    }
    RecvError {
        Self::InvalidHandle => HANDLE,
        Self::InvalidState => STATE,
        Self::WouldBlock => WAIT,
        Self::Finished => "the peer closed and every octet was read",
        Self::Reset => "the peer reset the connection",
        Self::Refused => "the connection was refused",
        Self::TimedOut => "the connection timed out",
        Self::InvalidCount => COUNT,
    }
    OptionsError {
        Self::InvalidHandle => HANDLE,
        Self::InvalidOption => OPTION,
    }
    UdpOptionsError {
        Self::InvalidHandle => HANDLE,
        Self::InvalidOption => OPTION,
    }
    UdpSendError {
        Self::InvalidHandle => HANDLE,
        Self::Unaddressable => PLACE,
        Self::WouldBlock => WAIT,
        Self::TooLarge => "the datagram is longer than the interface sends",
        Self::InvalidCount => COUNT,
    }
    UdpRecvError {
        Self::InvalidHandle => HANDLE,
        Self::WouldBlock => WAIT,
        Self::Truncated => "the datagram was longer than the buffer",
    }
    BootstrapError {
        Self::InvalidHandle => HANDLE,
        Self::Refused(BootstrapRefusal::NotBound) => "the socket is not bound",
        Self::Refused(BootstrapRefusal::NotAnyIpv4) =>
            "the socket is bound to an address or a remote",
        Self::Refused(BootstrapRefusal::PortShared) => "another socket holds the port",
        Self::Refused(BootstrapRefusal::NotAcquiring) =>
            "this network's UDP sockets may not acquire an address",
    }
    LayoutError {
        Self::InvalidConfig => "a limit the network does not take",
        Self::Overflow => "the memory these limits need is more than can be addressed",
    }
}
