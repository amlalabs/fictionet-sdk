//! The header's structs to the Rust API's types and back.

use core::time::Duration;
use fictionet_core::{Address, Cidr as RustCidr, Endpoint as RustEndpoint};
use fictionet_net::socket::tcp::{
    Algorithm, IcmpMessage, State, TcpBuffers as RustTcpBuffers, TcpOptions as RustTcpOptions,
    TcpStatus as RustTcpStatus,
};
use fictionet_net::socket::udp::{
    DfMode, Ipv4Options, SendRefusal, UdpBuffers as RustUdpBuffers, UdpError as RustUdpError,
    UdpOptions as RustUdpOptions, UdpStatus as RustUdpStatus,
};
use fictionet_net::socket::{ListenEndpoint, LocalEndpoint, LocalPort};

use crate::error::Code;
use crate::types::{
    Cidr, DF_DO, DF_DONT, DF_WANT, Endpoint, FAMILY_IPV4, FAMILY_IPV6, FAMILY_NONE, Ip, TcpBuffers,
    TcpOptions, TcpStatus, UdpBuffers, UdpError, UdpOptions, UdpStatus,
};

/// `FNET_UDP_ERROR_NONE`: no news.
pub const UDP_ERROR_NONE: u8 = 0;
/// `FNET_UDP_ERROR_ICMP`: a machine on the way, or the other side, sent it
/// back; over IPv6 also: the next hop did not answer.
pub const UDP_ERROR_ICMP: u8 = 1;
/// `FNET_UDP_ERROR_ARGUMENTS`: IP does not send between such addresses, or the
/// source is no longer one of the host's.
pub const UDP_ERROR_ARGUMENTS: u8 = 2;
/// `FNET_UDP_ERROR_NO_ROUTE`: its route went away before it went.
pub const UDP_ERROR_NO_ROUTE: u8 = 3;
/// `FNET_UDP_ERROR_TOO_LARGE`: too large for the way to its remote.
pub const UDP_ERROR_TOO_LARGE: u8 = 4;
/// `FNET_UDP_ERROR_LOCAL_NETWORK`: the device did not take it, or over IPv4
/// the next hop did not answer.
pub const UDP_ERROR_LOCAL_NETWORK: u8 = 5;

/// `FNET_RENO`.
pub const RENO: u8 = 0;
/// `FNET_CUBIC`.
pub const CUBIC: u8 = 1;

impl Ip {
    /// The address, `None` for family `FAMILY_NONE`.
    pub(crate) const fn rust(&self) -> Result<Option<Address>, Code> {
        let b = self.bytes;
        match self.family {
            FAMILY_NONE => Ok(None),
            FAMILY_IPV4 => Ok(Some(Address::V4([b[0], b[1], b[2], b[3]]))),
            FAMILY_IPV6 => Ok(Some(Address::V6(b))),
            _ => Err(Code::Argument),
        }
    }

    /// The address, which must be given.
    pub(crate) fn required(&self) -> Result<Address, Code> {
        self.rust()?.ok_or(Code::Unaddressable)
    }

    /// `address` as C holds it.
    pub(crate) fn of(address: Option<Address>) -> Self {
        let mut bytes = [0; 16];
        let family = match address {
            None => FAMILY_NONE,
            Some(Address::V4(a)) => {
                bytes[..4].copy_from_slice(&a);
                FAMILY_IPV4
            }
            Some(Address::V6(a)) => {
                bytes = a;
                FAMILY_IPV6
            }
        };
        Self { family, bytes }
    }
}

impl Endpoint {
    /// A remote end: its address must be given.
    pub(crate) fn remote(&self) -> Result<RustEndpoint, Code> {
        Ok(RustEndpoint::new(self.addr.required()?, self.port))
    }

    /// Where a listener listens: no address is every address.
    pub(crate) fn listen(&self) -> Result<ListenEndpoint, Code> {
        Ok(ListenEndpoint {
            address: self.addr.rust()?,
            port: self.port,
        })
    }

    /// The local end of a connection or a UDP socket: no address is every
    /// address, and port 0 is any port.
    pub(crate) fn local(&self) -> Result<LocalEndpoint, Code> {
        Ok(LocalEndpoint {
            address: self.addr.rust()?,
            port: match self.port {
                0 => LocalPort::Any,
                port => LocalPort::Number(port),
            },
        })
    }

    /// `e` as C holds it.
    pub(crate) fn of(e: RustEndpoint) -> Self {
        Self {
            addr: Ip::of(Some(e.address)),
            port: e.port,
        }
    }

    /// The stack's end `e`, or the empty end for none.
    fn of_stack(e: Option<RustEndpoint>) -> Self {
        e.map_or_else(Self::default, Self::of)
    }

    /// The stack's listening end `e`.
    fn of_listen(e: ListenEndpoint) -> Self {
        Self {
            addr: Ip::of(e.address),
            port: e.port,
        }
    }
}

impl Cidr {
    /// The address and prefix.
    pub(crate) fn rust(&self) -> Result<RustCidr, Code> {
        RustCidr::new(self.addr.required()?, self.prefix_len).map_err(|_| Code::PrefixTooLong)
    }
}

/// `us` microseconds, none below zero.
const fn duration(us: i64) -> Option<Duration> {
    if us < 0 {
        None
    } else {
        Some(Duration::from_micros(us as u64))
    }
}

/// `d` in microseconds, -1 for none.
fn micros(d: Option<Duration>) -> i64 {
    match d {
        Some(d) => i64::try_from(d.as_micros()).unwrap_or(i64::MAX),
        None => -1,
    }
}

/// `hops`, none for zero.
const fn hop_limit(hops: u8) -> Option<u8> {
    if hops == 0 { None } else { Some(hops) }
}

impl TcpBuffers {
    /// The sizes in Rust's terms.
    pub(crate) const fn rust(&self) -> RustTcpBuffers {
        RustTcpBuffers::new()
            .receive_bytes(self.receive_bytes)
            .send_bytes(self.send_bytes)
    }
}

impl UdpBuffers {
    /// The sizes in Rust's terms.
    pub(crate) const fn rust(&self) -> RustUdpBuffers {
        RustUdpBuffers::new()
            .datagrams(self.datagrams)
            .bytes(self.bytes)
    }
}

impl Default for UdpOptions {
    fn default() -> Self {
        Self::of(&RustUdpOptions::new())
    }
}

impl UdpOptions {
    /// The settings, checked.
    pub(crate) fn rust(&self) -> Result<RustUdpOptions, Code> {
        let df_mode = match self.df_mode {
            DF_WANT => DfMode::Want,
            DF_DO => DfMode::Do,
            DF_DONT => DfMode::Dont,
            _ => return Err(Code::Argument),
        };
        let ip_options = self
            .ip_options
            .get(..self.ip_options_len.into())
            .and_then(|octets| Ipv4Options::new(octets).ok())
            .ok_or(Code::InvalidOption)?;
        Ok(RustUdpOptions::new()
            .hop_limit(hop_limit(self.hop_limit))
            .df_mode(df_mode)
            .ip_options(ip_options))
    }

    /// `o` as C holds it.
    pub(crate) fn of(o: &RustUdpOptions) -> Self {
        let given = o.get_ip_options();
        let given = given.bytes();
        let mut ip_options = [0; 40];
        ip_options[..given.len()].copy_from_slice(given);
        Self {
            hop_limit: o.get_hop_limit().unwrap_or(0),
            df_mode: match o.get_df_mode() {
                DfMode::Want => DF_WANT,
                DfMode::Do => DF_DO,
                DfMode::Dont => DF_DONT,
            },
            ip_options_len: given.len() as u8,
            ip_options,
        }
    }
}

impl TcpOptions {
    /// The settings, checked.
    pub(crate) const fn rust(&self) -> Result<RustTcpOptions, Code> {
        let congestion_control = match self.congestion {
            RENO => Algorithm::Reno,
            CUBIC => Algorithm::Cubic,
            _ => return Err(Code::Argument),
        };
        Ok(RustTcpOptions::new()
            .timeout(duration(self.timeout_us))
            .keep_alive(duration(self.keep_alive_us))
            .ack_delay(duration(self.ack_delay_us))
            .nagle(self.nagle != 0)
            .hop_limit(hop_limit(self.hop_limit))
            .tos(self.tos)
            .congestion_control(congestion_control)
            .timestamps(self.timestamps != 0))
    }

    /// `o` as C holds it.
    pub(crate) fn of(o: &RustTcpOptions) -> Self {
        Self {
            timeout_us: micros(o.get_timeout()),
            keep_alive_us: micros(o.get_keep_alive()),
            ack_delay_us: micros(o.get_ack_delay()),
            nagle: o.get_nagle().into(),
            hop_limit: o.get_hop_limit().unwrap_or(0),
            tos: o.get_tos(),
            congestion: match o.get_congestion_control() {
                Algorithm::Reno => RENO,
                Algorithm::Cubic => CUBIC,
            },
            timestamps: o.get_timestamps().into(),
        }
    }
}

/// The state as `FNET_CLOSED` to `FNET_TIME_WAIT`.
const fn state(s: State) -> u8 {
    match s {
        State::Closed => 0,
        State::Listen => 1,
        State::SynSent => 2,
        State::SynReceived => 3,
        State::Established => 4,
        State::FinWait1 => 5,
        State::FinWait2 => 6,
        State::CloseWait => 7,
        State::Closing => 8,
        State::LastAck => 9,
        State::TimeWait => 10,
    }
}

impl TcpStatus {
    /// `s` as C holds it.
    pub(crate) fn of(s: &RustTcpStatus) -> Self {
        Self {
            state: state(s.state),
            is_open: s.is_open.into(),
            is_listening: s.is_listening.into(),
            is_active: s.is_active.into(),
            may_send: s.may_send.into(),
            may_recv: s.may_recv.into(),
            can_send: s.can_send.into(),
            can_recv: s.can_recv.into(),
            recv_capacity: s.recv_capacity,
            send_capacity: s.send_capacity,
            recv_queue: s.recv_queue,
            send_queue: s.send_queue,
            local: Endpoint::of_stack(s.local),
            remote: Endpoint::of_stack(s.remote),
            listen: Endpoint::of_listen(s.listen),
        }
    }
}

impl UdpError {
    /// `e` as C holds it.
    pub(crate) fn of(e: Option<RustUdpError>) -> Self {
        let of_kind = |kind| Self {
            kind,
            ..Self::default()
        };
        let of_icmp = |m: IcmpMessage| Self {
            icmp_type: m.kind,
            icmp_code: m.code,
            icmp_rest: m.rest,
            ..of_kind(UDP_ERROR_ICMP)
        };
        match e {
            None => of_kind(UDP_ERROR_NONE),
            Some(RustUdpError::Icmp(m)) => of_icmp(m),
            Some(RustUdpError::Refused(why)) => match why {
                SendRefusal::Arguments => of_kind(UDP_ERROR_ARGUMENTS),
                SendRefusal::NoRoute => of_kind(UDP_ERROR_NO_ROUTE),
                SendRefusal::TooLarge(most) => Self {
                    most,
                    ..of_kind(UDP_ERROR_TOO_LARGE)
                },
                SendRefusal::LocalNetwork => of_kind(UDP_ERROR_LOCAL_NETWORK),
                SendRefusal::AddressUnreachable6 => of_icmp(IcmpMessage::ADDRESS_UNREACHABLE6),
            },
        }
    }
}

impl UdpStatus {
    /// `s` as C holds it.
    pub(crate) fn of(s: &RustUdpStatus) -> Self {
        Self {
            endpoint: Endpoint::of_listen(s.endpoint),
            is_open: s.is_open.into(),
            can_send: s.can_send.into(),
            can_recv: s.can_recv.into(),
            packet_recv_capacity: s.packet_recv_capacity,
            packet_send_capacity: s.packet_send_capacity,
            payload_recv_capacity: s.payload_recv_capacity,
            payload_send_capacity: s.payload_send_capacity,
            send_queue: s.send_queue,
            recv_queue: s.recv_queue,
        }
    }
}
