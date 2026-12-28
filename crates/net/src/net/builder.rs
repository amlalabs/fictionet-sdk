//! How a [`Net`] is made: [`Builder`], from [`Net::builder`].

use fictionet_core::{
    CookieKey, DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource,
};
use fictionet_layer_link::Sources;

use super::{Limits, Net, Secrets};
use crate::error::BuildError;
use crate::phy::Device;
use crate::time::Instant;
use crate::wire::HardwareAddress;
#[cfg(feature = "alloc")]
use crate::{
    iface::owned_on,
    memory::{OwnedTcp, OwnedUdp},
};
use crate::{
    iface::{Config, InterfaceOf, SetKeys, set_on},
    memory::{BorrowTcp, BorrowUdp, STANDARD_MESSAGES, STANDARD_REASSEMBLY, SocketArenas},
};

/// A network to make, from [`Net::builder`].
///
/// Each method is an optional setting; without it the network has the
/// setting's default. [`Self::build`] makes the network on memory it
/// allocates, [`Self::build_in`] on memory the program hands in.
///
/// ```
/// use fictionet_net::phy::{Loopback, Medium};
/// use fictionet_net::time::Instant;
/// use fictionet_net::wire::HardwareAddress;
/// use fictionet_net::{Error, Limits, Net, Secrets};
///
/// fn main() -> Result<(), Error> {
///     let mut device = Loopback::new(Medium::Ip);
///     // Fixed here, so the example repeats; draw each from real randomness.
///     let secrets = Secrets {
///         tcp_sequence_numbers: [1; 32],
///         tcp_ports: [2; 32],
///         udp_ports: [3; 32],
///         ipv4_identifications: [4; 32],
///         neighbor_times: [5; 32],
///         duplicate_address_nonces: [6; 32],
///     };
///     let limits = Limits::new().tcp_sockets(3).udp_sockets(2);
///     let net = Net::builder(HardwareAddress::Ip, secrets, limits)
///         .syn_cookies([7; 32])
///         .build(&mut device, Instant::ZERO)?;
///     # let _ = net;
///     Ok(())
/// }
/// ```
///
/// `ACQUIRE` is whether the network's UDP sockets may acquire an IPv4
/// address ([`Self::acquiring`]); `R` and `MB` are the octets of the
/// interface's IP reassembly and ICMP message arenas
/// ([`Self::ip_arenas`]).
#[must_use = "a builder makes nothing until build or build_in"]
#[derive(Debug)]
pub struct Builder<
    const ACQUIRE: bool = false,
    const R: usize = STANDARD_REASSEMBLY,
    const MB: usize = STANDARD_MESSAGES,
> {
    hardware: HardwareAddress,
    secrets: Secrets,
    limits: Limits,
    cookie_key: Option<CookieKey>,
    receive_limit: usize,
}

impl Builder {
    /// A network with the default of every optional setting.
    pub(super) const fn new(hardware: HardwareAddress, secrets: Secrets, limits: Limits) -> Self {
        Self {
            hardware,
            secrets,
            limits,
            cookie_key: None,
            receive_limit: usize::MAX,
        }
    }
}

impl<const ACQUIRE: bool, const R: usize, const MB: usize> Builder<ACQUIRE, R, MB> {
    /// Turns on TCP SYN cookies with `key`, which needs its own 32 fresh
    /// random octets, as each field of [`Secrets`]. By default they are off.
    ///
    /// A port then stays open between `listen` calls: a SYN that finds no
    /// socket in LISTEN, on a port and address where a connection a socket
    /// accepted is still open (TIME-WAIT included), gets a SYN,ACK with a
    /// cookie, window 0 and only an MSS option, and takes no socket. The
    /// client's next segment after a socket listens is seated in it; until
    /// then the client's segments are dropped without a reply. A cookie is
    /// good for 60 to 120 s. A SYN for a pair in TIME-WAIT gets no cookie.
    /// A client that waits for the server to speak first is seated only if
    /// a socket is in LISTEN when its ACK arrives.
    pub const fn syn_cookies(mut self, key: [u8; 32]) -> Self {
        self.cookie_key = Some(CookieKey::new(key));
        self
    }

    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out. By default there is no limit beyond the
    /// protocol's own.
    pub const fn receive_limit(mut self, bytes: usize) -> Self {
        self.receive_limit = bytes;
        self
    }

    /// Lets the network's UDP sockets acquire the interface's IPv4 address
    /// ([`Net::start_bootstrap`]), as a DHCP client's does. By default they
    /// may not.
    pub const fn acquiring(self) -> Builder<true, R, MB> {
        self.with_types()
    }

    /// The interface's IP reassembly arena of `R2` octets and ICMP message
    /// arena of `MB2`, by default for an MTU of 1500. For a device whose MTU is
    /// above that:
    /// `ip_arenas::<{ reassembly_arena(9000) }, { message_arena(9000) }>()`.
    ///
    /// Take both sizes from [`reassembly_arena`](crate::memory::reassembly_arena)
    /// and [`message_arena`](crate::memory::message_arena), for the MTU of the
    /// device. The reassembly arena holds four datagrams with what is noted of
    /// them. The message arena holds four ICMP messages, each as long as the
    /// Echo Reply to the longest datagram reassembled, so it is larger than
    /// four times the MTU.
    ///
    /// A smaller arena lowers the MTU: the interface uses the device's MTU or
    /// the longest IPv4 datagram that both arenas hold, whichever is less. When
    /// they hold less than a host must take (576 octets, and 1500 where IPv6
    /// runs), or the IP MTU is below 68 octets,
    /// [`build`](Self::build) answers [`BuildError::Device`]. The stack holds the
    /// arenas inline, so their sizes are part of the network's type.
    pub const fn ip_arenas<const R2: usize, const MB2: usize>(self) -> Builder<ACQUIRE, R2, MB2> {
        self.with_types()
    }

    /// The same settings for a network of another type.
    const fn with_types<const A2: bool, const R2: usize, const MB2: usize>(
        self,
    ) -> Builder<A2, R2, MB2> {
        Builder {
            hardware: self.hardware,
            secrets: self.secrets,
            limits: self.limits,
            cookie_key: self.cookie_key,
            receive_limit: self.receive_limit,
        }
    }

    /// The interface on `device`, and the sockets' secrets.
    fn interface<D: Device + ?Sized>(
        self,
        device: &mut D,
        now: Instant,
    ) -> Result<(InterfaceOf<R, MB>, SetKeys), BuildError> {
        let keys = SetKeys {
            isn: IsnKey::new(self.secrets.tcp_sequence_numbers),
            cookie: self.cookie_key,
            udp_ports: UdpPortSource::new(self.secrets.udp_ports),
        };
        let config = Config {
            hardware_addr: self.hardware,
            receive_limit: self.receive_limit,
            ports: PortSource::new(self.secrets.tcp_ports),
            link_sources: Sources {
                nd: NdSource::new(self.secrets.neighbor_times),
                dad: DadSource::new(self.secrets.duplicate_address_nonces),
            },
            ipv4_ids: Ipv4IdKey::new(self.secrets.ipv4_identifications),
        };
        match InterfaceOf::new(config, device, now) {
            Ok(on) => Ok((on, keys)),
            Err(_) => Err(BuildError::Device),
        }
    }

    /// The network on `device`, at `now`, on memory it allocates now and
    /// never after.
    ///
    /// # Errors
    ///
    /// `Device` for a device the stack refuses, as one whose IP MTU is below
    /// 68 octets, `Layout` for limits with no layout, and `ArenasRefused`
    /// when the allocator gives no room for the arenas.
    #[cfg(feature = "alloc")]
    pub fn build<D: Device + ?Sized>(
        self,
        device: &mut D,
        now: Instant,
    ) -> Result<Net<OwnedTcp, OwnedUdp<ACQUIRE>, R, MB>, BuildError> {
        let limits = self.limits.config();
        let (on, keys) = self.interface(device, now)?;
        let sockets = owned_on(&limits, keys)?;
        Ok(Net { iface: on, sockets })
    }

    /// The network on `device`, at `now`, on `arenas`, each at least as
    /// long as [`Limits::layout`] says. It allocates nothing.
    ///
    /// # Errors
    ///
    /// As [`Self::build`]; an arena too short is `TooSmall`, and nothing
    /// is written then.
    pub fn build_in<'a, D: Device + ?Sized>(
        self,
        arenas: SocketArenas<'a>,
        device: &mut D,
        now: Instant,
    ) -> Result<Net<BorrowTcp<'a>, BorrowUdp<'a, ACQUIRE>, R, MB>, BuildError> {
        let limits = self.limits.config();
        let (on, keys) = self.interface(device, now)?;
        let sockets = set_on(&limits, arenas, keys)?;
        Ok(Net { iface: on, sockets })
    }
}
