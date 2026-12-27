//! How a [`Net`] is made: [`Builder`], from [`Net::builder`].

use super::{Config, Error, Limits, Net, interface};
use crate::phy::Device;
use crate::time::Instant;
#[cfg(feature = "alloc")]
use crate::{
    iface::owned_on,
    memory::{OwnedTcp, OwnedUdp},
};
use crate::{
    iface::set_on,
    memory::{BorrowTcp, BorrowUdp, STANDARD_MESSAGES, STANDARD_REASSEMBLY, SocketArenas},
};

/// A network to make, from [`Net::builder`].
///
/// It holds the settings, how many sockets the network holds, whether its
/// UDP sockets may acquire an IPv4 address, and its interface's arenas.
/// [`Self::build`] makes the network on memory it allocates,
/// [`Self::build_in`] on memory the program hands in.
///
/// ```
/// use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
/// use fictionet_net::LinkSources;
/// use fictionet_net::phy::{Loopback, Medium};
/// use fictionet_net::time::Instant;
/// use fictionet_net::wire::HardwareAddress;
/// use fictionet_net::{Config, Error, Net};
///
/// fn main() -> Result<(), Error> {
///     let mut device = Loopback::new(Medium::Ip);
///     let config = Config::new(
///         HardwareAddress::Ip,
///         IsnKey::new([1; 32]),
///         PortSource::new([2; 32]),
///         LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
///         Ipv4IdKey::new([6; 32]),
///     )
///     .udp_ports(UdpPortSource::new([5; 32]));
///     let net = Net::builder(config)
///         .tcp(3, 4096, 4096)
///         .udp(2, 8, 1500)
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
    config: Config,
    limits: Limits,
}

impl Builder {
    /// A network with the settings `config` and no sockets.
    pub(super) const fn new(config: Config) -> Self {
        Self {
            config,
            limits: Limits::new(),
        }
    }
}

impl<const ACQUIRE: bool, const R: usize, const MB: usize> Builder<ACQUIRE, R, MB> {
    /// `connections` TCP rows, shared by listeners and connections, each
    /// with a receive buffer of `receive_bytes` octets and a send buffer of
    /// `send_bytes`: as [`Limits::tcp`].
    pub const fn tcp(
        mut self,
        connections: usize,
        receive_bytes: usize,
        send_bytes: usize,
    ) -> Self {
        self.limits = self.limits.tcp(connections, receive_bytes, send_bytes);
        self
    }

    /// `sockets` UDP sockets, each queue holding `entries` datagrams in
    /// `payload_bytes` octets: as [`Limits::udp`].
    pub const fn udp(mut self, sockets: usize, entries: usize, payload_bytes: usize) -> Self {
        self.limits = self.limits.udp(sockets, entries, payload_bytes);
        self
    }

    /// Every count and size at once, from `limits`: for limits tuned past
    /// what [`Self::tcp`] and [`Self::udp`] set, or the limits a
    /// [`net_storage!`](crate::net_storage) declared memory for.
    pub const fn limits(mut self, limits: Limits) -> Self {
        self.limits = limits;
        self
    }

    /// The network's UDP sockets may acquire the interface's IPv4 address
    /// ([`Net::start_bootstrap`]), as a DHCP client's does.
    pub const fn acquiring(self) -> Builder<true, R, MB> {
        let Self { config, limits } = self;
        Builder { config, limits }
    }

    /// The interface's IP reassembly arena of `R2` octets and ICMP message
    /// arena of `MB2`, for a device whose MTU is above 1500:
    /// `ip_arenas::<{ reassembly_arena(9000) }, { message_arena(9000) }>()`
    /// ([`reassembly_arena`](crate::memory::reassembly_arena),
    /// [`message_arena`](crate::memory::message_arena)). With the standard
    /// arenas the interface takes a device MTU of 1500 at most. No network
    /// is made on a device whose IP MTU is below 68 octets. The stack
    /// holds the arenas inline, so their sizes are part of the network's
    /// type.
    pub const fn ip_arenas<const R2: usize, const MB2: usize>(self) -> Builder<ACQUIRE, R2, MB2> {
        let Self { config, limits } = self;
        Builder { config, limits }
    }

    /// The network on `device`, at `now`, on memory it allocates now and
    /// never after.
    ///
    /// # Errors
    ///
    /// `Device` for a device the stack refuses, as one whose IP MTU is below
    /// 68 octets, `Layout` for limits with no layout, `ArenasRefused` when
    /// the allocator gives no room for the arenas, and `NoUdpPorts`.
    #[cfg(feature = "alloc")]
    pub fn build<D: Device + ?Sized>(
        self,
        device: &mut D,
        now: Instant,
    ) -> Result<Net<OwnedTcp, OwnedUdp<ACQUIRE>, R, MB>, Error> {
        let (on, keys) = interface(self.config, &self.limits, device, now)?;
        let sockets = owned_on(&self.limits.config(), keys)?;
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
    ) -> Result<Net<BorrowTcp<'a>, BorrowUdp<'a, ACQUIRE>, R, MB>, Error> {
        let (on, keys) = interface(self.config, &self.limits, device, now)?;
        let sockets = set_on(&self.limits.config(), arenas, keys)?;
        Ok(Net { iface: on, sockets })
    }
}
