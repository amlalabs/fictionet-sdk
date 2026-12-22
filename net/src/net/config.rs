//! A net's settings and entropy sources.

use fictionet_core::{CookieKey, IsnKey, PortSource, UdpPortSource};
use fictionet_layer_link::Sources;

use crate::iface::Config as InterfaceConfig;
use crate::wire::HardwareAddress;

/// A net's settings: its hardware address and secret entropy sources.
///
/// The caller draws each source from the platform's randomness,
/// separately, none derived from another.
///
/// ```
/// use fictionet_net::Config;
/// use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource, UdpPortSource};
/// use fictionet_net::wire::HardwareAddress;
///
/// // Fixed here, so the example repeats; draw each from real randomness.
/// let config = Config::new(
///     HardwareAddress::Ip,
///     IsnKey::new([1; 32]),
///     PortSource::new([2; 32]),
///     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
/// )
/// .udp_ports(UdpPortSource::new([5; 32]));
/// # let _ = config;
/// ```
#[derive(Debug)]
pub struct Config {
    pub(crate) hardware: HardwareAddress,
    pub(crate) isn_key: IsnKey,
    pub(crate) ports: PortSource,
    pub(crate) link: Sources,
    pub(crate) udp_ports: Option<UdpPortSource>,
    pub(crate) cookie_key: Option<CookieKey>,
    pub(crate) receive_limit: usize,
}

impl Config {
    /// Settings on `hardware`, with the key of TCP's initial sequence
    /// numbers (RFC 6528), the source of TCP's ephemeral ports (RFC 6056)
    /// and the link's sources (RFC 4861 and RFC 7527).
    #[must_use]
    pub const fn new(
        hardware: HardwareAddress,
        isn_key: IsnKey,
        ports: PortSource,
        link: Sources,
    ) -> Self {
        Self {
            hardware,
            isn_key,
            ports,
            link,
            udp_ports: None,
            cookie_key: None,
            receive_limit: usize::MAX,
        }
    }

    /// The source of UDP's ephemeral ports (RFC 6056), which a net with UDP
    /// sockets needs.
    #[must_use]
    pub const fn udp_ports(mut self, ports: UdpPortSource) -> Self {
        self.udp_ports = Some(ports);
        self
    }

    /// Turns on TCP SYN cookies with `key`, drawn from the platform's
    /// randomness separately from every other source.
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
    #[must_use]
    pub const fn cookie_key(mut self, key: CookieKey) -> Self {
        self.cookie_key = Some(key);
        self
    }

    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out; no limit beyond the protocol's own by
    /// default.
    #[must_use]
    pub const fn receive_limit(mut self, limit: usize) -> Self {
        self.receive_limit = limit;
        self
    }

    /// The interface's settings, and the UDP port source.
    pub(crate) const fn interface(self) -> (InterfaceConfig, Option<UdpPortSource>) {
        let config = InterfaceConfig {
            hardware_addr: self.hardware,
            receive_limit: self.receive_limit,
            isn_key: self.isn_key,
            cookie_key: self.cookie_key,
            ports: self.ports,
            link_sources: self.link,
        };
        (config, self.udp_ports)
    }
}
