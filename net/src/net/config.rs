//! A net's settings and entropy sources, and the identity of its socket set.

use fictionet_core::{CookieKey, DhcpSource, DnsSource, IsnKey, PortSource, UdpPortSource};
use fictionet_layer_link::Sources;

use super::Error;
use crate::iface::Config as InterfaceConfig;
use crate::wire::HardwareAddress;

/// The first identity `Net::new` and the other
/// constructors draw for a net given none: identities from here up are
/// drawn, never chosen. [`Config::id`] takes one below it.
pub const DRAWN_IDS: u32 = 1 << 31;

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
    pub(crate) id: Option<u32>,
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
            id: None,
        }
    }

    /// The source of UDP's ephemeral ports (RFC 6056), which a net with UDP
    /// sockets needs.
    #[must_use]
    pub const fn udp_ports(mut self, ports: UdpPortSource) -> Self {
        self.udp_ports = Some(ports);
        self
    }

    /// Turns on TCP SYN cookies with `key`, as
    /// [`InterfaceConfig::with_cookie_key`].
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

    /// Names the socket set `id`, which must be below [`DRAWN_IDS`]: a
    /// handle of one set is refused by another, so give each set whose
    /// handles may meet another's a distinct one. Without it, a target
    /// with 32-bit atomics draws one; a target without them needs one.
    #[must_use]
    pub const fn id(mut self, id: u32) -> Self {
        self.id = Some(id);
        self
    }

    /// The interface's settings. The interface reads neither the DHCP nor
    /// the DNS source, so they are left zero: a DHCP or DNS client takes its
    /// own.
    pub(crate) const fn interface(self) -> (InterfaceConfig, Option<UdpPortSource>, Option<u32>) {
        let config = InterfaceConfig {
            hardware_addr: self.hardware,
            receive_limit: self.receive_limit,
            isn_key: self.isn_key,
            cookie_key: self.cookie_key,
            ports: self.ports,
            link_sources: self.link,
            dhcp: DhcpSource::new([0; 32]),
            dns: DnsSource::new([0; 32]),
        };
        (config, self.udp_ports, self.id)
    }
}

/// The set's identity: the one given, or one drawn.
pub(super) fn set_id(given: Option<u32>) -> Result<u32, Error> {
    match given {
        Some(id) if id < DRAWN_IDS => Ok(id),
        Some(_) => Err(Error::InvalidId),
        None => drawn_id(),
    }
}

/// The next identity no constructor of this program drew: from
/// [`DRAWN_IDS`] up, each once, never past `u32::MAX - 1`.
#[cfg(target_has_atomic = "32")]
fn drawn_id() -> Result<u32, Error> {
    use core::sync::atomic::{AtomicU32, Ordering};
    static NEXT: AtomicU32 = AtomicU32::new(DRAWN_IDS);
    match NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1)) {
        Ok(id) => Ok(id),
        Err(_) => Err(Error::IdsExhausted),
    }
}

/// Without 32-bit atomics no identity is drawn: [`Config::id`] names
/// the set.
#[cfg(not(target_has_atomic = "32"))]
const fn drawn_id() -> Result<u32, Error> {
    Err(Error::IdRequired)
}
