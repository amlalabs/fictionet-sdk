//! Interface settings the benches build on both stacks: fixed entropy
//! sources, so a run repeats.

/// Settings on a hardware address `H`, with fixed entropy.
pub trait Fixed<H> {
    /// The settings on `hardware`.
    fn fixed(hardware: H) -> Self;
}

/// smoltcp with its default seed.
impl Fixed<smoltcp::wire::HardwareAddress> for smoltcp::iface::Config {
    fn fixed(hardware: smoltcp::wire::HardwareAddress) -> Self {
        Self::new(hardware)
    }
}

/// Fictionet with each source its own fixed 32 octets.
impl Fixed<fictionet_net::wire::HardwareAddress> for fictionet_net::iface::Config {
    fn fixed(hardware: fictionet_net::wire::HardwareAddress) -> Self {
        use fictionet_net::iface::{
            DadSource, DhcpSource, DnsSource, IsnKey, LinkSources, NdSource, PortSource,
        };
        Self::new(
            hardware,
            IsnKey::new([1; 32]),
            PortSource::new([2; 32]),
            LinkSources {
                nd: NdSource::new([3; 32]),
                dad: DadSource::new([6; 32]),
            },
            DhcpSource::new([4; 32]),
            DnsSource::new([5; 32]),
        )
    }
}
