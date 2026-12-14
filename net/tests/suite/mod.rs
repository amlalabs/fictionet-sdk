mod memory;
mod typed_set;

/// Interface settings with `hardware` and every entropy source seeded from
/// the test number `seed` and its place, so a run repeats.
pub fn config_of(
    hardware: fictionet_net::wire::HardwareAddress,
    seed: u64,
) -> fictionet_net::iface::Config {
    use fictionet_core::{DadSource, DhcpSource, DnsSource, IsnKey, NdSource, PortSource};
    use fictionet_net::iface::LinkSources;
    let of = |place: u8| {
        let mut bytes = [place; 32];
        bytes[..8].copy_from_slice(&seed.to_le_bytes());
        bytes
    };
    fictionet_net::iface::Config::new(
        hardware,
        IsnKey::new(of(1)),
        PortSource::new(of(2)),
        LinkSources {
            nd: NdSource::new(of(3)),
            dad: DadSource::new(of(6)),
        },
        DhcpSource::new(of(4)),
        DnsSource::new(of(5)),
    )
}
