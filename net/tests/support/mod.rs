//! Test entropy: each source of an interface gets its own seed.

use fictionet_core::{CookieKey, DadSource, DhcpSource, DnsSource, IsnKey, NdSource, PortSource};
use fictionet_net::iface::{Config, LinkSources};

/// The seed of the source in place `place` for the test number `seed`.
fn seed_of(seed: u64, place: u8) -> [u8; 32] {
    let mut bytes = [place; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    bytes
}

/// Gives every entropy source of `cfg` its own seed for the test number
/// `seed`, as a host draws one per source.
pub fn seed_sources(cfg: &mut Config, seed: u64) {
    cfg.isn_key = IsnKey::new(seed_of(seed, 1));
    cfg.cookie_key = CookieKey::new(seed_of(seed, 6));
    cfg.ports = PortSource::new(seed_of(seed, 2));
    cfg.nd = LinkSources {
        nd: NdSource::new(seed_of(seed, 3)),
        dad: DadSource::new(seed_of(seed, 7)),
    };
    cfg.dhcp = DhcpSource::new(seed_of(seed, 4));
    cfg.dns = DnsSource::new(seed_of(seed, 5));
}
