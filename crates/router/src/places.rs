//! The limits of a port's link: those of a host's, with room for the anycast
//! address of each of its IPv6 networks.

use fictionet_layer_link::{Config, nd};

/// The limits of a port's link. A lookup starts again as soon as the last has
/// failed, as in Linux.
pub const CONFIG: Config = Config {
    addresses6: 2 * nd::ADDRESSES6,
    unreachable_ms: 1,
    ..Config::DEFAULT
};
