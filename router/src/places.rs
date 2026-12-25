//! The memory of a port's link: that of a host's, but a router's, and with
//! room for the anycast address of each of its IPv6 networks.

use fictionet_layer_link::{Arenas, Arrays, Config, Memory, nd};

/// The limits of a port's link. A lookup starts again as soon as the last has
/// failed, as in Linux.
pub const CONFIG: Config = Config {
    addresses6: 2 * nd::ADDRESSES6,
    unreachable_ms: 1,
    ..Config::DEFAULT
};

/// The arrays of a port's link.
#[derive(Clone)]
pub struct Places;

impl Memory for Places {
    type Addresses = <Arrays as Memory>::Addresses;
    type Neighbours = <Arrays as Memory>::Neighbours;
    type Own = [nd::Own; CONFIG.addresses6];
    type Neighbours6 = <Arrays as Memory>::Neighbours6;
    type Routers6 = <Arrays as Memory>::Routers6;
    type Destinations6 = <Arrays as Memory>::Destinations6;
    type Owed = <Arrays as Memory>::Owed;
    type OwedUp = <Arrays as Memory>::OwedUp;
    const IS_ROUTER: bool = true;
}

/// The arrays, empty.
pub const fn empty() -> Arenas<Places> {
    let host = Arenas::arrays();
    Arenas {
        addresses: host.addresses,
        broadcasts: host.broadcasts,
        neighbours: host.neighbours,
        own: [nd::NO_OWN; CONFIG.addresses6],
        neighbours6: host.neighbours6,
        routers6: host.routers6,
        destinations6: host.destinations6,
        owed: host.owed,
        owed_up: host.owed_up,
    }
}
