use fictionet_net::Route;
use fictionet_net::phy::Device;

use super::Router;
use crate::interface::Port;
use crate::memory::Slot;
use crate::room::Room;
use crate::{Error, Rule};

/// A router that is still to be made: see [`Router::builder`].
#[must_use = "a builder makes nothing until build"]
pub struct Builder<Ports, Routes, Slots, R = ()> {
    ports: Ports,
    routes: Routes,
    slots: Slots,
    rule: R,
}

impl<Ports, Routes, Slots, R> core::fmt::Debug for Builder<Ports, Routes, Slots, R> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Builder").finish_non_exhaustive()
    }
}

impl<Ports, Slots> Router<Ports, [(usize, Route); 0], Slots> {
    /// Starts a router on these ports and this memory. It has no routes, and **without a rule
    /// every packet passes**: see [`routes`](Builder::routes) and [`rule`](Builder::rule).
    ///
    /// A port's number is its place in `ports`, from 0. The networks on the ports themselves
    /// need no route.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (lan, wan) = (port([198, 51, 100, 1])?, port([192, 0, 2, 2])?);
    /// use fictionet_net::Route;
    ///
    /// const WAN: usize = 1;
    /// let provider = Route::new_ipv4_gateway([192, 0, 2, 1].into());
    /// let mut router = Router::builder([lan, wan], vec![Slot::<1500>::EMPTY; 64])
    ///     .routes([(WAN, provider)])
    ///     .build()?;
    /// # Ok(())
    /// # }
    /// ```
    pub const fn builder(ports: Ports, slots: Slots) -> Builder<Ports, [(usize, Route); 0], Slots> {
        Builder {
            ports,
            routes: [],
            slots,
            rule: (),
        }
    }
}

impl<Ports, Slots, R> Builder<Ports, [(usize, Route); 0], Slots, R> {
    /// The routes to other networks, each with the number of the port it leaves by. By default
    /// there are none.
    ///
    /// The type of `routes` is part of the router's. For a router that gets its routes later,
    /// from [`set_routes`](Router::set_routes), give an empty `Vec` here. If you pass a borrowed
    /// `&mut [(usize, Route)]` slice, the router sorts that slice in place when built, keeping the
    /// relative order of routes for the same prefix.
    pub fn routes<Routes>(self, routes: Routes) -> Builder<Ports, Routes, Slots, R> {
        Builder {
            ports: self.ports,
            routes,
            slots: self.slots,
            rule: self.rule,
        }
    }
}

impl<Ports, Routes, Slots> Builder<Ports, Routes, Slots> {
    /// The rule that says which packets pass. **Without one, every packet passes.**
    ///
    /// [The page of the crate](crate#rules) shows how to write one.
    pub fn rule<R: Rule>(self, rule: R) -> Builder<Ports, Routes, Slots, R> {
        Builder {
            ports: self.ports,
            routes: self.routes,
            slots: self.slots,
            rule,
        }
    }
}

impl<Ports, Routes, Slots, R> Builder<Ports, Routes, Slots, R> {
    /// Makes the router.
    ///
    /// # Errors
    ///
    /// - [`Error::Slots`]: there are fewer than two slots, or a device has larger packets than
    ///   a slot has room for.
    /// - [`Error::NoPort`]: a route names a port that the router does not have.
    /// - [`Error::Address`]: a route leads to an address that is not one machine's.
    pub fn build<D, const MTU: usize>(self) -> Result<Router<Ports, Routes, Slots, R>, Error>
    where
        Ports: Room<Item = Port<D>>,
        Routes: Room<Item = (usize, Route)>,
        Slots: Room<Item = Slot<MTU>>,
        R: Rule,
        D: Device,
    {
        Router::new(self.ports, self.routes, self.rule, self.slots)
    }
}
