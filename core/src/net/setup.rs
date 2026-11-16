//! What a network is made of: links, routes, gateways and conditions. Fixed
//! once the network is made from it.

use super::header::{Address, Prefix};
use crate::table::Fold;
use crate::{Matches, Table, Time};

/// A host's link: the delay a packet spends on it, and how many packets it
/// holds on the way to its host, due or not, until the host pulls them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    pub delay: u64,
    pub holds: usize,
}

/// What a window does to packets from one port to another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Condition {
    /// Passed, with this much delay added.
    Open(u64),
    /// Dropped.
    Drop,
    /// Kept in the destination link until a later window opens or drops it.
    Hold,
}

/// A condition on packets from port `from` to port `to`, from `start` until
/// `stop`, or for good when `stop` is `None`.
#[derive(Clone, Copy, Debug)]
pub struct Window {
    pub from: usize,
    pub to: usize,
    pub start: Time,
    pub stop: Option<Time>,
    pub effect: Condition,
}

/// A prefix and the port it sends packets to.
#[derive(Clone, Copy)]
struct Route {
    prefix: Prefix,
    port: usize,
}

/// Up to `PORTS` links, `ROUTES` routes and `WINDOWS` windows, each kept in
/// the order it was added. A port is the position of its link. Routes,
/// gateways and windows name only ports already attached, so every
/// configuration is valid.
///
/// The links' room is laid end to end: each link's packets have the places
/// from where the earlier links' room ends, so a network has a place for
/// every packet its links can hold.
pub struct Config<const PORTS: usize, const ROUTES: usize, const WINDOWS: usize> {
    /// Each link, with where its places start.
    links: Table<Link, usize, PORTS>,
    routes: Table<Route, (), ROUTES>,
    gateways: Table<usize, (), PORTS>,
    windows: Table<Window, (), WINDOWS>,
    /// The packets all links hold together.
    room: usize,
}

impl<const PORTS: usize, const ROUTES: usize, const WINDOWS: usize> Default
    for Config<PORTS, ROUTES, WINDOWS>
{
    fn default() -> Self {
        Self::new()
    }
}

/// The windows that apply now to packets from one port to another.
struct Applies {
    now: Time,
    from: usize,
    to: usize,
}

impl Matches<Window> for Applies {
    fn matches(&self, window: &Window) -> bool {
        if window.from != self.from {
            return false;
        }
        if window.to != self.to {
            return false;
        }
        if self.now.0 < window.start.0 {
            return false;
        }
        match window.stop {
            Some(stop) => self.now.0 < stop.0,
            None => true,
        }
    }
}

/// The route to `wanted` with the longest prefix, the first added among
/// equals.
struct Longest {
    wanted: Address,
}

impl Fold<Route, (), Option<Route>> for Longest {
    fn row(&self, best: Option<Route>, route: &Route, _: &()) -> Option<Route> {
        if !route.prefix.covers(self.wanted) {
            return best;
        }
        match best {
            Some(previous) => {
                if previous.prefix.length < route.prefix.length {
                    Some(*route)
                } else {
                    best
                }
            }
            None => Some(*route),
        }
    }
}

/// The first start or stop of any window after `now`.
struct Edge {
    now: Time,
}

impl Fold<Window, (), Option<Time>> for Edge {
    fn row(&self, best: Option<Time>, window: &Window, _: &()) -> Option<Time> {
        after(window, self.now, best)
    }
}

/// A gateway row naming one port.
struct Port(usize);

impl Matches<usize> for Port {
    fn matches(&self, port: &usize) -> bool {
        *port == self.0
    }
}

impl<const PORTS: usize, const ROUTES: usize, const WINDOWS: usize> Config<PORTS, ROUTES, WINDOWS> {
    /// No links, routes, gateways or windows.
    pub fn new() -> Self {
        Self {
            links: Table::new(),
            routes: Table::new(),
            gateways: Table::new(),
            windows: Table::new(),
            room: 0,
        }
    }

    /// Attaches a link and gives its port, or `None` when every port is
    /// taken or the links together would hold more than a `usize` counts.
    pub fn attach(&mut self, link: Link) -> Option<usize> {
        if link.holds > usize::MAX - self.room {
            return None;
        }
        match self.links.insert(link, self.room) {
            Ok(port) => {
                self.room += link.holds;
                Some(port)
            }
            Err(_) => None,
        }
    }

    /// Sends packets for `prefix` to `port`. The longest prefix that covers
    /// a destination wins, the first added among equals. Refused when the
    /// port is not attached or every route is taken.
    pub fn route(&mut self, prefix: Prefix, port: usize) -> bool {
        if !self.attached(port) {
            return false;
        }
        match self.routes.insert(Route { prefix, port }, ()) {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// Marks `port` as leading outside the world. It changes nothing the
    /// network does: it names the ports a world's claims are about. Marking
    /// a port again changes nothing. Refused when the port is not attached.
    pub fn mark_gateway(&mut self, port: usize) -> bool {
        if !self.attached(port) {
            return false;
        }
        if self.is_gateway(port) {
            return true;
        }
        match self.gateways.insert(port, ()) {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// Adds a window. Of the windows that apply to a packet, the first added
    /// wins; with none, the link is open. Refused when a port is not
    /// attached, `stop` is not after `start`, or every window is taken.
    pub fn add_window(&mut self, window: Window) -> bool {
        if !self.attached(window.from) {
            return false;
        }
        if !self.attached(window.to) {
            return false;
        }
        if let Some(stop) = window.stop {
            if stop.0 <= window.start.0 {
                return false;
            }
        }
        match self.windows.insert(window, ()) {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// Whether a link is attached at `port`.
    pub fn attached(&self, port: usize) -> bool {
        match self.links.key(port) {
            Some(_) => true,
            None => false,
        }
    }

    /// The link at `port`.
    pub fn link(&self, port: usize) -> Option<Link> {
        match self.links.key(port) {
            Some(link) => Some(*link),
            None => None,
        }
    }

    /// Whether `port` is marked as leading outside.
    pub fn is_gateway(&self, port: usize) -> bool {
        match self.gateways.find(&Port(port)) {
            Some(_) => true,
            None => false,
        }
    }

    /// The packets all links hold together.
    pub(super) fn room(&self) -> usize {
        self.room
    }

    /// Where the places of the link at `port` start.
    pub(super) fn start(&self, port: usize) -> Option<usize> {
        match self.links.get(port) {
            Some(start) => Some(*start),
            None => None,
        }
    }

    /// The port the routes send `wanted` to.
    pub(super) fn port_for(&self, wanted: Address) -> Option<usize> {
        match self.routes.fold(&Longest { wanted }, None) {
            Some(route) => Some(route.port),
            None => None,
        }
    }

    /// What the windows do now to packets from `from` to `to`.
    pub(super) fn condition(&self, now: Time, from: usize, to: usize) -> Condition {
        match self.windows.find(&Applies { now, from, to }) {
            Some(at) => match self.windows.key(at) {
                Some(window) => window.effect,
                None => Condition::Open(0),
            },
            None => Condition::Open(0),
        }
    }

    /// The first start or stop of any window after `now`: until then, every
    /// condition stays as it is now.
    pub(super) fn edge(&self, now: Time) -> Option<Time> {
        self.windows.fold(&Edge { now }, None)
    }

    pub(super) fn windows(&self) -> &Table<Window, (), WINDOWS> {
        &self.windows
    }
}

/// The earlier of `best` and the first start or stop of `window` after
/// `now`.
pub(super) fn after(window: &Window, now: Time, best: Option<Time>) -> Option<Time> {
    let mut found = best;
    if now.0 < window.start.0 {
        found = sooner(found, window.start);
    }
    match window.stop {
        Some(stop) => {
            if now.0 < stop.0 {
                sooner(found, stop)
            } else {
                found
            }
        }
        None => found,
    }
}

/// The earlier of `best` and `at`; `None` is never.
fn sooner(best: Option<Time>, at: Time) -> Option<Time> {
    match best {
        Some(earlier) => {
            if earlier.0 <= at.0 {
                best
            } else {
                Some(at)
            }
        }
        None => Some(at),
    }
}
