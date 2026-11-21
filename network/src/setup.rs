//! What a network is made of: links, routes, gateways and conditions. The
//! world's own code builds it, so it has no limits of its own; it is fixed
//! once the network is made from it.

use super::lookup::Routing;
use super::timeline::{Phase, Windows};
use alloc::vec::Vec;
use fictionet_core::{Address, Prefix, Time};

/// A host's link: the delay a packet spends on it, and how many packets it
/// holds on the way to its host, due or not, until the host pulls them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    /// The time a packet spends on the link, in ticks of the world's clock.
    pub delay: u64,
    /// The most packets it holds at once; a packet past that is dropped as
    /// `Full`.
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
    /// The sending port.
    pub from: usize,
    /// The destination port.
    pub to: usize,
    /// The first moment the condition applies.
    pub start: Time,
    /// The first moment it no longer applies; `None` for never.
    pub stop: Option<Time>,
    /// What it does to the packets.
    pub effect: Condition,
}

/// Links, routes, gateways and windows, each kept in the order it was
/// added.
///
/// A port is the position of its link. Routes, gateways and windows
/// name only ports already attached, so every configuration is valid.
pub struct Config {
    links: Vec<Link>,
    /// Whether each port leads outside the world.
    gateways: Vec<bool>,
    routing: Routing,
    windows: Windows,
}

impl Default for Config {
    fn default() -> Self {
        Self::new()
    }
}

impl Config {
    /// No links, routes, gateways or windows.
    #[must_use]
    pub fn new() -> Self {
        Self {
            links: Vec::new(),
            gateways: Vec::new(),
            routing: Routing::new(),
            windows: Windows::new(),
        }
    }

    /// Attaches a link and gives its port.
    pub fn attach(&mut self, link: Link) -> usize {
        let port = self.links.len();
        self.links.push(link);
        self.gateways.push(false);
        port
    }

    /// Sends packets for `prefix` to `port`. The longest prefix that covers
    /// a destination wins, the first added among equals. Refused when the
    /// port is not attached.
    pub fn route(&mut self, prefix: Prefix, port: usize) -> bool {
        if !self.attached(port) {
            return false;
        }
        self.routing.add(prefix, port);
        true
    }

    /// Marks `port` as leading outside the world. It changes nothing the
    /// network does: it names the ports a world's claims are about. The
    /// gateways are a set, so marking a port again changes nothing. Refused
    /// when the port is not attached.
    pub fn mark_gateway(&mut self, port: usize) -> bool {
        if !self.attached(port) {
            return false;
        }
        self.gateways[port] = true;
        true
    }

    /// Adds a window. Of the windows that apply to a packet, the first added
    /// wins; with none, the link is open. Refused when a port is not
    /// attached or `stop` is not after `start`.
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
        self.windows.add(window);
        true
    }

    /// Whether a link is attached at `port`.
    #[must_use]
    pub const fn attached(&self, port: usize) -> bool {
        port < self.links.len()
    }

    /// The link at `port`.
    #[must_use]
    pub fn link(&self, port: usize) -> Option<Link> {
        if port < self.links.len() {
            Some(self.links[port])
        } else {
            None
        }
    }

    /// Whether `port` is marked as leading outside.
    #[must_use]
    pub fn is_gateway(&self, port: usize) -> bool {
        if port < self.gateways.len() {
            self.gateways[port]
        } else {
            false
        }
    }

    /// How many links are attached.
    #[must_use]
    pub const fn ports(&self) -> usize {
        self.links.len()
    }

    /// The port the routes send `wanted` to.
    #[must_use]
    pub fn port_for(&self, wanted: Address) -> Option<usize> {
        self.routing.port_for(wanted)
    }

    /// How many pairs of ports have windows between them.
    #[must_use]
    pub const fn pairs(&self) -> usize {
        self.windows.pairs()
    }

    /// The pair of windows from `from` to `to`, if any window is between
    /// them. With none, the link between them is always open.
    #[must_use]
    pub fn pair(&self, from: usize, to: usize) -> Option<usize> {
        self.windows.pair(from, to)
    }

    /// The port packets of `pair` go to.
    #[must_use]
    pub fn target(&self, pair: usize) -> usize {
        self.windows.target(pair)
    }

    /// What the windows of `pair` do at `now`, and until when.
    #[must_use]
    pub fn phase(&self, pair: usize, now: Time) -> Phase {
        self.windows.phase(pair, now)
    }
}
