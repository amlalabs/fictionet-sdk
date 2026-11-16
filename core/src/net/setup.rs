//! What a network is made of: links, routes, gateways and conditions. The
//! world's own code builds it, so it has no limits of its own; it is fixed
//! once the network is made from it.

use super::header::{Address, Prefix};
use crate::table::{Fold, first_in, fold_in};
use crate::{Matches, Time};
use alloc::vec::Vec;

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

/// A window and its pair: the first window added with the same two ports.
/// Packets a window holds between those ports are counted by pair.
#[derive(Clone, Copy)]
pub(super) struct Rule {
    pub(super) window: Window,
    pub(super) pair: usize,
}

/// Links, routes, gateways and windows, each kept in the order it was
/// added. A port is the position of its link. Routes, gateways and windows
/// name only ports already attached, so every configuration is valid.
pub struct Config {
    links: Vec<Link>,
    /// Whether each port leads outside the world.
    gateways: Vec<bool>,
    routes: Vec<Route>,
    rules: Vec<Rule>,
}

impl Default for Config {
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

impl Matches<Rule> for Applies {
    fn matches(&self, rule: &Rule) -> bool {
        let window = &rule.window;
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

/// The windows between two ports, whenever they apply.
struct Between {
    from: usize,
    to: usize,
}

impl Matches<Rule> for Between {
    fn matches(&self, rule: &Rule) -> bool {
        rule.window.from == self.from && rule.window.to == self.to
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

impl Fold<Rule, (), Option<Time>> for Edge {
    fn row(&self, best: Option<Time>, rule: &Rule, _: &()) -> Option<Time> {
        after(&rule.window, self.now, best)
    }
}

impl Config {
    /// No links, routes, gateways or windows.
    pub fn new() -> Self {
        Self {
            links: Vec::new(),
            gateways: Vec::new(),
            routes: Vec::new(),
            rules: Vec::new(),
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
        self.routes.push(Route { prefix, port });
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
        let between = Between {
            from: window.from,
            to: window.to,
        };
        let pair = match first_in(&self.rules, &between) {
            Some(first) => first,
            None => self.rules.len(),
        };
        self.rules.push(Rule { window, pair });
        true
    }

    /// Whether a link is attached at `port`.
    pub fn attached(&self, port: usize) -> bool {
        port < self.links.len()
    }

    /// The link at `port`.
    pub fn link(&self, port: usize) -> Option<Link> {
        if port < self.links.len() {
            Some(self.links[port])
        } else {
            None
        }
    }

    /// Whether `port` is marked as leading outside.
    pub fn is_gateway(&self, port: usize) -> bool {
        if port < self.gateways.len() {
            self.gateways[port]
        } else {
            false
        }
    }

    /// How many links are attached.
    pub(super) fn ports(&self) -> usize {
        self.links.len()
    }

    /// The port the routes send `wanted` to.
    pub(super) fn port_for(&self, wanted: Address) -> Option<usize> {
        match fold_in(&self.routes, &Longest { wanted }, None) {
            Some(route) => Some(route.port),
            None => None,
        }
    }

    /// The window that decides now for packets from `from` to `to`: the
    /// first added of those that apply. With none, the link is open.
    pub(super) fn deciding(&self, now: Time, from: usize, to: usize) -> Option<Rule> {
        match first_in(&self.rules, &Applies { now, from, to }) {
            Some(at) => Some(self.rules[at]),
            None => None,
        }
    }

    /// What the windows do now to packets from `from` to `to`.
    pub(super) fn condition(&self, now: Time, from: usize, to: usize) -> Condition {
        match self.deciding(now, from, to) {
            Some(rule) => rule.window.effect,
            None => Condition::Open(0),
        }
    }

    /// The first start or stop of any window after `now`: until then, every
    /// condition stays as it is now.
    pub(super) fn edge(&self, now: Time) -> Option<Time> {
        fold_in(&self.rules, &Edge { now }, None)
    }

    pub(super) fn rules(&self) -> &[Rule] {
        &self.rules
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
