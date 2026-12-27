//! The routes, kept as one tree of address bits per family: the port for a
//! destination is found in at most one step per bit of its address, however
//! many routes there are. The routes and the trees' nodes are rows of
//! memory the caller provides.

use fictionet_core::{Address, Prefix};

/// A node of a route tree, reached by the bits of a prefix from the root.
///
/// It holds the nodes after a 0 bit and after a 1 bit, 0 when there is
/// none (the root is no node's child), and the port of the first route
/// added whose prefix ends here.
#[derive(Clone, Copy, Debug)]
pub struct Node {
    next: [usize; 2],
    port: Option<usize>,
}

impl Node {
    /// A node with no children and no port: what every row of a tree's
    /// memory may start as.
    pub const LEAF: Self = Self {
        next: [0, 0],
        port: None,
    };
}

/// The routes in the order added, each a prefix and the port it sends
/// packets to, in the first `added` rows of `routes`, and the trees that
/// answer for them, in the first `v4_len` and `v6_len` rows of `v4` and
/// `v6`.
#[derive(Clone)]
pub struct Routing<R, N> {
    routes: R,
    added: usize,
    v4: N,
    v4_len: usize,
    v6: N,
    v6_len: usize,
}

/// The number of bits of an address of this family.
const fn width(address: Address) -> u8 {
    match address {
        Address::V4(_) => 32,
        Address::V6(_) => 128,
    }
}

/// The address in the top bits of a `u128`, its first bit highest.
const fn aligned(address: Address) -> u128 {
    match address {
        Address::V4(value) => (u32::from_be_bytes(value) as u128) << 96,
        Address::V6(value) => u128::from_be_bytes(value),
    }
}

impl<R, N> Routing<R, N>
where
    R: AsRef<[(Prefix, usize)]> + AsMut<[(Prefix, usize)]>,
    N: AsRef<[Node]> + AsMut<[Node]>,
{
    /// No routes, over the caller's memory, or `None` when a tree has no
    /// row for its root.
    pub fn new(routes: R, v4: N, v6: N) -> Option<Self> {
        let mut routing = Self {
            routes,
            added: 0,
            v4,
            v4_len: 1,
            v6,
            v6_len: 1,
        };
        let v4: &mut [Node] = routing.v4.as_mut();
        if v4.is_empty() {
            return None;
        }
        v4[0] = Node::LEAF;
        let v6: &mut [Node] = routing.v6.as_mut();
        if v6.is_empty() {
            return None;
        }
        v6[0] = Node::LEAF;
        Some(routing)
    }

    /// Adds a route. A prefix already added keeps its first port. Refused,
    /// with nothing changed, when the memory has no row for the route or
    /// for the nodes its prefix adds.
    pub fn add(&mut self, prefix: Prefix, port: usize) -> bool {
        let routes: &mut [(Prefix, usize)] = self.routes.as_mut();
        if self.added >= routes.len() {
            return false;
        }
        let grown = match prefix.address() {
            Address::V4(_) => grow(self.v4.as_mut(), self.v4_len, prefix, port),
            Address::V6(_) => grow(self.v6.as_mut(), self.v6_len, prefix, port),
        };
        let Some(len) = grown else {
            return false;
        };
        match prefix.address() {
            Address::V4(_) => self.v4_len = len,
            Address::V6(_) => self.v6_len = len,
        }
        let routes: &mut [(Prefix, usize)] = self.routes.as_mut();
        routes[self.added] = (prefix, port);
        self.added += 1;
        true
    }

    /// The port of the longest prefix that covers `wanted`, the first added
    /// among equals.
    pub fn port_for(&self, wanted: Address) -> Option<usize> {
        let nodes: &[Node] = match wanted {
            Address::V4(_) => self.v4.as_ref(),
            Address::V6(_) => self.v6.as_ref(),
        };
        find(nodes, aligned(wanted), u32::from(width(wanted)))
    }
}

/// Bit `at` of an address held in the top bits of `aligned`, counting from
/// its first bit.
const fn bit(aligned: u128, at: u32) -> usize {
    ((aligned >> (127 - at)) & 1) as usize
}

/// How many nodes the path of the first `length` bits of `aligned` lacks
/// in the tree of the first `len` rows of `nodes`.
fn missing(nodes: &[Node], aligned: u128, length: u8) -> usize {
    let mut node = 0;
    let mut at = 0;
    while at < u32::from(length) {
        let child = nodes[node].next[bit(aligned, at)];
        if child == 0 {
            return (u32::from(length) - at) as usize;
        }
        node = child;
        at += 1;
    }
    0
}

/// Adds the path of `prefix` to the tree of the first `len` rows of
/// `nodes`, gives its last node `port` if no route ended there yet, and
/// gives the tree's new length; `None`, with nothing changed, when the
/// rows after `len` cannot hold the nodes the path lacks.
fn grow(nodes: &mut [Node], len: usize, prefix: Prefix, port: usize) -> Option<usize> {
    let bits = aligned(prefix.address());
    let length = prefix.length();
    let lacking = missing(nodes, bits, length);
    if nodes.len() - len < lacking {
        return None;
    }
    let mut node = 0;
    let mut at = 0;
    let mut fresh = len;
    while at < u32::from(length) {
        let side = bit(bits, at);
        let child = nodes[node].next[side];
        if child == 0 {
            nodes[fresh] = Node::LEAF;
            nodes[node].next[side] = fresh;
            node = fresh;
            fresh += 1;
        } else {
            node = child;
        }
        at += 1;
    }
    match nodes[node].port {
        Some(_) => {}
        None => nodes[node].port = Some(port),
    }
    Some(fresh)
}

/// The port of a deeper node, if it has one, else the best so far.
const fn deeper(best: Option<usize>, port: Option<usize>) -> Option<usize> {
    match port {
        Some(port) => Some(port),
        None => best,
    }
}

/// The port of the deepest node with one on the path of the first `width`
/// bits of `aligned`.
const fn find(nodes: &[Node], aligned: u128, width: u32) -> Option<usize> {
    let mut node = 0;
    let mut best = nodes[0].port;
    let mut at = 0;
    while at < width {
        let child = nodes[node].next[bit(aligned, at)];
        if child == 0 {
            return best;
        }
        node = child;
        best = deeper(best, nodes[node].port);
        at += 1;
    }
    best
}
