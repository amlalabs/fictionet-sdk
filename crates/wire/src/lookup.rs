//! The routes, kept as one tree of address bits per family: the port for a
//! destination is found in at most one step per bit of its address, however
//! many routes there are. The routes and the trees' nodes are rows of
//! memory the caller provides.

use crate::SetupError;
use fictionet_core::{Address, Cidr};

/// A place in the memory for looking up routes, for [`Setup::v4`](crate::Setup::v4) and
/// [`Setup::v6`](crate::Setup::v6).
#[derive(Clone, Copy, Debug)]
pub struct Node {
    next: [usize; 2],
    port: Option<usize>,
}

impl Node {
    /// An unused place. Fill the memory with it.
    pub const LEAF: Self = Self {
        next: [0, 0],
        port: None,
    };
}

/// The routes, each a prefix and the port it sends packets to, and the
/// trees that answer for them, in the first `v4_len` and `v6_len` rows of
/// `v4` and `v6`.
#[derive(Clone)]
pub struct Routing<R, V4, V6> {
    routes: R,
    v4: V4,
    v4_len: usize,
    v6: V6,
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

impl<R, V4, V6> Routing<R, V4, V6>
where
    R: AsRef<[(Cidr, usize)]>,
    V4: AsRef<[Node]> + AsMut<[Node]>,
    V6: AsRef<[Node]> + AsMut<[Node]>,
{
    /// The trees for `routes`, each to one of the ports `0..ports`. A prefix
    /// given twice keeps its first port.
    pub fn new(routes: R, v4: V4, v6: V6, ports: usize) -> Result<Self, SetupError> {
        let mut routing = Self {
            routes,
            v4,
            v4_len: 1,
            v6,
            v6_len: 1,
        };
        if !root(routing.v4.as_mut()) {
            return Err(SetupError::NoNodes);
        }
        if !root(routing.v6.as_mut()) {
            return Err(SetupError::NoNodes);
        }
        match routing.add_all(ports) {
            Ok(()) => Ok(routing),
            Err(error) => Err(error),
        }
    }

    /// Adds every route to the tree of its family, over trees with none.
    fn add_all(&mut self, ports: usize) -> Result<(), SetupError> {
        let mut route = 0;
        while route < self.routes().len() {
            let (prefix, port) = self.routes()[route];
            if port >= ports {
                return Err(SetupError::NoLink { route });
            }
            if !self.add(prefix, port) {
                return Err(SetupError::Nodes { route });
            }
            route += 1;
        }
        Ok(())
    }

    /// Adds a route to the tree of its family; false when the memory has no
    /// row for the nodes its prefix adds.
    fn add(&mut self, prefix: Cidr, port: usize) -> bool {
        match prefix.address() {
            Address::V4(_) => match grow(self.v4.as_mut(), self.v4_len, prefix, port) {
                Some(len) => self.v4_len = len,
                None => return false,
            },
            Address::V6(_) => match grow(self.v6.as_mut(), self.v6_len, prefix, port) {
                Some(len) => self.v6_len = len,
                None => return false,
            },
        }
        true
    }

    /// The routes.
    pub fn routes(&self) -> &[(Cidr, usize)] {
        self.routes.as_ref()
    }

    /// The port of the longest prefix that covers `wanted`, the first among
    /// equals.
    pub fn port_for(&self, wanted: Address) -> Option<usize> {
        let nodes: &[Node] = match wanted {
            Address::V4(_) => self.v4.as_ref(),
            Address::V6(_) => self.v6.as_ref(),
        };
        find(nodes, aligned(wanted), u32::from(width(wanted)))
    }
}

/// Makes the first row the root of a tree with no route; false when there is
/// no row.
const fn root(nodes: &mut [Node]) -> bool {
    if nodes.is_empty() {
        return false;
    }
    nodes[0] = Node::LEAF;
    true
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
fn grow(nodes: &mut [Node], len: usize, prefix: Cidr, port: usize) -> Option<usize> {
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
