//! The routes, kept as one tree of address bits per family: the port for a
//! destination is found in at most one step per bit of its address, however
//! many routes there are.

use super::header::Address;
use crate::routes::Prefix;
use alloc::vec::Vec;

/// A node of a tree, reached by the bits of a prefix from the root: the
/// nodes after a 0 bit and after a 1 bit, 0 when there is none (the root is
/// no node's child), and the port of the first route added whose prefix
/// ends here.
#[derive(Clone, Copy)]
struct Node {
    next: [usize; 2],
    port: Option<usize>,
}

const LEAF: Node = Node {
    next: [0, 0],
    port: None,
};

/// The routes in the order added, each a prefix and the port it sends
/// packets to, and the trees that answer for them.
pub(super) struct Routing {
    added: Vec<(Prefix, usize)>,
    v4: Vec<Node>,
    v6: Vec<Node>,
}

impl Routing {
    pub(super) fn new() -> Self {
        let mut v4 = Vec::new();
        v4.push(LEAF);
        let mut v6 = Vec::new();
        v6.push(LEAF);
        Self {
            added: Vec::new(),
            v4,
            v6,
        }
    }

    /// Adds a route. A prefix already added keeps its first port.
    pub(super) fn add(&mut self, prefix: Prefix, port: usize) {
        self.added.push((prefix, port));
        match prefix.address() {
            Address::V4(network) => {
                grow(
                    &mut self.v4,
                    u128::from(network) << 96,
                    prefix.length(),
                    port,
                );
            }
            Address::V6(network) => grow(&mut self.v6, network, prefix.length(), port),
        }
    }

    /// The port of the longest prefix that covers `wanted`, the first added
    /// among equals.
    pub(super) fn port_for(&self, wanted: Address) -> Option<usize> {
        match wanted {
            Address::V4(value) => find(&self.v4, u128::from(value) << 96, 32),
            Address::V6(value) => find(&self.v6, value, 128),
        }
    }
}

/// Bit `at` of an address held in the top bits of `aligned`, counting from
/// its first bit.
const fn bit(aligned: u128, at: u32) -> usize {
    ((aligned >> (127 - at)) & 1) as usize
}

fn child(nodes: &mut Vec<Node>, node: usize, side: usize) -> usize {
    let child = nodes[node].next[side];
    if child != 0 {
        return child;
    }
    let fresh = nodes.len();
    nodes.push(LEAF);
    nodes[node].next[side] = fresh;
    fresh
}

/// Adds the path of the first `length` bits of `aligned` to the tree in
/// `nodes`, and gives its last node `port` if no route ended there yet.
fn grow(nodes: &mut Vec<Node>, aligned: u128, length: u8, port: usize) {
    let mut node = 0;
    let mut at = 0;
    while at < u32::from(length) {
        let side = bit(aligned, at);
        node = child(nodes, node, side);
        at += 1;
    }
    match nodes[node].port {
        Some(_) => {}
        None => nodes[node].port = Some(port),
    }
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
