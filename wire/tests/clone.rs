//! A router copied with `clone` while packets are on their way: both copies
//! deliver the same from the same input, and neither changes the other.
#![allow(missing_docs)]

use fictionet_core::{Address, Prefix, Time};
use fictionet_network::{
    Config, Delivery, Due, Lane, Link, Memory, Network, Node, Setup, Size, Tables,
};

/// The router's memory as vectors.
#[derive(Clone)]
struct Vecs;

impl Memory for Vecs {
    type Packet = Vec<u8>;
    type Links = Vec<Link>;
    type Gateways = Vec<bool>;
    type Routes = Vec<(Prefix, usize)>;
    type Nodes = Vec<Node>;
    type Rows = Vec<Option<Due<Vec<u8>>>>;
    type Lanes = Vec<Lane<Self::Rows>>;
    type Order = Vec<usize>;
    type Places = Vec<Option<usize>>;
    type Times = Vec<Option<u128>>;
}

/// Three ports, 10.0.0.1 to 10.0.0.3, of delays 5, 7 and 1, each holding
/// four packets.
fn router() -> Network<Vecs> {
    let host = |last| Prefix::new(Address::V4([10, 0, 0, last]), 32).unwrap();
    let size = Size::of(3, 3, 0).unwrap();
    let mut config = Config::<Vecs>::new(Setup {
        links: vec![Link { delay: 0, holds: 0 }; size.ports],
        gateways: vec![false; size.ports],
        routes: vec![(host(0), 0); size.routes],
        v4: vec![Node::LEAF; size.v4_nodes],
        v6: vec![Node::LEAF; size.v6_nodes],
    })
    .unwrap();
    for (last, delay) in [(1, 5), (2, 7), (3, 1)] {
        let port = config.attach(Link { delay, holds: 4 }).unwrap();
        assert!(config.route(host(last), port));
    }
    let lane = || Lane::new((0..4).map(|_| None).collect());
    let tables = Tables {
        lanes: vec![lane(), lane(), lane()],
        order: vec![0; 3],
        places: vec![None; 3],
        times: vec![None; 3],
    };
    Network::new(config, tables).unwrap()
}

/// An IPv4 packet to `10.0.0.last` with `mark` in its identification.
fn packet(last: u8, mark: u8) -> Vec<u8> {
    vec![
        69, 0, 0, 20, 0, mark, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 10, 0, 0, last,
    ]
}

fn send(net: &mut Network<Vecs>, now: u64, port: usize, packet: Vec<u8>) {
    let (accepted, _) = net
        .at(port)
        .step(Time(now), &mut std::iter::once(packet), &mut |_| {
            panic!("a packet was dropped")
        });
    assert!(accepted);
}

/// A delivery with its time and port.
type Got = (u64, usize, Delivery<Vec<u8>>);

/// Every delivery from 11 to 30, with its time and port, while port 1 sends
/// a packet marked `mark` at 12; then the router's counts.
fn run(net: &mut Network<Vecs>, mark: u8) -> (Vec<Got>, [u64; 3]) {
    let mut got = Vec::new();
    for now in 11..30 {
        if now == 12 {
            send(net, now, 1, packet(3, mark));
        }
        for port in 0..3 {
            net.at(port)
                .step(Time(now), &mut std::iter::empty(), &mut |_| {});
            while let Some(delivery) = net.at(port).delivery() {
                got.push((now, port, delivery));
            }
        }
    }
    (got, [net.taken(), net.delivered(), net.held()])
}

/// A router at time 10 with four packets on their way to two ports.
fn midway() -> Network<Vecs> {
    let mut net = router();
    send(&mut net, 8, 0, packet(2, 1));
    send(&mut net, 9, 2, packet(2, 2));
    send(&mut net, 10, 1, packet(1, 3));
    send(&mut net, 10, 2, packet(1, 4));
    assert_eq!(net.held(), 4);
    net
}

#[test]
fn a_copy_delivers_the_same_from_the_same_input() {
    let mut net = midway();
    let mut copy = net.clone();
    let first = run(&mut net, 5);
    assert_eq!(first, run(&mut copy, 5));
    assert_eq!(first.0.len(), 5);
}

#[test]
fn neither_copy_changes_the_other() {
    let net = midway();
    let (mut alone, mut kept, mut other) = (net.clone(), net.clone(), net);
    let expected = run(&mut alone, 5);
    assert_ne!(run(&mut other, 6), expected);
    assert_eq!(run(&mut kept, 5), expected);
}
