//! A network made from memory of every kind: on a heap that refuses, on
//! borrowed memory with no heap at all, and in arrays. What it can't be made
//! from is refused with the reason.
#![allow(missing_docs)]

use fictionet_core::{Address, Cidr, Time};
use fictionet_wire::{Due, Link, Memory, Network, Node, Reason, Setup, SetupError, Size};
use std::alloc::{AllocError, Allocator, Global, Layout};
use std::marker::PhantomData;
use std::{cell::Cell, error::Error, iter, ptr::NonNull, rc::Rc};

const fn prefix(address: Address, length: u8) -> Cidr {
    match Cidr::new(address, length) {
        Ok(prefix) => prefix,
        Err(_) => panic!(),
    }
}

const fn host(last: u8) -> Cidr {
    prefix(Address::V4([10, 0, 0, last]), 32)
}

const ROUTES: [(Cidr, usize); 2] = [(host(1), 0), (host(2), 1)];
const SIZE: Size = Size::of(&ROUTES).unwrap();

/// An IPv4 packet from 10.0.0.1 to 10.0.0.2 with `mark` in its identification.
const fn packet(mark: u8) -> [u8; 20] {
    [
        69, 0, 0, 20, 0, mark, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2,
    ]
}

/// Slices of memory the program owns.
struct Lent<'a>(PhantomData<&'a ()>);

impl<'a> Memory for Lent<'a> {
    type Packet = &'a [u8];
    type Rows = &'a mut [Option<Due<&'a [u8]>>];
    type Links = &'a mut [Link<Self::Rows>];
    type Routes = &'a [(Cidr, usize)];
    type V4Nodes = &'a mut [Node];
    type V6Nodes = &'a mut [Node];
}

#[test]
fn borrowed_memory_is_enough() {
    let (first, second) = (packet(1), packet(2));
    let mut rows = [const { None }; 16];
    let (mut v4, mut v6) = ([Node::LEAF; 256], [Node::LEAF; 1]);
    let (near, far) = rows.split_at_mut(15);
    let mut links = [Link::new(5, near), Link::new(7, far)];
    let mut net = Network::<Lent<'_>>::new(Setup {
        links: &mut links,
        routes: &ROUTES,
        v4: &mut v4[..SIZE.v4_nodes],
        v6: &mut v6[..SIZE.v6_nodes],
    })
    .unwrap();
    // The second link has one place.
    let mut lost = Vec::new();
    net.at(0).step(
        Time::ZERO,
        &mut [&first[..], &second[..]].into_iter(),
        &mut |dropped| lost.push(dropped),
    );
    assert_eq!(lost.len(), 1);
    assert_eq!(
        (lost[0].packet, lost[0].reason),
        (&second[..], Reason::Full)
    );
    net.at(1)
        .step(Time::from_micros(12), &mut iter::empty(), &mut |_| {});
    assert_eq!(net.delivery().unwrap().packet, first);
}

/// Links that outlive the network, with the packets in them.
struct Kept<'a>(PhantomData<&'a ()>);

impl<'a> Memory for Kept<'a> {
    type Packet = [u8; 20];
    type Rows = [Option<Due<[u8; 20]>>; 2];
    type Links = &'a mut [Link<Self::Rows>];
    type Routes = [(Cidr, usize); 2];
    type V4Nodes = [Node; SIZE.v4_nodes];
    type V6Nodes = [Node; SIZE.v6_nodes];
}

#[test]
fn a_network_starts_empty_on_links_another_one_used() {
    let mut links = [const { Link::new(0, [const { None }; 2]) }; 2];
    for mark in 0..2 {
        let mut net = Network::<Kept<'_>>::new(Setup {
            links: &mut links,
            routes: ROUTES,
            v4: [Node::LEAF; SIZE.v4_nodes],
            v6: [Node::LEAF; SIZE.v6_nodes],
        })
        .unwrap();
        let (_, wake) = net.at(1).step(Time::ZERO, &mut iter::empty(), &mut |_| {});
        assert_eq!((wake, net.delivery()), (None, None));
        // This one stays on its link when the network goes.
        net.at(0)
            .step(Time::ZERO, &mut iter::once(packet(mark)), &mut |_| panic!());
        assert_eq!(net.held(), 1);
    }
}

/// A heap that refuses after a number of allocations.
#[derive(Clone)]
struct Few(Rc<Cell<u32>>);

#[allow(unsafe_code, reason = "each call goes on to the global heap")]
unsafe impl Allocator for Few {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let left = self.0.get().checked_sub(1).ok_or(AllocError)?;
        self.0.set(left);
        Global.allocate(layout)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }
}

struct OnHeap;

impl Memory for OnHeap {
    type Packet = [u8; 20];
    type Rows = Vec<Option<Due<[u8; 20]>>, Few>;
    type Links = Vec<Link<Self::Rows>, Few>;
    type Routes = [(Cidr, usize); 2];
    type V4Nodes = Vec<Node, Few>;
    type V6Nodes = Vec<Node, Few>;
}

fn filled<T>(
    n: usize,
    heap: &Few,
    value: impl FnMut() -> T,
) -> Result<Vec<T, Few>, Box<dyn Error>> {
    let mut all = Vec::new_in(heap.clone());
    all.try_reserve_exact(n)?;
    all.resize_with(n, value);
    Ok(all)
}

fn on(heap: &Few) -> Result<Network<OnHeap>, Box<dyn Error>> {
    let mut links = Vec::new_in(heap.clone());
    links.try_reserve_exact(2)?;
    for delay in [5, 7] {
        links.push(Link::new(delay, filled(64, heap, || None)?));
    }
    Ok(Network::new(Setup {
        links,
        routes: ROUTES,
        v4: filled(SIZE.v4_nodes, heap, || Node::LEAF)?,
        v6: filled(SIZE.v6_nodes, heap, || Node::LEAF)?,
    })?)
}

#[test]
fn every_allocation_the_program_makes_may_fail_and_the_network_makes_none() {
    for allocations in 0..5 {
        assert!(on(&Few(Rc::new(Cell::new(allocations)))).is_err());
    }
    let heap = Few(Rc::new(Cell::new(5)));
    let mut net = on(&heap).unwrap();
    assert_eq!(heap.0.get(), 0);
    net.at(0)
        .step(Time::ZERO, &mut iter::once(packet(1)), &mut |_| panic!());
    net.at(1)
        .step(Time::from_micros(12), &mut iter::empty(), &mut |_| {});
    assert_eq!(net.delivery().unwrap().packet, packet(1));
}

/// Arrays, their lengths worked out at compile time.
struct Arrays;

impl Memory for Arrays {
    type Packet = [u8; 20];
    type Rows = [Option<Due<[u8; 20]>>; 3];
    type Links = [Link<Self::Rows>; 2];
    type Routes = [(Cidr, usize); 2];
    type V4Nodes = [Node; SIZE.v4_nodes];
    type V6Nodes = [Node; SIZE.v6_nodes];
}

#[test]
fn arrays_hold_a_network_that_shows_what_it_was_made_from() {
    let link = || Link::new(5, [const { None }; 3]);
    let mut net = Network::<Arrays>::new(Setup {
        links: [link(), link().gateway()],
        routes: ROUTES,
        v4: [Node::LEAF; SIZE.v4_nodes],
        v6: [Node::LEAF; SIZE.v6_nodes],
    })
    .unwrap();
    let marks: Vec<_> = net.links().iter().map(Link::is_gateway).collect();
    assert_eq!(marks, [false, true]);
    assert_eq!(net.links()[0].delay(), 5);
    assert_eq!(net.routes(), ROUTES);
    assert_eq!(net.port_for(Address::V4([10, 0, 0, 2])), Some(1));
    // A mark changes nothing for the packets.
    net.at(0)
        .step(Time::ZERO, &mut iter::once(packet(1)), &mut |_| panic!());
    net.at(1)
        .step(Time::from_micros(10), &mut iter::empty(), &mut |_| {});
    assert_eq!(net.delivery().unwrap().packet, packet(1));
}

struct Vecs;

impl Memory for Vecs {
    type Packet = Vec<u8>;
    type Rows = Vec<Option<Due<Vec<u8>>>>;
    type Links = Vec<Link<Self::Rows>>;
    type Routes = Vec<(Cidr, usize)>;
    type V4Nodes = Vec<Node>;
    type V6Nodes = Vec<Node>;
}

/// Why a network of `links` links, these routes and so many nodes is refused.
fn refusal(links: usize, routes: &[(Cidr, usize)], v4: usize, v6: usize) -> Option<SetupError> {
    Network::<Vecs>::new(Setup {
        links: (0..links).map(|_| Link::new(0, vec![None])).collect(),
        routes: routes.to_vec(),
        v4: vec![Node::LEAF; v4],
        v6: vec![Node::LEAF; v6],
    })
    .err()
}

#[test]
fn a_refusal_names_the_route() {
    let wide = |port| (prefix(Address::V4([10, 0, 0, 0]), 24), port);
    let six = |port| (prefix(Address::V6([1; 16]), 128), port);
    assert_eq!(refusal(1, &[wide(0)], 25, 1), None);
    assert_eq!(
        refusal(1, &[wide(0), (host(1), 1)], 65, 1),
        Some(SetupError::NoLink { route: 1 })
    );
    assert_eq!(
        refusal(0, &[wide(0)], 33, 1),
        Some(SetupError::NoLink { route: 0 })
    );
    assert_eq!(
        refusal(1, &[wide(0), (host(1), 0)], 25, 1),
        Some(SetupError::Nodes { route: 1 })
    );
    assert_eq!(
        refusal(1, &[wide(0), six(0)], 25, 128),
        Some(SetupError::Nodes { route: 1 })
    );
    assert_eq!(refusal(1, &[wide(0), six(0)], 25, 129), None);
    assert_eq!(refusal(0, &[], 0, 1), Some(SetupError::NoNodes));
    assert_eq!(refusal(0, &[], 1, 0), Some(SetupError::NoNodes));
    assert_eq!(refusal(0, &[], 1, 1), None);
    let reasons = [
        SetupError::NoLink { route: 3 },
        SetupError::Nodes { route: 3 },
        SetupError::NoNodes,
    ];
    let reasons = reasons.map(|reason| reason.to_string());
    assert!(reasons[0].contains("route 3") && reasons[1].contains("route 3"));
}

#[test]
fn the_size_grows_with_the_routes_of_each_family() {
    let six = (prefix(Address::V6([1; 16]), 128), 0);
    let size = Size::of(&[(host(1), 0), six, (host(2), 0), six, six]).unwrap();
    assert_eq!((size.v4_nodes, size.v6_nodes), (1 + 2 * 32, 1 + 3 * 128));
    let size = Size::of(&[]).unwrap();
    assert_eq!((size.v4_nodes, size.v6_nodes), (1, 1));
}
