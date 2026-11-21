//! Upper machines stacked on one lower machine by protocol number.

use core::marker::PhantomData;
use fictionet_core::{
    At, Demux, Down, FromIter, Holds, Number, Of, On, Outgoing, Room, Routed, Routes, SM, Source,
    Stack, Time, Up, Wake,
};
use std::collections::VecDeque;

/// What the lower machine gives up: a protocol number and one octet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Packet {
    protocol: u8,
    octet: u8,
}

impl Routed for Packet {
    fn protocol(&self) -> u8 {
        self.protocol
    }
}

const fn packet(protocol: u8, octet: u8) -> Up<Packet> {
    Up(Packet { protocol, octet })
}

/// The lower machine. It names no protocol.
#[derive(Default)]
struct Ip {
    up: VecDeque<Up<Packet>>,
    sent: Vec<(u8, u8)>,
    unclaimed: Vec<u8>,
}

impl SM<Up<Packet>> for Ip {
    fn step<I: Source<Up<Packet>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = None;
        while let Some(item) = inputs.next() {
            self.up.push_back(item);
            did = Some(now);
        }
        did
    }
}

impl Source<Up<Packet>> for Ip {
    fn next(&mut self) -> Option<Up<Packet>> {
        self.up.pop_front()
    }

    fn front(&self) -> Option<&Up<Packet>> {
        self.up.front()
    }

    fn discard(&mut self) {
        self.up.pop_front();
    }
}

impl Holds<Up<Packet>> for Ip {
    fn holds(&self) -> bool {
        !self.up.is_empty()
    }
}

impl SM<Down<Outgoing<u8>>> for Ip {
    fn step<I: Source<Down<Outgoing<u8>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = None;
        while let Some(Down(item)) = inputs.next() {
            match item {
                Outgoing::Stamped(protocol, octet) => self.sent.push((protocol, octet)),
                Outgoing::Unclaimed(protocol) => self.unclaimed.push(protocol),
            }
            did = Some(now);
        }
        did
    }
}

impl Room<Down<Outgoing<u8>>> for Ip {
    fn room(&self) -> bool {
        true
    }
}

impl Wake for Ip {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// An upper machine. It reads its items where they sit, keeps their octets,
/// and gives down the octets in `out`.
struct Proto {
    seen: Vec<Packet>,
    capacity: usize,
    out: VecDeque<u8>,
}

impl Proto {
    fn new(capacity: usize, out: &[u8]) -> Self {
        Self {
            seen: Vec::new(),
            capacity,
            out: out.iter().copied().collect(),
        }
    }

    fn octets(&self) -> Vec<u8> {
        self.seen.iter().map(|packet| packet.octet).collect()
    }
}

impl SM<Up<Packet>> for Proto {
    fn step<I: Source<Up<Packet>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = None;
        while self.seen.len() < self.capacity {
            let Some(item) = inputs.front() else {
                break;
            };
            self.seen.push(item.0);
            inputs.discard();
            did = Some(now);
        }
        did
    }
}

impl Room<Up<Packet>> for Proto {
    fn room(&self) -> bool {
        self.seen.len() < self.capacity
    }
}

impl Source<Down<u8>> for Proto {
    fn next(&mut self) -> Option<Down<u8>> {
        self.out.pop_front().map(Down)
    }
}

impl Holds<Down<u8>> for Proto {
    fn holds(&self) -> bool {
        !self.out.is_empty()
    }
}

impl Wake for Proto {
    fn wake(&self) -> Option<Time> {
        None
    }
}

fn feed(packets: &[Up<Packet>]) -> FromIter<std::vec::IntoIter<Up<Packet>>> {
    FromIter(
        packets
            .iter()
            .map(|Up(packet)| Up(*packet))
            .collect::<Vec<_>>()
            .into_iter(),
    )
}

#[test]
fn three_routes_each_take_their_own_items() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((
            On::<6, _>(Proto::new(8, &[])),
            On::<17, _>(Proto::new(8, &[])),
            On::<1, _>(Proto::new(8, &[])),
        )),
    );
    let mut inputs = feed(&[
        packet(6, 10),
        packet(17, 20),
        packet(1, 30),
        packet(6, 11),
        packet(17, 21),
    ]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    let routes = stack.upper().routes();
    assert_eq!(routes.0.0.octets(), [10, 11]);
    assert_eq!(routes.1.0.octets(), [20, 21]);
    assert_eq!(routes.2.0.octets(), [30]);
    assert!(routes.0.0.seen.iter().all(|packet| packet.protocol == 6));
    assert!(stack.lower().up.is_empty());
    assert_eq!(stack.lower().unclaimed, [] as [u8; 0]);
}

#[test]
fn an_item_no_route_claims_is_dropped_and_reported() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((
            On::<6, _>(Proto::new(8, &[])),
            On::<17, _>(Proto::new(8, &[])),
        )),
    );
    let mut inputs = feed(&[packet(6, 10), packet(99, 1), packet(17, 20), packet(47, 2)]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    let routes = stack.upper().routes();
    assert_eq!(routes.0.0.octets(), [10]);
    assert_eq!(routes.1.0.octets(), [20]);
    assert!(stack.lower().up.is_empty());
    assert_eq!(stack.lower().unclaimed, [99, 47]);
}

#[test]
fn an_item_for_a_route_with_no_room_stays_where_it_is() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((
            On::<6, _>(Proto::new(1, &[])),
            On::<17, _>(Proto::new(8, &[])),
            On::<1, _>(Proto::new(8, &[])),
        )),
    );
    let mut inputs = feed(&[packet(6, 10), packet(6, 11), packet(17, 20)]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    let routes = stack.upper().routes();
    assert_eq!(routes.0.0.octets(), [10]);
    assert_eq!(routes.1.0.octets(), [] as [u8; 0]);
    assert_eq!(
        stack.lower().up.iter().map(|Up(p)| *p).collect::<Vec<_>>(),
        [packet(6, 11).0, packet(17, 20).0]
    );
    assert_eq!(stack.lower().unclaimed, [] as [u8; 0]);
}

#[test]
fn routes_give_down_in_turn_with_their_numbers() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((
            On::<6, _>(Proto::new(8, &[1, 2])),
            On::<17, _>(Proto::new(8, &[3, 4])),
            On::<1, _>(Proto::new(8, &[5])),
        )),
    );
    assert_eq!(stack.step(Time(5), &mut feed(&[])), Some(Time(5)));
    assert_eq!(
        stack.lower().sent,
        [(6, 1), (17, 3), (1, 5), (6, 2), (17, 4)]
    );
}

struct Tcp;
impl Number for Tcp {
    const N: u8 = 6;
}
struct Udp;
impl Number for Udp {
    const N: u8 = 17;
}
struct Icmp;
impl Number for Icmp {
    const N: u8 = 1;
}

#[test]
fn the_number_as_a_constant_of_a_trait() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((
            Of(PhantomData::<Tcp>, Proto::new(8, &[1])),
            Of(PhantomData::<Udp>, Proto::new(8, &[2])),
            Of(PhantomData::<Icmp>, Proto::new(8, &[3])),
        )),
    );
    let mut inputs = feed(&[packet(1, 30), packet(17, 20), packet(6, 10), packet(2, 0)]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    let routes = stack.upper().routes();
    assert_eq!(routes.0.1.octets(), [10]);
    assert_eq!(routes.1.1.octets(), [20]);
    assert_eq!(routes.2.1.octets(), [30]);
    assert_eq!(stack.lower().unclaimed, [2]);
    assert_eq!(stack.lower().sent, [(6, 1), (17, 2), (1, 3)]);
}

#[test]
fn the_number_as_a_field() {
    let route = |number, octet| At {
        number,
        machine: Proto::new(8, &[octet]),
    };
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((route(6, 1), route(17, 2), route(1, 3))),
    );
    let mut inputs = feed(&[packet(1, 30), packet(17, 20), packet(6, 10), packet(2, 0)]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    let routes = stack.upper().routes();
    assert_eq!(routes.0.machine.octets(), [10]);
    assert_eq!(routes.1.machine.octets(), [20]);
    assert_eq!(routes.2.machine.octets(), [30]);
    assert_eq!(stack.lower().unclaimed, [2]);
    assert_eq!(stack.lower().sent, [(6, 1), (17, 2), (1, 3)]);
}

#[test]
fn three_routes_nested_in_pairs() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((
            On::<6, _>(Proto::new(8, &[1, 2])),
            (
                On::<17, _>(Proto::new(8, &[3])),
                On::<1, _>(Proto::new(8, &[5])),
            ),
        )),
    );
    let mut inputs = feed(&[packet(1, 30), packet(17, 20), packet(6, 10), packet(2, 0)]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    let routes = stack.upper().routes();
    assert_eq!(routes.0.0.octets(), [10]);
    assert_eq!(routes.1.0.0.octets(), [20]);
    assert_eq!(routes.1.1.0.octets(), [30]);
    assert_eq!(stack.lower().unclaimed, [2]);
    assert_eq!(stack.lower().sent, [(6, 1), (17, 3), (1, 5), (6, 2)]);
}

/// The numbers, named once.
type TcpOn<M> = On<6, M>;
type UdpOn<M> = On<17, M>;
type IcmpOn<M> = On<1, M>;

/// A stack whose two machines pass items as they are: `X` up, `Y` down.
type Layers<L, U, X, Y> = Stack<L, U, fictionet_core::Convert<X, X, Y, Y>>;

/// The routes as a tuple, written as `number => machine`.
macro_rules! routes {
    ($($number:literal => $machine:expr),+ $(,)?) => {
        ($(On::<$number, _>($machine)),+)
    };
}

/// The type of `routes!`.
macro_rules! Routes {
    ($($number:literal => $machine:ty),+ $(,)?) => {
        ($(On<$number, $machine>),+)
    };
}

/// Whether a demux of any routes holds an item to give down. `Routes` is
/// the one bound a function over any demux needs.
fn holds_any<R: Routes<Packet, u8>>(demux: &Demux<R>) -> bool {
    Holds::<Down<Outgoing<u8>>>::holds(demux)
}

/// Three ways to write one type: aliases, a macro, and in full.
#[test]
#[allow(
    clippy::type_complexity,
    reason = "the test writes the type of a three-route stack out, to compare its spellings"
)]
fn shorter_names_for_the_same_type() {
    let aliases: Layers<
        Ip,
        Demux<(TcpOn<Proto>, UdpOn<Proto>, IcmpOn<Proto>)>,
        Packet,
        Outgoing<u8>,
    > = Stack::new(
        Ip::default(),
        Demux::new(routes![
            6 => Proto::new(8, &[]),
            17 => Proto::new(8, &[]),
            1 => Proto::new(8, &[]),
        ]),
    );
    let with_macro: Layers<
        Ip,
        Demux<Routes![6 => Proto, 17 => Proto, 1 => Proto]>,
        Packet,
        Outgoing<u8>,
    > = aliases;
    let mut in_full: Stack<
        Ip,
        Demux<(On<6, Proto>, On<17, Proto>, On<1, Proto>)>,
        fictionet_core::Convert<Packet, Packet, Outgoing<u8>, Outgoing<u8>>,
    > = with_macro;
    assert!(!holds_any(in_full.upper()));
    let mut inputs = feed(&[packet(17, 20)]);
    assert_eq!(in_full.step(Time(5), &mut inputs), Some(Time(5)));
    assert_eq!(in_full.upper().routes().1.0.octets(), [20]);
}

/// The spin: the item at the front is for a route with no room, and another
/// route has room. The stack must not say it has work now, since a step
/// moves nothing.
#[test]
fn a_full_route_at_the_front_is_not_work_to_do_now() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((
            On::<6, _>(Proto::new(1, &[])),
            On::<17, _>(Proto::new(8, &[])),
            On::<1, _>(Proto::new(8, &[])),
        )),
    );
    let mut inputs = feed(&[packet(6, 10), packet(6, 11), packet(17, 20)]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    // Route 6 is full, its second item is at the front, route 17 has room.
    assert_eq!(Wake::wake(&stack), None);
    // A step now does nothing.
    assert_eq!(stack.step(Time(6), &mut feed(&[])), None);
}

/// An upper machine that moves its items out with `next`, as the TCP and
/// UDP engines do. It takes every item it is given.
#[derive(Default)]
struct Pulls {
    seen: Vec<Packet>,
}

impl SM<Up<Packet>> for Pulls {
    fn step<I: Source<Up<Packet>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = None;
        while let Some(Up(item)) = inputs.next() {
            self.seen.push(item);
            did = Some(now);
        }
        did
    }
}

impl Room<Up<Packet>> for Pulls {
    fn room(&self) -> bool {
        true
    }
}

impl Source<Down<u8>> for Pulls {
    fn next(&mut self) -> Option<Down<u8>> {
        None
    }
}

impl Holds<Down<u8>> for Pulls {
    fn holds(&self) -> bool {
        false
    }
}

impl Wake for Pulls {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// A route that pulls with `next` is given each of its items, one per
/// offer, and never another route's.
#[test]
fn a_route_that_pulls_gets_its_items_and_no_others() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((On::<6, _>(Pulls::default()), On::<17, _>(Pulls::default()))),
    );
    let mut inputs = feed(&[packet(6, 10), packet(17, 20), packet(6, 11), packet(17, 21)]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    let routes = stack.upper().routes();
    assert_eq!(routes.0.0.seen, [packet(6, 10).0, packet(6, 11).0]);
    assert_eq!(routes.1.0.seen, [packet(17, 20).0, packet(17, 21).0]);
    assert!(stack.lower().up.is_empty());
}

/// Two routes on one number: the first claims every item with it.
#[test]
fn the_first_route_on_a_number_claims_it() {
    let mut stack = Stack::new(
        Ip::default(),
        Demux::new((On::<6, _>(Pulls::default()), On::<6, _>(Pulls::default()))),
    );
    let mut inputs = feed(&[packet(6, 10), packet(6, 11)]);
    assert_eq!(stack.step(Time(5), &mut inputs), Some(Time(5)));
    let routes = stack.upper().routes();
    assert_eq!(routes.0.0.seen, [packet(6, 10).0, packet(6, 11).0]);
    assert_eq!(routes.1.0.seen, [] as [Packet; 0]);
}
