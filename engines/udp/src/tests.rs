use super::*;
use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up, Wake};
use std::vec::Vec;

struct Host;

const HERE: Address = Address::V4(0xc000_0201);
const THERE: Address = Address::V4(0xc633_6402);

impl Ip for Host {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        address.same(&HERE)
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        if remote.is_v4() { Some(HERE) } else { None }
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (65535, 1500)
    }
}

type Engine = Udp<Host, Vec<u8>, 2, 5>;

/// The settings `engine` builds with.
const fn config() -> Config {
    Config {
        receive_buffer: 32,
        report_capacity: 1,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: true,
        require_checksum: false,
    }
}

fn engine() -> Engine {
    Udp::new(config(), Host, &mut Stream::new([1; 32])).expect("valid settings")
}

fn command(udp: &mut Engine, c: Command<Vec<u8>>) -> Option<Answer> {
    let mut one = fictionet_core::FromIter(std::iter::once(Down(c)));
    SM::<Down<Command<Vec<u8>>>>::step(udp, Time(0), &mut one);
    answer(udp)
}

/// The answer waiting, if any, pulled from the upward source. An answer
/// goes up before any delivery, so a delivery here is a fault.
fn answer<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize>(
    udp: &mut Udp<P, B, N, M>,
) -> Option<Answer> {
    if udp.answer.is_none() {
        return None;
    }
    match Source::<Up<HostUp<B>>>::next(udp) {
        Some(Up(HostUp::Answer(a))) => Some(a),
        Some(Up(HostUp::Delivery { .. })) => panic!("a delivery went up before the answer"),
        None => None,
    }
}

/// The next request for IP, if any.
fn to_ip<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize>(
    udp: &mut Udp<P, B, N, M>,
) -> Option<IpOutput<B>> {
    Source::<Down<IpOutput<B>>>::next(udp).map(|Down(o)| o)
}

fn bind(udp: &mut Engine, port: u16) -> Result<Binding, BindError> {
    match command(
        udp,
        Command::Bind {
            address: None,
            port,
        },
    ) {
        Some(Answer::Bound { result, .. }) => result,
        _ => panic!("a bind is answered"),
    }
}

fn send(from: Binding, to: Address, port: u16, data: &[u8]) -> Command<Vec<u8>> {
    Command::Send(Send {
        binding: from,
        source: None,
        destination: to,
        destination_port: port,
        payload: data.to_vec(),
        options: Vec::new(),
        ttl: None,
        tos: None,
        dont_fragment: false,
        checksum: true,
    })
}

fn wire(udp: &mut Engine) -> (Address, Address, Vec<u8>) {
    match to_ip(udp) {
        Some(IpOutput::Send(o)) => {
            let mut bytes = o.header.to_vec();
            bytes.extend_from_slice(&o.payload);
            (o.source, o.destination, bytes)
        }
        _ => panic!("a send goes to IP"),
    }
}

fn datagram(source: Address, destination: Address, bytes: Vec<u8>) -> Datagram<Vec<u8>> {
    Datagram {
        source,
        destination,
        specific_destination: destination,
        bytes,
        options: Vec::new(),
        tos: 0,
        reply_allowed: true,
        directed_broadcast: false,
    }
}

/// Hands IP's datagram to the engine and takes the verdict on it.
fn arrive(
    udp: &mut Engine,
    source: Address,
    destination: Address,
    bytes: Vec<u8>,
) -> IpOutput<Vec<u8>> {
    let input = Up(IpInput::Datagram(datagram(source, destination, bytes)));
    let mut one = fictionet_core::FromIter(std::iter::once(input));
    assert!(SM::<Up<IpInput<Vec<u8>>>>::step(udp, Time(0), &mut one).is_some());
    to_ip(udp).expect("a verdict on every datagram")
}

/// A datagram the engine keeps or drops is released.
fn released(verdict: &IpOutput<Vec<u8>>) -> bool {
    matches!(verdict, IpOutput::Release)
}

#[test]
fn diagnostic_counts_wrap_without_blocking_or_changing_other_reasons() {
    let mut udp = engine();
    udp.drops[DropReason::FamilyMismatch as usize] = u64::MAX;
    udp.drops[DropReason::BadChecksum as usize] = 7;

    assert!(released(&arrive(
        &mut udp,
        Address::V6(1),
        HERE,
        Vec::new()
    )));

    assert_eq!(udp.drops(DropReason::FamilyMismatch), 0);
    assert_eq!(udp.drops(DropReason::BadChecksum), 7);
    assert!(answer(&mut udp).is_none());
    assert!(to_ip(&mut udp).is_none());

    assert!(released(&arrive(
        &mut udp,
        Address::V6(1),
        HERE,
        Vec::new()
    )));
    assert_eq!(udp.drops(DropReason::FamilyMismatch), 1);
    assert_eq!(udp.drops(DropReason::BadChecksum), 7);
}

#[test]
fn each_datagram_has_one_verdict_and_the_next_waits_for_it() {
    let mut a = engine();
    let mut b = engine();
    let from = bind(&mut a, 7).expect("a free port");
    let to = bind(&mut b, 9).expect("a free port");
    let mut wires = Vec::new();
    for port in [10, 9] {
        assert!(matches!(
            command(&mut a, send(from, THERE, port, b"abc")),
            Some(Answer::Sent(Ok(_)))
        ));
        wires.push(wire(&mut a));
    }
    let mut inputs = fictionet_core::FromIter(
        wires
            .into_iter()
            .map(|(source, destination, bytes)| {
                Up(IpInput::Datagram(datagram(source, destination, bytes)))
            })
            .collect::<Vec<_>>()
            .into_iter()
            .peekable(),
    );
    // The first datagram is for no binding: its verdict is a Port
    // Unreachable request for it, and the second stays with IP meanwhile.
    assert!(SM::<Up<IpInput<Vec<u8>>>>::step(&mut b, Time(0), &mut inputs).is_some());
    assert!(SM::<Up<IpInput<Vec<u8>>>>::step(&mut b, Time(0), &mut inputs).is_none());
    assert!(inputs.0.peek().is_some());
    assert!(!Room::<Up<IpInput<Vec<u8>>>>::room(&b));
    assert!(Holds::<Down<IpOutput<Vec<u8>>>>::holds(&b));
    assert!(b.read(&to).is_none());
    match to_ip(&mut b) {
        Some(IpOutput::PortUnreachable(p)) => assert_eq!(p.bytes[2..4], [0, 10]),
        _ => panic!("a Port Unreachable request for the first datagram"),
    }
    assert!(to_ip(&mut b).is_none());
    assert!(Room::<Up<IpInput<Vec<u8>>>>::room(&b));
    // Its verdict taken, the engine takes the second and releases it.
    assert!(SM::<Up<IpInput<Vec<u8>>>>::step(&mut b, Time(0), &mut inputs).is_some());
    assert!(inputs.0.peek().is_none());
    assert!(released(&to_ip(&mut b).expect("a verdict")));
    assert!(matches!(b.read(&to), Some(Delivery::Datagram(_))));
}

#[test]
fn a_sent_datagram_checks_with_another_stack_and_is_received() {
    let mut a = engine();
    let mut b = engine();
    let from = bind(&mut a, 0).expect("an ephemeral port");
    let to = bind(&mut b, 53).expect("a free port");
    assert!(matches!(
        command(&mut a, send(from, THERE, 53, b"abc")),
        Some(Answer::Sent(Ok(_)))
    ));
    let (source, destination, bytes) = wire(&mut a);
    let [s0, s1, s2, s3] = 0xc000_0201u32.to_be_bytes();
    let [d0, d1, d2, d3] = 0xc633_6402u32.to_be_bytes();
    let theirs = etherparse::UdpHeaderSlice::from_slice(&bytes).expect("a header");
    let expected = theirs
        .to_header()
        .calc_checksum_ipv4_raw([s0, s1, s2, s3], [d0, d1, d2, d3], &bytes[8..])
        .expect("fits");
    assert_eq!(theirs.checksum(), expected);
    assert!(released(&arrive(
        &mut b,
        source,
        destination,
        bytes.clone()
    )));
    match b.read(&to) {
        Some(Delivery::Datagram(r)) => {
            assert_eq!(&r.bytes[r.data.start..r.data.end], b"abc");
            assert!(r.checksummed && r.source_port == from.port);
        }
        _ => panic!("the datagram is delivered"),
    }
    let mut bad = bytes;
    bad[9] ^= 1;
    assert!(released(&arrive(&mut b, source, destination, bad)));
    assert!(b.read(&to).is_none());
    assert_eq!(b.drops(DropReason::BadChecksum), 1);
}

#[test]
fn a_full_binding_drops_and_a_full_table_refuses() {
    let mut a = engine();
    let mut b = engine();
    let from = bind(&mut a, 7).expect("a free port");
    let to = bind(&mut b, 9).expect("a free port");
    assert_eq!(bind(&mut b, 9), Err(BindError::InUse));
    assert!(bind(&mut b, 10).is_ok());
    assert_eq!(bind(&mut b, 11), Err(BindError::NoRoom));
    for _ in 0..3 {
        assert!(matches!(
            command(&mut a, send(from, THERE, 9, &[1; 8])),
            Some(Answer::Sent(Ok(_)))
        ));
        let (source, destination, bytes) = wire(&mut a);
        assert!(released(&arrive(&mut b, source, destination, bytes)));
    }
    assert_eq!(b.drops(DropReason::Full), 1);
    assert!(b.read(&to).is_some() && b.read(&to).is_some() && b.read(&to).is_none());
}

/// Offers IP's ICMP error to `udp`; whether the step took it.
fn icmp(udp: &mut Engine, kind: u8, port: u16) -> bool {
    let [p0, p1] = port.to_be_bytes();
    let error = IcmpError {
        sender: THERE,
        destination: HERE,
        options: Vec::new(),
        kind,
        code: 3,
        rest: [0; 4],
        original_header: Vec::new(),
        local_address: HERE,
        remote: THERE,
        quoted: [p0, p1, 0, 53, 0, 8, 0, 0].to_vec(),
    };
    let mut one = fictionet_core::FromIter(std::iter::once(Up(IpInput::Icmp(error))));
    SM::<Up<IpInput<Vec<u8>>>>::step(udp, Time(0), &mut one).is_some()
}

#[test]
fn an_icmp_error_is_kept_when_the_data_queue_is_full_and_source_quench_is_not() {
    let mut a = engine();
    let mut b = engine();
    let from = bind(&mut a, 7).expect("a free port");
    let to = bind(&mut b, 9).expect("a free port");
    for _ in 0..2 {
        assert!(matches!(
            command(&mut a, send(from, THERE, 9, &[1; 8])),
            Some(Answer::Sent(Ok(_)))
        ));
        let (source, destination, bytes) = wire(&mut a);
        assert!(released(&arrive(&mut b, source, destination, bytes)));
    }
    assert!(icmp(&mut b, 4, 9));
    assert_eq!(b.drops(DropReason::SourceQuench), 1);
    assert!(icmp(&mut b, 3, 9));
    // The binding's one report slot is full: the next error stays with IP,
    // and nothing is discarded (RFC 1122 4.1.3.3).
    assert!(!Room::<Up<IpInput<Vec<u8>>>>::room(&b));
    assert!(!icmp(&mut b, 3, 9));
    assert_eq!(b.drops(DropReason::Full), 0);
    assert!(matches!(b.read(&to), Some(Delivery::Datagram(_))));
    assert!(matches!(b.read(&to), Some(Delivery::Datagram(_))));
    assert!(!Room::<Up<IpInput<Vec<u8>>>>::room(&b));
    assert!(matches!(b.read(&to), Some(Delivery::IcmpError(r)) if r.local_port == 9));
    assert!(b.read(&to).is_none());
    // Reading the report frees the room, and the next error is taken.
    assert!(Room::<Up<IpInput<Vec<u8>>>>::room(&b));
    assert!(icmp(&mut b, 3, 9));
    assert!(matches!(b.read(&to), Some(Delivery::IcmpError(r)) if r.local_port == 9));
}

#[test]
fn unbinding_a_full_binding_gives_the_room_back() {
    let mut b = engine();
    let to = bind(&mut b, 9).expect("a free port");
    assert!(icmp(&mut b, 3, 9));
    assert!(!Room::<Up<IpInput<Vec<u8>>>>::room(&b));
    assert!(command(&mut b, Command::Unbind(to)).is_none());
    assert!(Room::<Up<IpInput<Vec<u8>>>>::room(&b));
}

/// RFC 8200 8.1: an IPv6 datagram with a zero Checksum field is counted as
/// that, even when its Length is also wrong.
#[test]
fn an_ipv6_zero_checksum_is_counted_whatever_else_is_wrong() {
    let mut b = engine();
    let here = Address::V6(1);
    let there = Address::V6(2);
    // Length 4, below the minimum of eight, and a zero checksum.
    let bytes = [0, 7, 0, 9, 0, 4, 0, 0].to_vec();
    assert!(released(&arrive(&mut b, there, here, bytes)));
    assert_eq!(b.drops(DropReason::Ipv6ZeroChecksum), 1);
    assert_eq!(b.drops(DropReason::BadLength), 0);
}

/// What a test sees of a delivery: a datagram's ports and data, or an ICMP
/// report's type and local port.
fn seen(d: &Delivery<Vec<u8>>) -> (u8, u16, Vec<u8>) {
    match d {
        Delivery::Datagram(r) => (0, r.source_port, r.bytes[r.data.start..r.data.end].to_vec()),
        Delivery::IcmpError(r) => (r.error.kind, r.local_port, Vec::new()),
    }
}

/// `read_with` sees, in order, what `read` hands out, frees the same room,
/// and leaves nothing once the deliveries are gone.
#[test]
fn reading_in_place_sees_what_read_hands_out() {
    let mut a = engine();
    let mut one = engine();
    let mut two = engine();
    let from = bind(&mut a, 7).expect("a free port");
    let to = bind(&mut one, 9).expect("a free port");
    assert_eq!(bind(&mut two, 9), Ok(to));
    for round in 0..3u8 {
        for data in [&[round; 5][..], &[round, 1][..]] {
            assert!(matches!(
                command(&mut a, send(from, THERE, 9, data)),
                Some(Answer::Sent(Ok(_)))
            ));
            let (source, destination, bytes) = wire(&mut a);
            let first = arrive(&mut one, source, destination, bytes.clone());
            let second = arrive(&mut two, source, destination, bytes);
            assert_eq!(released(&first), released(&second));
        }
        assert!(icmp(&mut one, 3, 9));
        assert!(icmp(&mut two, 3, 9));
        assert_eq!(one.drops(DropReason::Full), two.drops(DropReason::Full));
        for _ in 0..4 {
            let taken = one.read(&to).map(|d| seen(&d));
            assert_eq!(two.read_with(&to, seen), taken);
        }
    }
}

#[test]
fn unbinding_empties_its_row_in_place_and_leaves_the_others() {
    let mut a = engine();
    let mut b = engine();
    let from = bind(&mut a, 7).expect("a free port");
    let first = bind(&mut b, 9).expect("a free port");
    let second = bind(&mut b, 10).expect("a free port");
    for port in [9, 9, 10] {
        assert!(matches!(
            command(&mut a, send(from, THERE, port, &[1; 8])),
            Some(Answer::Sent(Ok(_)))
        ));
        let (source, destination, bytes) = wire(&mut a);
        assert!(released(&arrive(&mut b, source, destination, bytes)));
    }
    assert!(command(&mut b, Command::Unbind(first)).is_none());
    assert!(b.read(&first).is_none());
    let third = bind(&mut b, 11).expect("the freed row");
    assert!(b.read(&third).is_none());
    assert!(matches!(b.read(&second), Some(Delivery::Datagram(_))));
    assert!(b.read(&second).is_none());
}

/// An IP view with one address, as a DHCP client holds it.
struct Lease(Address);

impl Ip for Lease {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        address.same(&self.0)
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        if remote.is_v4() == self.0.is_v4() {
            Some(self.0)
        } else {
            None
        }
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (65535, 1500)
    }
}

#[test]
fn a_withdrawn_address_sends_nothing_more_and_a_new_one_is_used() {
    let next = Address::V4(0xc000_0202);
    let mut udp: Udp<Lease, Vec<u8>, 2, 5> =
        Udp::new(config(), Lease(HERE), &mut Stream::new([1; 32])).expect("valid");
    let call = |udp: &mut Udp<Lease, Vec<u8>, 2, 5>, c: Command<Vec<u8>>| {
        let mut one = fictionet_core::FromIter(std::iter::once(Down(c)));
        SM::<Down<Command<Vec<u8>>>>::step(udp, Time(0), &mut one);
        answer(udp)
    };
    let Some(Answer::Bound {
        result: Ok(any), ..
    }) = call(
        &mut udp,
        Command::Bind {
            address: None,
            port: 7,
        },
    )
    else {
        panic!("wildcard binding");
    };
    let Some(Answer::Bound {
        result: Ok(named), ..
    }) = call(
        &mut udp,
        Command::Bind {
            address: Some(HERE),
            port: 8,
        },
    )
    else {
        panic!("named binding");
    };
    let mut held = send(named, THERE, 53, b"kept");
    if let Command::Send(c) = &mut held {
        c.destination = HERE;
        c.destination_port = 7;
    }
    assert!(matches!(call(&mut udp, held), Some(Answer::Sent(Ok(a))) if a == HERE));
    loop_back(&mut udp);
    assert!(matches!(
        call(&mut udp, send(any, THERE, 53, b"late")),
        Some(Answer::Sent(Ok(a))) if a == HERE
    ));

    udp.set_ip(Lease(next));

    assert!(to_ip(&mut udp).is_none());
    assert_eq!(udp.drops(DropReason::SourceWithdrawn), 1);
    assert!(matches!(
        call(&mut udp, Command::SourceAddress { remote: THERE, tos: 0 }),
        Some(Answer::Source { result: Some(a), .. }) if a == next
    ));
    assert!(matches!(
        call(&mut udp, send(named, THERE, 53, b"old")),
        Some(Answer::Sent(Err(SendError::SourceNotLocal)))
    ));
    assert!(matches!(
        call(&mut udp, send(any, THERE, 53, b"new")),
        Some(Answer::Sent(Ok(a))) if a == next
    ));
    assert!(matches!(
        to_ip(&mut udp),
        Some(IpOutput::Send(o)) if o.source == next
    ));
    assert!(matches!(udp.read(&any), Some(Delivery::Datagram(r)) if r.source_port == 8));
}

fn loop_back(udp: &mut Udp<Lease, Vec<u8>, 2, 5>) {
    let Some(IpOutput::Send(outgoing)) = to_ip(udp) else {
        panic!("a send goes to IP");
    };
    let mut looped = outgoing.header.to_vec();
    looped.extend_from_slice(&outgoing.payload);
    let datagram = Datagram {
        source: HERE,
        destination: HERE,
        specific_destination: HERE,
        bytes: looped,
        options: Vec::new(),
        tos: 0,
        reply_allowed: true,
        directed_broadcast: false,
    };
    let mut one = fictionet_core::FromIter(std::iter::once(Up(IpInput::Datagram(datagram))));
    assert!(SM::<Up<IpInput<Vec<u8>>>>::step(udp, Time(0), &mut one).is_some());
    assert!(matches!(to_ip(udp), Some(IpOutput::Release)));
}

/// The octets of one block of a pool of fixed blocks: however few octets a
/// handle shows, it keeps its whole block alive.
const BLOCK: usize = 2048;

#[derive(Clone)]
struct Block {
    block: std::rc::Rc<[u8; BLOCK]>,
    len: usize,
}

impl AsRef<[u8]> for Block {
    fn as_ref(&self) -> &[u8] {
        &self.block[..self.len]
    }
}

#[test]
fn the_receive_budget_counts_the_udp_length_and_the_block_moves_whole() {
    let config = Config {
        receive_buffer: 120,
        report_capacity: 1,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: false,
        require_checksum: false,
    };
    let mut udp: Udp<Host, Block, 2, 16> =
        Udp::new(config, Host, &mut Stream::new([1; 32])).expect("valid");
    let mut one = fictionet_core::FromIter(std::iter::once(Down(Command::Bind {
        address: None,
        port: 9,
    })));
    SM::<Down<Command<Block>>>::step(&mut udp, Time(0), &mut one);
    let Some(Answer::Bound { result: Ok(to), .. }) = answer(&mut udp) else {
        panic!("bound");
    };
    // A UDP Length of 60 in 100 octets IP handed up, in a block of 2048.
    let mut octets = [0u8; BLOCK];
    octets[..8].copy_from_slice(&[0, 7, 0, 9, 0, 60, 0, 0]);
    let block = std::rc::Rc::new(octets);
    for _ in 0..3 {
        let datagram = Datagram {
            source: THERE,
            destination: HERE,
            specific_destination: HERE,
            bytes: Block {
                block: block.clone(),
                len: 100,
            },
            options: Block {
                block: block.clone(),
                len: 0,
            },
            tos: 0,
            reply_allowed: true,
            directed_broadcast: false,
        };
        let mut one = fictionet_core::FromIter(std::iter::once(Up(IpInput::Datagram(datagram))));
        assert!(SM::<Up<IpInput<Block>>>::step(&mut udp, Time(0), &mut one).is_some());
        assert!(matches!(to_ip(&mut udp), Some(IpOutput::Release)));
    }
    // Two UDP Lengths fit the budget of 120; two visible lengths would not.
    assert_eq!(udp.drops(DropReason::Full), 1);
    for _ in 0..2 {
        match udp.read(&to) {
            Some(Delivery::Datagram(r)) => {
                assert!(std::rc::Rc::ptr_eq(&r.bytes.block, &block));
                assert_eq!((r.data.start, r.data.end, r.bytes.len), (8, 60, 100));
            }
            _ => panic!("delivered"),
        }
    }
    assert!(udp.read(&to).is_none());
}

/// A datagram for `port` with no checksum and one data octet, `tag`.
fn datagram_to(port: u16, tag: u8) -> Vec<u8> {
    let [high, low] = port.to_be_bytes();
    std::vec![0, 7, high, low, 0, 9, 0, 0, tag]
}

/// The binding and data octet of the next delivery going up.
fn delivered(udp: &mut Engine) -> Option<(u16, u8)> {
    match Source::<Up<HostUp<Vec<u8>>>>::next(udp) {
        Some(Up(HostUp::Delivery {
            binding,
            delivery: Delivery::Datagram(r),
        })) => Some((binding.port, r.bytes[r.data.start])),
        Some(_) => panic!("only datagrams wait"),
        None => None,
    }
}

#[test]
fn deliveries_go_up_with_their_binding_and_the_bindings_take_turns() {
    let mut udp = engine();
    let first = bind(&mut udp, 7000).expect("free");
    let second = bind(&mut udp, 7001).expect("free");
    arrive(&mut udp, THERE, HERE, datagram_to(first.port, 1));
    arrive(&mut udp, THERE, HERE, datagram_to(first.port, 2));
    arrive(&mut udp, THERE, HERE, datagram_to(second.port, 3));
    arrive(&mut udp, THERE, HERE, datagram_to(second.port, 4));
    assert!(Holds::<Up<HostUp<Vec<u8>>>>::holds(&udp));
    assert_eq!(delivered(&mut udp), Some((7000, 1)));
    assert_eq!(delivered(&mut udp), Some((7001, 3)));
    assert_eq!(delivered(&mut udp), Some((7000, 2)));
    assert_eq!(delivered(&mut udp), Some((7001, 4)));
    assert_eq!(delivered(&mut udp), None);
    assert!(!Holds::<Up<HostUp<Vec<u8>>>>::holds(&udp));
    assert!(udp.read(&first).is_none());
}

#[test]
fn a_waiting_answer_or_request_closes_the_room_for_commands() {
    let mut udp = engine();
    assert!(Room::<Down<Command<Vec<u8>>>>::room(&udp));
    let mut one = fictionet_core::FromIter(std::iter::once(Down(Command::Bind {
        address: None,
        port: 7000,
    })));
    assert_eq!(
        SM::<Down<Command<Vec<u8>>>>::step(&mut udp, Time(5), &mut one),
        Some(Time(5))
    );
    assert!(!Room::<Down<Command<Vec<u8>>>>::room(&udp));
    assert!(Holds::<Up<HostUp<Vec<u8>>>>::holds(&udp));
    let Some(Answer::Bound {
        result: Ok(from), ..
    }) = answer(&mut udp)
    else {
        panic!("bound");
    };
    assert!(Room::<Down<Command<Vec<u8>>>>::room(&udp));
    assert!(command(&mut udp, send(from, THERE, 9, b"x")).is_some());
    assert!(!Room::<Down<Command<Vec<u8>>>>::room(&udp));
    assert!(Holds::<Down<IpOutput<Vec<u8>>>>::holds(&udp));
    let mut more = fictionet_core::FromIter(std::iter::once(Down(Command::Unbind(from))));
    assert_eq!(
        SM::<Down<Command<Vec<u8>>>>::step(&mut udp, Time(6), &mut more),
        None
    );
    assert!(wire(&mut udp).2.ends_with(b"x"));
    assert!(!Holds::<Down<IpOutput<Vec<u8>>>>::holds(&udp));
    assert!(Room::<Down<Command<Vec<u8>>>>::room(&udp));
    assert_eq!(Wake::wake(&udp), None);
}
