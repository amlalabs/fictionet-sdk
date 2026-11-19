use super::*;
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

fn engine() -> Engine {
    let config = Config {
        receive_buffer: 32,
        report_capacity: 1,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: true,
        require_checksum: false,
    };
    Udp::new(config, Host).expect("valid settings")
}

fn command(udp: &mut Engine, c: Command<Vec<u8>>) -> Option<Answer> {
    let mut one = fictionet_core::FromIter(std::iter::once(c));
    SM::<Command<Vec<u8>>>::step(udp, Time(0), &mut one);
    Source::<Answer>::next(udp)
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
    match Source::<IpOutput<Vec<u8>>>::next(udp) {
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
    let input = IpInput::Datagram(datagram(source, destination, bytes));
    let mut one = fictionet_core::FromIter(std::iter::once(input));
    assert!(SM::<IpInput<Vec<u8>>>::step(udp, Time(0), &mut one).is_some());
    Source::<IpOutput<Vec<u8>>>::next(udp).expect("a verdict on every datagram")
}

/// A datagram the engine keeps or drops is released.
fn released(verdict: &IpOutput<Vec<u8>>) -> bool {
    matches!(verdict, IpOutput::Release)
}

#[test]
fn diagnostic_counts_wrap_without_blocking_or_changing_other_reasons() {
    let mut udp = engine();
    udp.drops[DropReason::FamilyMismatch.index()] = u64::MAX;
    udp.drops[DropReason::BadChecksum.index()] = 7;

    assert!(released(&arrive(
        &mut udp,
        Address::V6(1),
        HERE,
        Vec::new()
    )));

    assert_eq!(udp.drops(DropReason::FamilyMismatch), 0);
    assert_eq!(udp.drops(DropReason::BadChecksum), 7);
    assert!(Source::<Answer>::next(&mut udp).is_none());
    assert!(Source::<IpOutput<Vec<u8>>>::next(&mut udp).is_none());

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
                IpInput::Datagram(datagram(source, destination, bytes))
            })
            .collect::<Vec<_>>()
            .into_iter()
            .peekable(),
    );
    // The first datagram is for no binding: its verdict is a Port
    // Unreachable request for it, and the second stays with IP meanwhile.
    assert!(SM::<IpInput<Vec<u8>>>::step(&mut b, Time(0), &mut inputs).is_some());
    assert!(SM::<IpInput<Vec<u8>>>::step(&mut b, Time(0), &mut inputs).is_none());
    assert!(inputs.0.peek().is_some());
    assert!(b.read(&to).is_none());
    match Source::<IpOutput<Vec<u8>>>::next(&mut b) {
        Some(IpOutput::PortUnreachable(p)) => assert_eq!(p.bytes[2..4], [0, 10]),
        _ => panic!("a Port Unreachable request for the first datagram"),
    }
    assert!(Source::<IpOutput<Vec<u8>>>::next(&mut b).is_none());
    // Its verdict taken, the engine takes the second and releases it.
    assert!(SM::<IpInput<Vec<u8>>>::step(&mut b, Time(0), &mut inputs).is_some());
    assert!(inputs.0.peek().is_none());
    assert!(released(
        &Source::<IpOutput<Vec<u8>>>::next(&mut b).expect("a verdict")
    ));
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

fn icmp(udp: &mut Engine, kind: u8, port: u16) {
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
    let mut one = fictionet_core::FromIter(std::iter::once(IpInput::Icmp(error)));
    SM::<IpInput<Vec<u8>>>::step(udp, Time(0), &mut one);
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
    icmp(&mut b, 4, 9);
    assert_eq!(b.drops(DropReason::SourceQuench), 1);
    icmp(&mut b, 3, 9);
    icmp(&mut b, 3, 9);
    assert_eq!(b.drops(DropReason::Full), 1);
    assert!(matches!(b.read(&to), Some(Delivery::Datagram(_))));
    assert!(matches!(b.read(&to), Some(Delivery::Datagram(_))));
    assert!(matches!(b.read(&to), Some(Delivery::IcmpError(r)) if r.local_port == 9));
    assert!(b.read(&to).is_none());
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
    let config = Config {
        receive_buffer: 32,
        report_capacity: 1,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: true,
        require_checksum: false,
    };
    let mut udp: Udp<Lease, Vec<u8>, 2, 5> = Udp::new(config, Lease(HERE)).expect("valid");
    let call = |udp: &mut Udp<Lease, Vec<u8>, 2, 5>, c: Command<Vec<u8>>| {
        let mut one = fictionet_core::FromIter(std::iter::once(c));
        SM::<Command<Vec<u8>>>::step(udp, Time(0), &mut one);
        Source::<Answer>::next(udp)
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

    assert!(Source::<IpOutput<Vec<u8>>>::next(&mut udp).is_none());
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
        Source::<IpOutput<Vec<u8>>>::next(&mut udp),
        Some(IpOutput::Send(o)) if o.source == next
    ));
    assert!(matches!(udp.read(&any), Some(Delivery::Datagram(r)) if r.source_port == 8));
}

fn loop_back(udp: &mut Udp<Lease, Vec<u8>, 2, 5>) {
    let Some(IpOutput::Send(outgoing)) = Source::<IpOutput<Vec<u8>>>::next(udp) else {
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
    let mut one = fictionet_core::FromIter(std::iter::once(IpInput::Datagram(datagram)));
    assert!(SM::<IpInput<Vec<u8>>>::step(udp, Time(0), &mut one).is_some());
    assert!(matches!(
        Source::<IpOutput<Vec<u8>>>::next(udp),
        Some(IpOutput::Release)
    ));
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
    let mut udp: Udp<Host, Block, 2, 16> = Udp::new(config, Host).expect("valid");
    let mut one = fictionet_core::FromIter(std::iter::once(Command::Bind {
        address: None,
        port: 9,
    }));
    SM::<Command<Block>>::step(&mut udp, Time(0), &mut one);
    let Some(Answer::Bound { result: Ok(to), .. }) = Source::<Answer>::next(&mut udp) else {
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
        let mut one = fictionet_core::FromIter(std::iter::once(IpInput::Datagram(datagram)));
        assert!(SM::<IpInput<Block>>::step(&mut udp, Time(0), &mut one).is_some());
        assert!(matches!(
            Source::<IpOutput<Block>>::next(&mut udp),
            Some(IpOutput::Release)
        ));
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
