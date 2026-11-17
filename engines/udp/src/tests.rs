use super::*;
use std::vec::Vec;

struct Host;

const HERE: Address = Address::V4(0xc000_0201);
const THERE: Address = Address::V4(0xc633_6402);

impl Ip for Host {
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
        id: None,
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

fn arrive(udp: &mut Engine, source: Address, destination: Address, bytes: Vec<u8>) {
    let datagram = Datagram {
        source,
        destination,
        specific_destination: destination,
        bytes,
        options: Vec::new(),
        tos: 0,
        reply_allowed: true,
        directed_broadcast: false,
    };
    let mut one = fictionet_core::FromIter(std::iter::once(IpInput::Datagram(datagram)));
    SM::<IpInput<Vec<u8>>>::step(udp, Time(0), &mut one);
}

#[test]
fn diagnostic_counts_wrap_without_blocking_or_changing_other_reasons() {
    let mut udp = engine();
    udp.drops[DropReason::FamilyMismatch.index()] = u64::MAX;
    udp.drops[DropReason::BadChecksum.index()] = 7;

    arrive(&mut udp, Address::V6(1), HERE, Vec::new());

    assert_eq!(udp.drops(DropReason::FamilyMismatch), 0);
    assert_eq!(udp.drops(DropReason::BadChecksum), 7);
    assert!(Source::<Answer>::next(&mut udp).is_none());
    assert!(Source::<IpOutput<Vec<u8>>>::next(&mut udp).is_none());

    arrive(&mut udp, Address::V6(1), HERE, Vec::new());
    assert_eq!(udp.drops(DropReason::FamilyMismatch), 1);
    assert_eq!(udp.drops(DropReason::BadChecksum), 7);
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
    arrive(&mut b, source, destination, bytes.clone());
    match b.read(&to) {
        Some(Delivery::Datagram(r)) => {
            assert_eq!(&r.bytes[r.data.start..r.data.end], b"abc");
            assert!(r.checksummed && r.source_port == from.port);
        }
        _ => panic!("the datagram is delivered"),
    }
    let mut bad = bytes;
    bad[9] ^= 1;
    arrive(&mut b, source, destination, bad);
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
        arrive(&mut b, source, destination, bytes);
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
        arrive(&mut b, source, destination, bytes);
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
