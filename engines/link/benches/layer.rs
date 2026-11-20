//! Complete Ethernet host operations with caller-owned shared buffers.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::Emit;
use fictionet_core::{Down, FromIter, SM, Source, Time, Up};
use fictionet_engine_link::{
    Command, Config, Datagram, Host, IpAddress, Link, Next, Output, UpItem, Wire,
};
use fictionet_proto_link::{arp, ethernet, ndp};
use std::hint::black_box;
use std::rc::Rc;

type Buffer = Rc<[u8]>;
type Interface = Host<Buffer, 17, 17, 17, 34, 1, 17, 2, 1, 8208, 17, 17, 110000>;

const LOCAL: [u8; 4] = [192, 0, 2, 1];
const PEER: [u8; 4] = [192, 0, 2, 2];
const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];

fn main() {
    std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(fictionet_bench_support::main)
        .expect("start benchmark thread")
        .join()
        .expect("benchmarks succeeded");
}

fn interface() -> Box<Interface> {
    let config = Config {
        ipv4: vec![LOCAL],
        dup_addr_detect_transmits: 0,
        work_capacity: 16,
        queue_capacity: 1,
        router_capacity: 2,
        prefix_capacity: 1,
        slaac_capacity: 1,
        output_capacity: 33000,
        ..Config::default()
    };
    let mut host = Box::new(Host::new(
        Link::new(config).expect("configured storage fits"),
    ));
    while Source::<Up<UpItem<Buffer>>>::next(&mut *host).is_some() {}
    host
}

fn request() -> Buffer {
    let request = arp::Request {
        hardware: 1,
        protocol: 0x0800,
        operation: 1,
        sender_hardware: &PEER_MAC,
        sender_protocol: &PEER,
        target_hardware: &[0; 6],
        target_protocol: &LOCAL,
    };
    let mut packet = [0; 28];
    assert_eq!(
        arp::encode(&request)
            .expect("ARP request")
            .emit(&mut packet),
        (28, true)
    );
    let request = ethernet::Request {
        destination: [255; 6],
        source: PEER_MAC,
        tag: None,
        body: ethernet::Client::Typed(0x0806),
        data: &packet,
    };
    let mut bytes = [0; 60];
    assert_eq!(
        ethernet::encode(&request)
            .expect("Ethernet request")
            .emit(&mut bytes),
        (60, true)
    );
    Rc::from(bytes)
}

fn receive(host: &mut Interface, bytes: &Buffer) {
    let mut input = FromIter(core::iter::once(Up(bytes.clone())));
    assert_eq!(SM::step(host, Time(0), &mut input), Some(Time(0)));
    assert!(input.next().is_none());
}

fn take(host: &mut Interface, kind: u16) -> usize {
    let Down(wire) = Source::<Down<Wire<Buffer>>>::next(host).expect("Ethernet output");
    assert_eq!(&wire.head[..6], &PEER_MAC);
    assert_eq!(&wire.head[12..], &kind.to_be_bytes());
    if kind == 0x0806 {
        assert_eq!(&wire.content.control[6..8], &2u16.to_be_bytes());
        assert_eq!(&wire.content.control[18..24], &PEER_MAC);
        assert_eq!(&wire.content.control[24..28], &PEER);
    }
    black_box(wire).len()
}

#[divan::bench]
fn send_ipv4_resolved(bencher: Bencher) {
    let mut host = interface();
    receive(&mut host, &request());
    assert_eq!(take(&mut host, 0x0806), 60);
    let mut head = [0; 72];
    head[0] = 0x45;
    head[2..4].copy_from_slice(&1420u16.to_be_bytes());
    head[12..16].copy_from_slice(&LOCAL);
    head[16..20].copy_from_slice(&PEER);
    let command = Command::Send(Next {
        datagram: Datagram {
            head,
            head_len: 20,
            body: Rc::from([1; 1400]),
        },
        next_hop: IpAddress::V4(PEER),
    });
    let mut bytes = 0u64;
    let calls = Bench::new(bencher).steady_state().bytes(1400).run(|| {
        let host = black_box(&mut *host);
        let mut input = FromIter(core::iter::once(Down(command.clone())));
        assert_eq!(SM::step(host, Time(0), &mut input), Some(Time(0)));
        assert!(input.next().is_none());
        bytes += take(host, 0x0800) as u64;
    });
    assert_eq!(bytes, 1434 * calls, "every resolved datagram sent");
}

#[divan::bench]
fn input_arp_request(bencher: Bencher) {
    let mut host = interface();
    let request = request();
    let mut bytes = 0u64;
    let calls = Bench::new(bencher).steady_state().bytes(60).run(|| {
        let host = black_box(&mut *host);
        receive(host, black_box(&request));
        bytes += take(host, 0x0806) as u64;
    });
    assert_eq!(bytes, 60 * calls, "every request answered");
}

fn advertisement() -> Buffer {
    let mut options = [0; 32];
    for (index, option) in [
        ndp::NdOption::SourceLinkLayer(PEER_MAC),
        ndp::NdOption::Mtu(1450),
        ndp::NdOption::SourceLinkLayer(PEER_MAC),
        ndp::NdOption::Mtu(1400),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(
            ndp::PutOption::new(option, &[])
                .expect("valid option")
                .emit(&mut options[index * 8..]),
            (8, true)
        );
    }
    let envelope = ndp::Envelope {
        source: (0xfe80_u128 << 112) | 2,
        destination: ndp::ALL_NODES,
        hop_limit: 255,
        extension_length: 0,
        security_overhead: 0,
        checksum_destination: None,
    };
    let header = ndp::Header::RouterAdvertisement {
        cur_hop_limit: 64,
        managed: true,
        other: false,
        router_lifetime: 1000,
        reachable_time: 0,
        retrans_timer: 0,
    };
    let mut packet = [0; 88];
    assert_eq!(
        ndp::PutMessage::new(envelope, header, &options)
            .expect("valid advertisement")
            .emit(&mut packet[40..]),
        (48, true)
    );
    packet[0] = 0x60;
    packet[4..6].copy_from_slice(&48u16.to_be_bytes());
    packet[6] = 58;
    packet[7] = 255;
    packet[8..24].copy_from_slice(&envelope.source.to_be_bytes());
    packet[24..40].copy_from_slice(&envelope.destination.to_be_bytes());
    let request = ethernet::Request {
        destination: [0x33, 0x33, 0, 0, 0, 1],
        source: PEER_MAC,
        tag: None,
        body: ethernet::Client::Typed(0x86dd),
        data: &packet,
    };
    let mut bytes = [0; 102];
    assert_eq!(
        ethernet::encode(&request)
            .expect("Ethernet advertisement")
            .emit(&mut bytes),
        (102, true)
    );
    Rc::from(bytes)
}

fn take_configuration(host: &mut Interface) -> u64 {
    let mut count = 0;
    while let Some(Up(item)) = Source::<Up<UpItem<Buffer>>>::next(host) {
        match item {
            UpItem::Output(Output::ConfigurationFlags(true, false)) => {}
            UpItem::Output(Output::Parameters(64, 1400, _, _)) => {}
            _ => panic!("router advertisement configuration output"),
        }
        count += 1;
    }
    assert_eq!(count, 2);
    assert!(Source::<Down<Wire<Buffer>>>::next(host).is_none());
    count
}

#[divan::bench]
fn input_router_advertisement(bencher: Bencher) {
    let mut host = interface();
    let advertisement = advertisement();
    let mut outputs = 0;
    let calls = Bench::new(bencher).steady_state().bytes(102).run(|| {
        let host = black_box(&mut *host);
        receive(host, black_box(&advertisement));
        outputs += take_configuration(host);
    });
    assert_eq!(
        outputs,
        2 * calls,
        "every advertisement updates configuration"
    );
}
