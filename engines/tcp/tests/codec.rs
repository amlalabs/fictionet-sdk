//! Two connections, each with the codec stacked under it, joined by their
//! octets: the handshake and a transfer go through encoding, the wire and
//! decoding. A corrupted segment is dropped; one with an illegal option
//! length goes up for the connection to reset.

mod support;

use std::collections::VecDeque;
use std::rc::Rc;
use std::vec::Vec;

use fictionet_core::Address;
use fictionet_core::{Down, Holds, SM, Source, Stack, Time, Up};
use fictionet_engine_tcp::codec::{self, Codec, Connection};
use fictionet_engine_tcp::{
    Command, Endpoint, IpRequest, IpUp, OpenOptions, PROTOCOL, PathNotice, Socket, State, Upward,
};
use fictionet_interface_datagrams as datagrams;
use support::*;

const CLIENT: u32 = 0x0a00_0001;
const SERVER: u32 = 0x0a00_0002;

type Side = Connection<Mem, Engine>;

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

fn engine(iss: u32) -> Engine {
    let config = fictionet_engine_tcp::Config {
        iss_offset: iss,
        ..plain()
    };
    Engine::new(config, parts())
        .ok()
        .expect("valid configuration")
}

fn side(iss: u32) -> Side {
    Stack::new(Codec::new(Heap), engine(iss))
}

/// A segment's octets from `source` to `destination` as they would cross
/// the wire, with IP's facts.
fn arrival(source: u32, destination: u32, bytes: Vec<u8>) -> codec::IpUp<Mem> {
    codec::IpUp::<Mem>::Upward(Upward::Transport {
        protocol: PROTOCOL,
        d: codec::Incoming::<Mem> {
            options: fictionet_engine_tcp::Options4::NONE,
            source: Address::V4(source),
            destination: Address::V4(destination),
            arrival: codec::Arrival::<Mem> {
                segment: Buf(Rc::from(bytes)),
                broadcast_destination: false,
                source_valid: true,
                more: false,
                ce: false,
                return_route: None,
            },
        },
    })
}

/// Every segment the side has for IP, as octets; other requests dropped.
/// The codec holds one item down at a time, so the stack is stepped with
/// no input after each pull, to move the next one across.
fn wire(side: &mut Side, now: u64) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    loop {
        let Some(Down(item)) = Source::<Down<codec::IpRequest<Mem>>>::next(side) else {
            let mut none: Feed<Down<Command<Mem>>> = Feed(VecDeque::new());
            let _ = SM::<Down<Command<Mem>>>::step(side, Time(now), &mut none);
            if !Holds::<Down<codec::IpRequest<Mem>>>::holds(side) {
                return out;
            }
            continue;
        };
        if let datagrams::Request::Send(send) = item {
            out.push(send.payload.as_ref().to_vec());
        }
    }
}

fn command(side: &mut Side, now: u64, command: Command<Mem>) {
    let mut feed = Feed(VecDeque::from([Down(command)]));
    let _ = SM::<Down<Command<Mem>>>::step(side, Time(now), &mut feed);
    assert!(feed.0.is_empty(), "the command was taken");
}

/// Delivers `segments`, sent from `source` to `destination`.
fn deliver(side: &mut Side, now: u64, source: u32, destination: u32, segments: Vec<Vec<u8>>) {
    let mut feed = Feed(
        segments
            .into_iter()
            .map(|bytes| Up(arrival(source, destination, bytes)))
            .collect(),
    );
    while !feed.0.is_empty() {
        let _ = SM::<Up<codec::IpUp<Mem>>>::step(side, Time(now), &mut feed);
    }
}

fn notices(side: &mut Side) -> Vec<Told> {
    let mut out = Vec::new();
    while let Some(Up(notice)) = Source::<Up<Told>>::next(side) {
        out.push(notice);
    }
    out
}

/// The octets the side's connection has received and not yet consumed,
/// read in place.
fn data(side: &Side) -> Vec<u8> {
    let (first, second) = side.upper().readable();
    let mut out = first.to_vec();
    out.extend_from_slice(second);
    out
}

/// A client and a server, opened, with the handshake carried as octets.
fn connected() -> (Side, Side) {
    let mut client = side(1000);
    let mut server = side(9000);
    command(
        &mut server,
        0,
        Command::<Mem>::Listen {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: None,
                port: 80,
                remote: None,
                route: None,
                options: OpenOptions::kept(),
            },
            receive: vec![0; 4096],
            send: vec![0; 4096],
        },
    );
    command(
        &mut client,
        0,
        Command::<Mem>::Open {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: Some(Address::V4(CLIENT)),
                port: 4000,
                remote: Some(Socket {
                    address: Address::V4(SERVER),
                    port: 80,
                }),
                route: None,
                options: OpenOptions::kept(),
            },
            receive: vec![0; 4096],
            send: vec![0; 4096],
        },
    );
    for now in 1..6 {
        let to_server = wire(&mut client, now);
        deliver(&mut server, now, CLIENT, SERVER, to_server);
        let to_client = wire(&mut server, now);
        deliver(&mut client, now, SERVER, CLIENT, to_client);
    }
    assert_eq!(client.upper().state(), State::Established);
    assert_eq!(server.upper().state(), State::Established);
    let _ = notices(&mut client);
    let _ = notices(&mut server);
    (client, server)
}

#[test]
fn a_handshake_and_a_transfer_cross_as_octets() {
    let (mut client, mut server) = connected();
    command(
        &mut client,
        10,
        send(octets(b"hello over the wire"), false, true),
    );
    let segments = wire(&mut client, 10);
    assert_eq!(segments.len(), 1);
    // The header the codec wrote: the connection's ports, Data Offset 5.
    assert_eq!(&segments[0][0..4], &[0x0f, 0xa0, 0, 80]);
    assert_eq!(segments[0][12] >> 4, 5);
    deliver(&mut server, 10, CLIENT, SERVER, segments);
    let _ = notices(&mut server);
    assert_eq!(data(&server), b"hello over the wire");
}

#[test]
fn a_corrupted_segment_is_dropped() {
    let (mut client, mut server) = connected();
    command(&mut client, 10, send(octets(b"lost"), false, true));
    let mut segments = wire(&mut client, 10);
    let last = segments[0].len() - 1;
    segments[0][last] ^= 0x40;
    deliver(&mut server, 10, CLIENT, SERVER, segments);
    let _ = notices(&mut server);
    assert!(data(&server).is_empty());
    assert!(
        wire(&mut server, 10).is_empty(),
        "nothing answers a dropped segment"
    );
}

#[test]
fn an_illegal_option_length_goes_up_to_reset() {
    let mut codec: Codec<Mem> = Codec::new(Heap);
    // A SYN whose option area holds an MSS option with length 3, its
    // checksum correct.
    let mut bytes = vec![
        0x0f, 0xa0, 0, 80, 0, 0, 0, 1, 0, 0, 0, 0, 0x60, 0x02, 0xff, 0xff, 0, 0, 0, 0, 2, 3, 0, 0,
    ];
    let mut sum: u32 = 0;
    let mut all = Vec::new();
    all.extend_from_slice(&CLIENT.to_be_bytes());
    all.extend_from_slice(&SERVER.to_be_bytes());
    all.extend_from_slice(&[0, 6, 0, 24]);
    all.extend_from_slice(&bytes);
    for word in all.chunks(2) {
        sum += u32::from(u16::from_be_bytes([word[0], word[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    let check = !(u16::try_from(sum).unwrap());
    bytes[16..18].copy_from_slice(&check.to_be_bytes());
    let mut feed = Feed(VecDeque::from([Up(arrival(CLIENT, SERVER, bytes))]));
    let _ = SM::<Up<codec::IpUp<Mem>>>::step(&mut codec, Time(0), &mut feed);
    assert!(matches!(
        Source::<Up<IpUp<Mem>>>::next(&mut codec),
        Some(Up(datagrams::Up::Upward(Upward::None)))
    ));
}

#[test]
fn other_requests_pass_through() {
    let mut codec: Codec<Mem> = Codec::new(Heap);
    let (server, client) = (Address::V4(SERVER), Address::V4(CLIENT));
    let advice = datagrams::Query::Advise {
        positive: false,
        local_address: server,
        remote: client,
        tos: 0,
    };
    let mut feed = Feed(VecDeque::from([Down(IpRequest::<Mem>::Query(advice))]));
    let _ = SM::<Down<IpRequest<Mem>>>::step(&mut codec, Time(0), &mut feed);
    assert!(matches!(
        Source::<Down<codec::IpRequest<Mem>>>::next(&mut codec),
        Some(Down(datagrams::Request::Query(datagrams::Query::Advise {
            positive: false,
            local_address,
            remote,
            tos: 0,
        }))) if local_address == server && remote == client
    ));
    // A path MTU of 1260: the old transport limit of 1240 and the IPv4
    // header.
    let notice = PathNotice {
        source: server,
        destination: client,
        tos: 0,
        mtu: 1260,
    };
    let mut feed = Feed(VecDeque::from([Up(codec::IpUp::<Mem>::PathMtu {
        protocol: PROTOCOL,
        notice,
    })]));
    let _ = SM::<Up<codec::IpUp<Mem>>>::step(&mut codec, Time(0), &mut feed);
    assert!(matches!(
        Source::<Up<IpUp<Mem>>>::next(&mut codec),
        Some(Up(datagrams::Up::PathMtu {
            protocol: PROTOCOL,
            notice: passed,
        })) if passed == notice
    ));
    // A probe of 1420: the old limit of 1400 and the IPv4 header.
    let notice = PathNotice {
        mtu: 1420,
        ..notice
    };
    let mut feed = Feed(VecDeque::from([Up(codec::IpUp::<Mem>::ProbeDue {
        protocol: PROTOCOL,
        notice,
    })]));
    let _ = SM::<Up<codec::IpUp<Mem>>>::step(&mut codec, Time(0), &mut feed);
    assert!(matches!(
        Source::<Up<IpUp<Mem>>>::next(&mut codec),
        Some(Up(datagrams::Up::ProbeDue {
            protocol: PROTOCOL,
            notice: passed,
        })) if passed == notice
    ));
}
