//! Two connections, each with the codec stacked under it, joined by their
//! octets: the handshake and a transfer go through encoding, the wire and
//! decoding. A corrupted segment is dropped; one with an illegal option
//! length goes up for the connection to reset.

mod support;

use std::collections::VecDeque;
use std::rc::Rc;
use std::vec::Vec;

use fictionet_core::{Down, Holds, SM, Source, Stack, Time, Up};
use fictionet_engine_tcp::codec::{Codec, Connection, FromIp, Pair, ToIp};
use fictionet_engine_tcp::{
    FromIp as Decoded, Payload, RecvMore, State, ToIp as Segments, UserCall,
};
use fictionet_interface_datagrams::Arrival;
use fictionet_proto_tcp::segment::Network;
use support::*;

const CLIENT: u32 = 0x0a00_0001;
const SERVER: u32 = 0x0a00_0002;

type Side = Connection<Buf, Engine>;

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

fn side(local: u32, remote: u32, local_port: u16, remote_port: u16, iss: u32) -> Side {
    let pair = Pair {
        network: Network::V4 {
            source: local,
            destination: remote,
        },
        local_port,
        remote_port,
    };
    Stack::new(Codec::new(pair), engine(iss))
}

/// A segment's octets as they would cross the wire, with IP's facts.
fn arrival(bytes: Vec<u8>) -> FromIp<Buf> {
    FromIp::Segment {
        arrival: Arrival {
            segment: Buf(Rc::from(bytes)),
            broadcast_destination: false,
            source_valid: true,
            more: false,
            ce: false,
            return_route: None,
        },
        more: RecvMore {
            local_address: fictionet_core::net::Address::V4(SERVER),
            ip_options: Payload::empty(),
        },
    }
}

/// Every segment the side has for IP, as octets; other requests dropped.
/// The codec holds one item down at a time, so the stack is stepped with
/// no input after each pull, to move the next one across.
fn wire(side: &mut Side, now: u64) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    loop {
        let Some(Down(item)) = Source::<Down<ToIp<Buf>>>::next(side) else {
            let mut none: Feed<Down<UserCall<Buf, Bytes>>> = Feed(VecDeque::new());
            let _ = SM::<Down<UserCall<Buf, Bytes>>>::step(side, Time(now), &mut none);
            if !Holds::<Down<ToIp<Buf>>>::holds(side) {
                return out;
            }
            continue;
        };
        if let ToIp::Segment {
            header, payload, ..
        } = item
        {
            let mut bytes = header.bytes[..usize::from(header.len)].to_vec();
            bytes.extend_from_slice(payload.bytes());
            out.push(bytes);
        }
    }
}

fn command(side: &mut Side, now: u64, command: UserCall<Buf, Bytes>) {
    let mut feed = Feed(VecDeque::from([Down(command)]));
    let _ = SM::<Down<UserCall<Buf, Bytes>>>::step(side, Time(now), &mut feed);
    assert!(feed.0.is_empty(), "the command was taken");
}

fn deliver(side: &mut Side, now: u64, segments: Vec<Vec<u8>>) {
    let mut feed = Feed(
        segments
            .into_iter()
            .map(|bytes| Up(arrival(bytes)))
            .collect(),
    );
    while !feed.0.is_empty() {
        let _ = SM::<Up<FromIp<Buf>>>::step(side, Time(now), &mut feed);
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
    let mut client = side(CLIENT, SERVER, 4000, 80, 1000);
    let mut server = side(SERVER, CLIENT, 80, 4000, 9000);
    command(
        &mut server,
        0,
        UserCall::OpenPassive {
            local_address: None,
            receive: vec![0; 4096],
            send: vec![0; 4096],
        },
    );
    command(
        &mut client,
        0,
        UserCall::OpenActive {
            local_address: Some(fictionet_core::net::Address::V4(0x0a00_0001)),
            remote_broadcast: false,
            route: None,
            receive: vec![0; 4096],
            send: vec![0; 4096],
        },
    );
    for now in 1..6 {
        let to_server = wire(&mut client, now);
        deliver(&mut server, now, to_server);
        let to_client = wire(&mut server, now);
        deliver(&mut client, now, to_client);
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
        UserCall::Send {
            data: octets(b"hello over the wire"),
            urgent: false,
            push: true,
        },
    );
    let segments = wire(&mut client, 10);
    assert_eq!(segments.len(), 1);
    // The header the codec wrote: ports from the pair, Data Offset 5.
    assert_eq!(&segments[0][0..4], &[0x0f, 0xa0, 0, 80]);
    assert_eq!(segments[0][12] >> 4, 5);
    deliver(&mut server, 10, segments);
    let _ = notices(&mut server);
    assert_eq!(data(&server), b"hello over the wire");
}

#[test]
fn a_corrupted_segment_is_dropped() {
    let (mut client, mut server) = connected();
    command(
        &mut client,
        10,
        UserCall::Send {
            data: octets(b"lost"),
            urgent: false,
            push: true,
        },
    );
    let mut segments = wire(&mut client, 10);
    let last = segments[0].len() - 1;
    segments[0][last] ^= 0x40;
    deliver(&mut server, 10, segments);
    let _ = notices(&mut server);
    assert!(data(&server).is_empty());
    assert!(
        wire(&mut server, 10).is_empty(),
        "nothing answers a dropped segment"
    );
}

#[test]
fn an_illegal_option_length_goes_up_to_reset() {
    let pair = Pair {
        network: Network::V4 {
            source: SERVER,
            destination: CLIENT,
        },
        local_port: 80,
        remote_port: 4000,
    };
    let mut codec: Codec<Buf> = Codec::new(pair);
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
    let mut feed = Feed(VecDeque::from([Up(arrival(bytes))]));
    let _ = SM::<Up<FromIp<Buf>>>::step(&mut codec, Time(0), &mut feed);
    assert!(matches!(
        Source::<Up<Decoded<Buf>>>::next(&mut codec),
        Some(Up(Decoded::IllegalOptions))
    ));
}

#[test]
fn other_requests_pass_through() {
    let pair = Pair {
        network: Network::V4 {
            source: SERVER,
            destination: CLIENT,
        },
        local_port: 80,
        remote_port: 4000,
    };
    let mut codec: Codec<Buf> = Codec::new(pair);
    let mut feed = Feed(VecDeque::from([Down(Segments::<Buf>::NegativeAdvice)]));
    let _ = SM::<Down<Segments<Buf>>>::step(&mut codec, Time(0), &mut feed);
    assert!(matches!(
        Source::<Down<ToIp<Buf>>>::next(&mut codec),
        Some(Down(ToIp::NegativeAdvice))
    ));
    let mut feed = Feed(VecDeque::from([Up(FromIp::<Buf>::PathMtuReduced(1240))]));
    let _ = SM::<Up<FromIp<Buf>>>::step(&mut codec, Time(0), &mut feed);
    assert!(matches!(
        Source::<Up<Decoded<Buf>>>::next(&mut codec),
        Some(Up(Decoded::PathMtuReduced(1240)))
    ));
    let mut feed = Feed(VecDeque::from([Up(FromIp::<Buf>::PathProbeRequested {
        seq: 7,
        limit: 1400,
    })]));
    let _ = SM::<Up<FromIp<Buf>>>::step(&mut codec, Time(0), &mut feed);
    assert!(matches!(
        Source::<Up<Decoded<Buf>>>::next(&mut codec),
        Some(Up(Decoded::PathProbeRequested {
            seq: 7,
            limit: 1400
        }))
    ));
}
