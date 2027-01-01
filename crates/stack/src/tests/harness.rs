//! What the stack's tests are built from: memory for the transports, a host at
//! `10.0.0.<last>` and `fd00::<last>`, and the Internet checksum.

extern crate std;

use std::{vec, vec::Vec};

use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, EARLY_RUNS, Memory as TcpMemory, NO_RESET,
    Owed as TcpOwed, RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpMemory, Meta, Queue, Socket, SourceCheck, Udp,
};

use crate::HostStack;
use crate::sockets::{SocketSet, TcpEntry, UdpEntry};

pub struct Streams;
impl crate::sockets::TcpMemory for Streams {
    type Entries = Vec<TcpEntry>;
}
impl TcpMemory for Streams {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = [TcpOwed; RESETS];
}

pub type UdpRow = Socket<Vec<Meta>, Vec<u8>>;
pub struct Datagrams;
impl crate::sockets::UdpMemory for Datagrams {
    type Entries = Vec<UdpEntry>;
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}
impl UdpMemory for Datagrams {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<UdpRow>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

pub type Up = SocketSet<Streams, Datagrams>;

pub const fn v4(last: u8) -> u32 {
    u32::from_be_bytes([10, 0, 0, last])
}

pub const fn v6(last: u8) -> u128 {
    0xfd00_0000_0000_0000_0000_0000_0000_0000 | last as u128
}

pub const fn mac(last: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, last]
}

pub fn sources(last: u8) -> fictionet_layer_link::Sources {
    fictionet_layer_link::Sources {
        nd: fictionet_core::NdSource::new([last; 32]),
        dad: fictionet_core::DadSource::new([last ^ 0x80; 32]),
    }
}

/// A stack at link address `mac(last)`, no IP address yet, at `start`.
pub fn stack_at(medium: LinkMedium, last: u8, mtu: usize, start: u64) -> HostStack {
    HostStack::new(
        crate::host_arenas(),
        crate::ip_arenas(1500, 16),
        medium,
        mac(last),
        mtu,
        sources(last),
        fictionet_core::Ipv4IdKey::new([3; 32]),
        start,
    )
    .unwrap()
}

/// TCP with `rows` closed rows, each with `octets` to receive and to send.
pub fn tcp(rows: usize, octets: usize, key: u8) -> Tcp<Streams> {
    let conns = (0..rows)
        .map(|_| {
            Conn::closed(
                vec![0; octets],
                vec![0; octets],
                vec![Run::EMPTY; EARLY_RUNS],
                vec![Run::EMPTY; runs_for(octets)],
            )
        })
        .collect();
    let config = TcpConfig {
        connections: rows,
        resets: RESETS,
    };
    Tcp::new(
        &config,
        TcpArenas {
            rows: conns,
            owed: [NO_RESET; RESETS],
        },
        [key; 32],
    )
    .unwrap()
}

/// UDP with one socket, not bound, for `datagrams` each way.
pub fn udp(datagrams: usize, source4: u32, source6: u128, key: u8) -> Udp<Datagrams> {
    let config = UdpConfig { sockets: 1 };
    let row = Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new(vec![Meta::EMPTY; datagrams], vec![0; MIN_RECEIVE_BUFFER]),
        tx: Queue::new(vec![Meta::EMPTY; datagrams], vec![0; MIN_RECEIVE_BUFFER]),
    };
    let host = HostConfig {
        source4,
        source6,
        ephemeral_key: [key; 32],
    };
    Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: Addresses::NONE,
        },
    )
    .unwrap()
}

/// The ones' complement sum of `bytes` from `sum`, folded (RFC 1071).
pub fn fold(mut sum: u32, bytes: &[u8]) -> u16 {
    for pair in bytes.chunks(2) {
        sum += u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}
