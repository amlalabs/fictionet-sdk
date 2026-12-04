//! What the differential tests share: a receiving interface with settable
//! facts, whole-message reading and writing, and small address helpers.

#![allow(
    dead_code,
    reason = "each test crate that includes this module uses part of it"
)]

use fictionet_codec::Fed;
use fictionet_codec::parse::Bytewise;
use fictionet_proto_link::ndp::{
    Envelope, Error, Event, HOP_LIMIT, Header, Message, NdOption, PutMessage, PutOption,
    ReceiverView, Role,
};

#[path = "../../../../base/codec/tests/drive/mod.rs"]
pub mod drive;

/// The facts of one receiving interface, as RFC 4861 sections 6.1, 7.1
/// and 8.1 name them.
#[derive(Clone)]
pub struct Interface {
    pub role: Role,
    pub assigned: Vec<u128>,
    pub proxied: Vec<u128>,
    pub tentative: Vec<u128>,
    /// Destination and its current first-hop router.
    pub routes: Vec<(u128, u128)>,
    pub mtu: Option<u32>,
}

impl Interface {
    pub fn host(assigned: &[u128]) -> Self {
        Self {
            role: Role::Host,
            assigned: assigned.to_vec(),
            proxied: Vec::new(),
            tentative: Vec::new(),
            routes: Vec::new(),
            mtu: None,
        }
    }
}

impl ReceiverView for Interface {
    fn role(&self) -> Role {
        self.role
    }
    fn valid(&self, target: u128) -> bool {
        self.assigned.contains(&target)
    }
    fn proxied(&self, target: u128) -> bool {
        self.proxied.contains(&target)
    }
    fn tentative(&self, target: u128) -> bool {
        self.tentative.contains(&target)
    }
    fn first_hop(&self, destination: u128) -> Option<u128> {
        self.routes
            .iter()
            .find(|(to, _)| *to == destination)
            .map(|(_, hop)| *hop)
    }
    fn configured_mtu(&self) -> Option<u32> {
        self.mtu
    }
}

/// An IPv6 envelope with no extension headers.
pub fn envelope(source: u128, destination: u128) -> Envelope {
    Envelope {
        source,
        destination,
        hop_limit: HOP_LIMIT,
        extension_length: 0,
        security_overhead: 0,
        checksum_destination: None,
    }
}

/// What a receiver kept of one whole message.
#[derive(Debug, PartialEq, Eq)]
pub struct Received {
    pub header: Header,
    pub options: Vec<NdOption>,
}

/// Reads one whole message the way the stack hands it over: one piece,
/// then the end, which checks the checksum.
pub fn receive(envelope: Envelope, rx: Interface, bytes: &[u8]) -> Result<Received, Error> {
    let parser = Message::receiving(envelope, rx)?;
    let events = drive::run(parser, &[bytes])?;
    let mut header = None;
    let mut options = Vec::new();
    let mut ended = false;
    for event in events {
        let last = matches!(event, Fed::Last(_));
        match event.found() {
            Event::Header(found) => header = Some(found),
            Event::Option(option) => options.push(option),
            Event::End => ended = true,
        }
        if last {
            assert!(ended, "the last event is the end");
        }
    }
    assert!(ended, "a message read without error ends");
    Ok(Received {
        header: header.expect("an accepted message has a header"),
        options,
    })
}

/// Encodes each option, borrowing span data from `backing`.
pub fn options(list: &[NdOption], backing: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for option in list {
        let put = PutOption::new(*option, backing).expect("an encodable option");
        out.extend(drive::emit_in(put, 3));
    }
    out
}

/// Encodes a whole message.
pub fn message(envelope: Envelope, header: Header, options: &[u8]) -> Result<Vec<u8>, Error> {
    let put = PutMessage::new(envelope, header, options)?;
    Ok(drive::emit_in(put, 5))
}

/// A message as a peer that breaks RFC 4861's sender rules may write it,
/// for receive tests: `header` as `PutMessage` writes it, then `options`
/// octet for octet, under a correct checksum (RFC 4443 section 2.3, with no
/// extension headers).
pub fn peer_message(envelope: Envelope, header: Header, options: &[u8]) -> Result<Vec<u8>, Error> {
    let mut bytes = message(envelope, header, &[])?;
    bytes.extend_from_slice(options);
    bytes[2] = 0;
    bytes[3] = 0;
    let mut sum = fictionet_codec::checksum::Internet::new();
    sum.run(&envelope.source.to_be_bytes());
    sum.run(&envelope.destination.to_be_bytes());
    sum.run(
        &u32::try_from(bytes.len())
            .map_err(|_| Error::Length)?
            .to_be_bytes(),
    );
    sum.run(&[0, 0, 0, 58]);
    sum.run(&bytes);
    bytes[2..4].copy_from_slice(&sum.value().to_be_bytes());
    Ok(bytes)
}

pub const fn ip6(words: [u16; 8]) -> u128 {
    let mut value = 0u128;
    let mut i = 0;
    while i < 8 {
        value = (value << 16) | words[i] as u128;
        i += 1;
    }
    value
}

/// The solicited-node group of an address (RFC 4291 section 2.7.1).
pub const fn solicited_node(address: u128) -> u128 {
    0xff02_0000_0000_0000_0000_0001_ff00_0000 | (address & 0xff_ffff)
}

pub const ALL_NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
pub const ALL_ROUTERS: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0002;
pub const UNSPECIFIED: u128 = 0;

/// A small deterministic generator for the mutation corpora.
pub struct Draws(pub u64);

impl Draws {
    pub fn next(&mut self) -> u64 {
        // xorshift64*
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}
