//! A DNS lookup over UDP, on one network over a loopback device: a server
//! that holds the zone `example.` answers for `www.example.`.
//!
//! The server is this crate's [`Server`]. The query is written by
//! [`query_wire`], and the program sends it and reads the reply itself: the
//! resolver in this crate, `Dns`, has no input for a received reply yet.
//!
//! ```sh
//! cargo run -p fictionet-engine-dns --example lookup
//! ```

use std::error::Error;

use fictionet_codec::parse::{Bytewise, Span};
use fictionet_codec::parse::{Fed, Parse};
use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
use fictionet_engine_dns::query::query_wire;
use fictionet_engine_dns::responder::{
    Arenas, Ask, BlockedRow, Config as ServerConfig, Data, Limits, Memory, Outcome, RecordRow,
    Server, Transport, ZoneRow, layout,
};
use fictionet_engine_dns::{Name, Question};
use fictionet_net::LinkSources;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Config, Net};
use fictionet_proto_dns::dns_message::{self, Event, Message, Record, Scratch, Section};

/// Names as they are on the wire: each label after its length, then 0.
const ORIGIN: &[u8] = b"\x07example\0";
const WWW: &[u8] = b"\x03www\x07example\0";
const NS: &[u8] = b"\x02ns\x07example\0";
/// Record types (RFC 1035 section 3.2.2).
const TYPE_A: u16 = 1;
const TYPE_NS: u16 = 2;
/// The Internet class.
const IN: u16 = 1;

/// What the server's memory is made of.
struct Heap;

impl Memory for Heap {
    type Zones = Vec<ZoneRow>;
    type Records = Vec<RecordRow>;
    type Blocked = Vec<BlockedRow>;
    type Octets = Vec<u8>;
    type Stage = Vec<u8>;
    type Sections = Vec<Record>;
}

/// A server holding `example.` with one address record.
fn server() -> Result<Server<Heap>, Box<dyn Error>> {
    let size = layout(&Limits {
        zones: 1,
        records: 8,
        blocked: 0,
        octets: 512,
        reply_records: 8,
    });
    let empty = Record {
        name: dns_message::Name { wire: Span::EMPTY },
        kind: 0,
        class: 0,
        ttl: 0,
        data: Span::EMPTY,
    };
    let arenas = Arenas::<Heap> {
        zones: vec![ZoneRow::EMPTY; size.zones],
        records: vec![RecordRow::EMPTY; size.records],
        blocked: vec![BlockedRow::EMPTY; size.blocked],
        octets: vec![0; size.octets],
        stage: vec![0; size.stage],
        sections: vec![empty; size.sections],
    };
    let mut server =
        Server::new(ServerConfig::new(1232), arenas).ok_or("bad server configuration")?;

    // Every zone starts with its SOA and NS records. The SOA data is the
    // primary server's name, a mailbox name and five numbers: serial,
    // refresh, retry, expire and the negative-answer TTL.
    let mut soa = [NS, b"\x05admin\x07example\0"].concat();
    for number in [1_u32, 3600, 600, 86_400, 300] {
        soa.extend_from_slice(&number.to_be_bytes());
    }
    let ns = Data {
        owner: ORIGIN,
        kind: TYPE_NS,
        ttl: 3600,
        data: NS,
    };
    let zone = server
        .add_zone(ORIGIN, IN, 3600, &soa, ns)
        .map_err(|e| format!("zone refused: {e:?}"))?;
    let address = Data {
        owner: WWW,
        kind: TYPE_A,
        ttl: 300,
        data: &[192, 0, 2, 42],
    };
    server
        .add_record(zone, address)
        .map_err(|e| format!("record refused: {e:?}"))?;
    Ok(server)
}

/// Prints each address in the answer section of `reply`: how many.
fn print_addresses(reply: &[u8]) -> Result<usize, Box<dyn Error>> {
    let mut reader = Message::parser();
    let (mut at, mut found) = (0, 0);
    loop {
        at += reader.run(&reply[at..]);
        let (event, last) = match reader.next() {
            Some(Ok(Fed::More(event))) => (event, false),
            Some(Ok(Fed::Last(event))) => (event, true),
            Some(Err(e)) => return Err(format!("bad reply: {e:?}").into()),
            None => return Err("the reply is cut short".into()),
        };
        if let Event::Record(Section::Answer, record) = event
            && let (TYPE_A, Some(&[a, b, c, d])) = (record.kind, record.data.of(reply))
        {
            println!("www.example. is {a}.{b}.{c}.{d}, TTL {} s", record.ttl);
            found += 1;
        }
        if last {
            return Ok(found);
        }
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed so the output repeats. A real program reads each of these from
    // its platform's secure random source.
    let config = Config::new(
        HardwareAddress::Ip,
        IsnKey::new([1; 32]),
        PortSource::new([2; 32]),
        LinkSources {
            nd: NdSource::new([3; 32]),
            dad: DadSource::new([4; 32]),
        },
        Ipv4IdKey::new([6; 32]),
    )
    .udp_ports(UdpPortSource::new([5; 32]));
    let mut net = Net::builder(config)
        .udp(2, 4, 2048)
        .build(&mut device, Instant::ZERO)?;
    let address = IpAddress::v4(10, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(address, 24)?])?;
    let listening = net.bind_udp(53)?;
    let asking = net.bind_udp(0)?;
    let mut server = server()?;

    // Ask for the address of www.example. The ID matches reply to query; a
    // real resolver draws it at random.
    let question = Question {
        name: Name::from_wire(WWW).ok_or("name too long")?,
        qtype: TYPE_A,
        qclass: IN,
    };
    let mut query = [0; 512];
    let len = query_wire(0x1234, &question, None, &mut Scratch::new(), &mut query)
        .ok_or("query not written")?;
    net.udp_mut(&asking)
        .send_to_with(len, IpEndpoint::new(address, 53), |room| {
            room.copy_from_slice(&query[..len]);
            Some(())
        })?;
    net.poll(Instant::ZERO, &mut device);
    net.poll(Instant::ZERO, &mut device);

    // The server answers where it read the query from.
    let mut reply = [0; 1232];
    let (outcome, from) = net.udp_mut(&listening).recv_from_with(|data, from| {
        (
            server.answer(Transport::Udp, data, &mut reply, Ask::Never),
            from,
        )
    })?;
    let Outcome::Reply { length } = outcome else {
        return Err(format!("no reply: {outcome:?}").into());
    };
    net.udp_mut(&listening).send_to_with(length, from, |room| {
        room.copy_from_slice(&reply[..length]);
        Some(())
    })?;
    net.poll(Instant::ZERO, &mut device);
    net.poll(Instant::ZERO, &mut device);

    let found = net
        .udp_mut(&asking)
        .recv_from_with(|data, _| print_addresses(data))??;
    assert_eq!(found, 1);
    Ok(())
}
