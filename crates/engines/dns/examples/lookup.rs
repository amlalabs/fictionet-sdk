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
use std::net::Ipv4Addr;

use fictionet_codec::parse::{Bytewise, Fed, Parse};
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_engine_dns::query::query_wire;
use fictionet_engine_dns::responder::{Ask, Limits, Outcome, Owned, Server, Transport, Zone};
use fictionet_engine_dns::{Class, Data, Name, Question, Record, RecordType, Soa};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::time::Instant;
use fictionet_net::{Net, Secrets};
use fictionet_proto_dns::dns_message::{Event, Message, Scratch, Section};

/// A server holding `example.` with one address record.
fn server() -> Result<Server<Owned>, Box<dyn Error>> {
    let limits = Limits {
        zones: 1,
        records: 8,
        blocked: 0,
        octets: 512,
        reply_records: 8,
    };
    let mut server = Server::builder(limits).build()?;

    let origin = Name::from_text("example.")?;
    let name_server = Name::from_text("ns.example.")?;
    let zone = server.add_zone(&Zone {
        origin: &origin,
        class: Class::IN,
        soa: Soa {
            primary: &name_server,
            mailbox: &Name::from_text("admin.example.")?,
            serial: 1,
            refresh_s: 3600,
            retry_s: 600,
            expire_s: 86_400,
            minimum_s: 300,
        },
        soa_ttl_s: 3600,
        name_server: &name_server,
        name_server_ttl_s: 3600,
    })?;
    let address = Record {
        owner: &Name::from_text("www.example.")?,
        ttl_s: 300,
        data: Data::A(Ipv4Addr::new(192, 0, 2, 42)),
    };
    server.add_record(zone, &address)?;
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
            && record.kind == RecordType::A.0
            && let Some(&[a, b, c, d]) = record.data.of(reply)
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
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [5; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [3; 32],
        duplicate_address_nonces: [4; 32],
    };
    let limits = fictionet_net::Limits::new().udp_sockets(2);
    let mut net =
        Net::builder(HardwareAddress::Ip, secrets, limits).build(&mut device, Instant::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;
    let listening = net.bind_udp(53)?;
    let asking = net.bind_udp(LocalPort::Any)?;
    let mut server = server()?;

    // Ask for the address of www.example. The ID matches reply to query; a
    // real resolver draws it at random.
    let question = Question {
        name: Name::from_text("www.example.")?,
        qtype: RecordType::A.0,
        qclass: Class::IN.0,
    };
    let mut query = [0; 512];
    let len = query_wire(0x1234, &question, None, &mut Scratch::new(), &mut query)
        .ok_or("query not written")?;
    net.udp_mut(&asking)
        .send_to_with(len, Endpoint::new(address, 53), |room| {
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
