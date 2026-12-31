//! A DNS lookup over UDP, on one network over a loopback device: a resolver
//! asks for the addresses of `www.example.`, and a server that holds the zone
//! `example.` answers.
//!
//! ```sh
//! cargo run -p fictionet-engine-dns --example lookup
//! ```

use std::error::Error;
use std::net::Ipv4Addr;

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_engine_dns::message::{Message, RecordAt};
use fictionet_engine_dns::query::query_wire;
use fictionet_engine_dns::responder::{self, Ask, Outcome, Transport, Zone};
use fictionet_engine_dns::{
    Application, Class, Data, Draw, EdnsMode, Limits, Lookup, Name, Output, Question, Record,
    RecordType, Resolver, Route, Server, Soa, Taken,
};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, Secrets};
use fictionet_proto_dns::dns_message::Scratch;

/// A server holding `example.` with one address record.
fn server() -> Result<responder::Server<responder::Owned>, Box<dyn Error>> {
    let limits = responder::Limits {
        zones: 1,
        records: 8,
        blocked: 0,
        octets: 512,
        reply_records: 8,
    };
    let mut server = responder::Server::builder(limits).build()?;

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
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .udp_capacity(2)
        .build(&mut device, Instant::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;
    let listening = net.bind_udp(53, UdpBuffers::new(), UdpOptions::new())?;
    let mut server = server()?;

    let limits = Limits {
        lookups: 1,
        servers: 1,
        work: 8,
        connections: 1,
    };
    let mut resolver = Resolver::builder(limits, &[address]).build(Time(0))?;
    resolver.take_above(Application::Lookup(Lookup {
        handle: 1,
        question: Question {
            name: Name::from_text("www.example.")?,
            qtype: RecordType::A.0,
            qclass: Class::IN.0,
        },
        servers: &[Server {
            remote: Endpoint::new(address, 53),
            local: None,
        }],
        deadline: Time(10_000),
        tcp_first: false,
        edns: EdnsMode::Optional,
    }));
    // Fixed too: these keep others from forging a reply.
    resolver.take_above(Application::Entropy(Draw {
        id: 0x1234,
        port: 40_000,
        case: [0x5a; 32],
    }));

    // The resolver says what to send, and from which port.
    let Some(Output::Query {
        route: Route::Udp { local, remote },
        id,
        question,
        opt,
        ..
    }) = resolver.give()
    else {
        return Err("no query".into());
    };
    let mut query = [0; 512];
    let len = query_wire(id, &question, opt, &mut Scratch::new(), &mut query)
        .ok_or("query not written")?;
    let asking = net.bind_udp(local, UdpBuffers::new(), UdpOptions::new())?;
    net.udp_mut(&asking).send_to(&query[..len], remote)?;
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
    net.udp_mut(&listening).send_to(&reply[..length], from)?;
    net.poll(Instant::ZERO, &mut device);
    net.poll(Instant::ZERO, &mut device);

    // The resolver takes the reply, and names where its data is.
    let (data, from) = net
        .udp_mut(&asking)
        .recv_from_with(|data, from| (data.to_vec(), from.endpoint()))?;
    let route = Route::Udp {
        local,
        remote: from,
    };
    let mut records = [RecordAt::EMPTY; 64];
    let reply = Message::read(&data, &mut records)?;
    let Taken::Answer { name, .. } = resolver.take_below(Time(1), route, reply)? else {
        return Err("no answer".into());
    };
    for record in reply.answers() {
        if record.kind == RecordType::A
            && reply.is_at(record, &name)
            && let &[a, b, c, d] = reply.data(record)
        {
            println!("{name} is {a}.{b}.{c}.{d}, TTL {} s", record.ttl_s);
        }
    }
    Ok(())
}
