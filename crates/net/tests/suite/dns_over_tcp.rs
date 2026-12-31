//! A DNS server on a TCP connection: a query that lies across the end of the
//! receive buffer is answered like any other, if the program reads with
//! `peek_slice`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Endpoint};
use fictionet_engine_dns::responder::stream::{Stop, serve};
use fictionet_engine_dns::responder::{Ask, Limits, Outcome, Owned, Server, Transport, Zone};
use fictionet_engine_dns::{Class, Data, Name, Record, RecordType, Soa};
use fictionet_net::error::RecvError;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::time::Instant;

use super::accept_data_calls::Dice;
use super::memory::{links, net_at, tcp_of};

/// The names asked for: the zone's own, one with a dozen texts, one that is
/// missing, and one of another zone.
const NAMES: [&str; 4] = ["a.", "t.a.", "x.y.a.", "b."];

fn name(text: &str) -> Name {
    Name::from_text(text).unwrap()
}

/// A server with the zone `a.`, and in it a dozen texts at `t.a.`.
fn server() -> Server<Owned> {
    let limits = Limits {
        zones: 1,
        records: 32,
        blocked: 0,
        octets: 8192,
        reply_records: 32,
    };
    let mut server = Server::builder(limits).build().unwrap();
    let (origin, host) = (name("a."), name("ns.a."));
    let zone = Zone {
        origin: &origin,
        class: Class::IN,
        soa: Soa {
            primary: &host,
            mailbox: &host,
            serial: 1,
            refresh_s: 1,
            retry_s: 1,
            expire_s: 1,
            minimum_s: 1,
        },
        soa_ttl_s: 1,
        name_server: &host,
        name_server_ttl_s: 1,
    };
    let zone = server.add_zone(&zone).unwrap();
    for length in 60..72 {
        let mut text = vec![length];
        text.resize(1 + usize::from(length), b'x');
        let record = Record {
            owner: &name("t.a."),
            ttl_s: 1,
            data: Data::Other {
                kind: RecordType(16),
                octets: &text,
            },
        };
        server.add_record(zone, &record).unwrap();
    }
    server
}

/// A query for the texts of a name, or now and then a part of one, or a
/// message that is no query.
fn message(dice: &mut Dice, id: u8) -> Vec<u8> {
    let mut message = vec![0, id, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0];
    message.extend(name(NAMES[dice.below(NAMES.len())]).wire());
    message.extend([0, 16, 0, 1]);
    match dice.below(8) {
        0 => message.truncate(dice.below(message.len())),
        1 => message[2] = 0x80,
        _ => {}
    }
    message
}

fn framed(message: &[u8]) -> Vec<u8> {
    let length = u16::try_from(message.len()).unwrap();
    [&length.to_be_bytes(), message].concat()
}

/// Random queries over connections with small buffers. The client gets the
/// replies of `answer`, in order, whatever part of a query one look shows.
#[test]
fn queries_across_the_end_of_the_buffer_are_answered() {
    let mut dice = Dice(0x9e37_79b9_7f4a_7c15);
    let (mut across, mut full) = (0, 0);
    for _ in 0..200 {
        let mut server = server();
        let mut buffer = vec![0; 65535];
        let (mut queries, mut replies) = (Vec::new(), Vec::new());
        for id in 0..=dice.below(30) {
            let query = message(&mut dice, id as u8);
            if let Outcome::Reply { length } =
                server.answer(Transport::Tcp, &query, &mut buffer, Ask::Never)
            {
                replies.extend(framed(&buffer[..length]));
            }
            queries.extend(framed(&query));
        }

        let (mut client_link, mut host_link) = links();
        let mut client = net_at(&mut client_link, 1, 1);
        let mut host = net_at(&mut host_link, 2, 2);
        let size = 128 + dice.below(2000);
        let mut listener = host.listen(53, 1, tcp_of(size), TcpOptions::new()).unwrap();
        let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 53);
        let asking = client
            .connect(to, LocalPort::Any, tcp_of(4096), TcpOptions::new())
            .unwrap();
        let mut answering = None;
        let mut stream = vec![0; size];
        let mut out = vec![0; 1200 + dice.below(3000)];
        let (mut asked, mut unsent, mut got) = (0, 0..0, Vec::<u8>::new());
        for ms in 0..60_000 {
            if got.len() >= replies.len() && asked == queries.len() {
                break;
            }
            client.poll(Instant::from_millis(ms), &mut client_link);
            host.poll(Instant::from_millis(ms), &mut host_link);

            let mut tcp = client.tcp_mut(&asking);
            let next = (asked + 1 + dice.below(300)).min(queries.len());
            asked += tcp.send(&queries[asked..next]).unwrap_or(0);
            let mut part = [0; 700];
            let n = tcp.recv(&mut part[..1 + dice.below(700)]);
            got.extend(&part[..n.unwrap_or(0)]);

            if answering.is_none() {
                answering = host.accept(&mut listener).unwrap();
            }
            let Some(connection) = &answering else {
                continue;
            };
            let mut tcp = host.tcp_mut(connection);
            unsent.start += tcp.send(&out[unsent.clone()]).unwrap_or(0);
            if !unsent.is_empty() {
                continue;
            }
            let n = match tcp.peek_slice(&mut stream) {
                Err(RecvError::WouldBlock) => continue,
                shown => shown.unwrap(),
            };
            across += usize::from(tcp.peek(usize::MAX).unwrap().len() < n);
            let served = serve(&mut server, &stream[..n], &mut out, &mut buffer, Ask::Never);
            full += usize::from(matches!(served.stop, Stop::OutFull { .. }));
            tcp.consume(served.consumed).unwrap();
            unsent = 0..served.written;
        }
        assert_eq!(got, replies, "a receive buffer of {size} octets");
    }
    assert!(
        across > 0 && full > 0,
        "{across} looks past the end, {full} full"
    );
}
