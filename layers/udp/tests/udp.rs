//! The UDP layer alone: datagrams checked and queued for the socket bound
//! to their port, refused for none, and queued datagrams written.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Arrival, Layer};
use fictionet_layer_boundary::{Addresses, Datagram, Kind, Message, PortRefusal};
use fictionet_layer_udp::{Meta, Queue, Reported, Socket, Udp};
use fictionet_proto_udp::datagram::{self, Checksum};

type Row = Socket<Vec<Meta>, Vec<u8>>;

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;

fn row(port: u16) -> Row {
    Socket {
        port,
        address: None,
        rx: Queue::new(vec![Meta::EMPTY; 4], vec![0; 256]),
        tx: Queue::new(vec![Meta::EMPTY; 4], vec![0; 256]),
        error: None,
    }
}

fn layer() -> Udp<Vec<Meta>, Vec<u8>, Vec<Row>> {
    Udp::new(vec![row(53), row(0)])
}

fn from_you() -> Datagram {
    Datagram {
        addresses: Addresses::V4 {
            source: YOU,
            destination: ME,
        },
        protocol: 17,
        kind: Kind::Payload,
    }
}

fn udp_addresses(a: &Addresses) -> datagram::Addresses {
    match *a {
        Addresses::V4 {
            source,
            destination,
        } => datagram::Addresses::V4 {
            source: source.to_be_bytes(),
            destination: destination.to_be_bytes(),
        },
        Addresses::V6 {
            source,
            destination,
        } => datagram::Addresses::V6 {
            source: source.to_be_bytes(),
            destination: destination.to_be_bytes(),
        },
    }
}

fn datagram(a: &Addresses, from: u16, to: u16, data: &[u8], checksum: Checksum) -> Vec<u8> {
    let mut o = vec![0u8; 8 + data.len()];
    o[8..].copy_from_slice(data);
    assert!(datagram::write(
        &udp_addresses(a),
        from,
        to,
        checksum,
        &mut o
    ));
    o
}

#[test]
fn a_datagram_is_queued_for_its_port() {
    let mut u = layer();
    let d = from_you();
    let o = datagram(&d.addresses, 4000, 53, b"query", Checksum::Computed);
    assert_eq!(u.arrive(0, &d, &o), Arrival::Done);
    let s = &u.rows[0];
    assert_eq!(s.rx.front().unwrap().port, 4000);
    assert_eq!(s.rx.front_data(), b"query");
}

#[test]
fn a_datagram_for_no_port_is_refused() {
    let mut u = layer();
    let d = from_you();
    let o = datagram(&d.addresses, 4000, 54, b"x", Checksum::Computed);
    assert_eq!(
        u.arrive(0, &d, &o),
        Arrival::Refused(PortRefusal::Unreachable)
    );
}

#[test]
fn a_bad_checksum_is_dropped_and_none_is_taken_on_ipv4_only() {
    let mut u = layer();
    let d = from_you();
    let mut o = datagram(&d.addresses, 4000, 53, b"query", Checksum::Computed);
    o[9] ^= 1;
    assert_eq!(u.arrive(0, &d, &o), Arrival::Done);
    assert_eq!(u.rows[0].rx.len, 0);
    let none = datagram(&d.addresses, 4000, 53, b"query", Checksum::Omitted);
    u.arrive(0, &d, &none);
    assert_eq!(u.rows[0].rx.len, 1);
    let d6 = Datagram {
        addresses: Addresses::V6 {
            source: 2,
            destination: 1,
        },
        protocol: 17,
        kind: Kind::Payload,
    };
    let none6 = datagram(&d6.addresses, 4000, 53, b"query", Checksum::Omitted);
    u.arrive(0, &d6, &none6);
    assert_eq!(
        u.rows[0].rx.len, 1,
        "RFC 8200 8.1: a zero checksum on IPv6 is dropped"
    );
}

#[test]
fn queued_datagrams_are_written_with_their_checksum() {
    let mut u = layer();
    u.source4 = ME;
    let to = Addresses::V4 {
        source: 0,
        destination: YOU,
    };
    assert!(u.rows[0].tx.push(to, 4000, b"answer"));
    let h = u.prepare(0).expect("a datagram to send");
    assert_eq!(h.len, 14);
    assert_eq!(
        h.requested.addresses,
        Addresses::V4 {
            source: ME,
            destination: YOU
        }
    );
    let mut out = vec![0u8; h.len];
    u.emit(0, &mut out);
    let sent = Addresses::V4 {
        source: ME,
        destination: YOU,
    };
    assert_eq!(
        out,
        datagram(&sent, 53, 4000, b"answer", Checksum::Computed)
    );
    assert!(datagram::verify(&udp_addresses(&sent), &out));
    assert!(u.prepare(0).is_none());
}

#[test]
fn a_queue_wraps_and_refuses_when_full() {
    let mut q: Queue<Vec<Meta>, Vec<u8>> = Queue::new(vec![Meta::EMPTY; 4], vec![0; 16]);
    let a = Addresses::V4 {
        source: 1,
        destination: 2,
    };
    assert!(q.push(a, 1, &[1; 10]));
    assert!(!q.push(a, 1, &[2; 10]), "no room for a second run of ten");
    q.pop();
    assert!(q.push(a, 1, &[3; 10]));
    assert_eq!(q.front_data(), &[3; 10]);
    for _ in 0..3 {
        assert!(q.push(a, 1, &[]));
    }
    assert!(!q.push(a, 1, &[]), "four entries");
}

#[test]
fn an_icmp_error_is_kept_for_the_socket_that_sent_the_datagram() {
    let mut u = layer();
    let sent = Addresses::V4 {
        source: ME,
        destination: YOU,
    };
    let error = |message| Datagram {
        addresses: sent,
        protocol: 17,
        kind: Kind::Error(message),
    };
    let quoted = [0, 53, 0x10, 0, 0, 16, 0, 0];
    assert_eq!(
        u.arrive(0, &error(Message::Unreachable(3)), &quoted),
        Arrival::Done
    );
    assert_eq!(
        u.rows[0].error,
        Some(Reported {
            message: Message::Unreachable(3),
            addresses: sent,
            port: 4096,
        })
    );
    u.rows[0].error = None;
    u.arrive(0, &error(Message::Quench), &quoted);
    assert_eq!(
        u.rows[0].error, None,
        "RFC 6633 5: a Source Quench is discarded"
    );
    let other = [0, 54, 0x10, 0, 0, 16, 0, 0];
    assert_eq!(
        u.arrive(0, &error(Message::TimeExceeded(0)), &other),
        Arrival::Done,
        "no socket sent it: discarded, never refused"
    );
}
