//! The UDP layer alone: datagrams checked and queued for the socket bound
//! to their port, refused for none, and queued datagrams written.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Arrival, Layer};
use fictionet_layer_boundary::{Addresses, Datagram, PortRefusal};
use fictionet_layer_udp::{Meta, Queue, Socket, Udp};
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
    u.size4_max = 1480;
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

fn v4(source: u32, destination: u32) -> Datagram {
    Datagram {
        addresses: Addresses::V4 {
            source,
            destination,
        },
        protocol: 17,
    }
}

#[test]
fn a_datagram_from_a_group_or_loopback_source_is_dropped() {
    for source in [0xe000_0001, u32::MAX, 0x7f00_0001] {
        let mut u = layer();
        let d = v4(source, ME);
        let to_socket = datagram(&d.addresses, 4000, 53, b"x", Checksum::Computed);
        assert_eq!(u.arrive(0, &d, &to_socket), Arrival::Done);
        assert_eq!(u.rows[0].rx.len, 0, "RFC 1122 4.1.3.6: {source:#x}");
        let to_none = datagram(&d.addresses, 4000, 54, b"x", Checksum::Computed);
        assert_eq!(u.arrive(0, &d, &to_none), Arrival::Done);
    }
    let mut u = layer();
    let d = Datagram {
        addresses: Addresses::V6 {
            source: 1,
            destination: 2,
        },
        protocol: 17,
    };
    let o = datagram(&d.addresses, 4000, 53, b"x", Checksum::Computed);
    assert_eq!(u.arrive(0, &d, &o), Arrival::Done);
    assert_eq!(u.rows[0].rx.len, 0, "RFC 4291 2.5.3: ::1 from outside");
}

#[test]
fn no_port_unreachable_where_rfc_1122_3_2_2_forbids_an_icmp_error() {
    for (source, destination) in [
        (YOU, u32::MAX),
        (YOU, 0xe000_00fb),
        (0, ME),
        (0xf000_0001, ME),
    ] {
        let mut u = layer();
        let d = v4(source, destination);
        let o = datagram(&d.addresses, 4000, 54, b"x", Checksum::Computed);
        assert_eq!(
            u.arrive(0, &d, &o),
            Arrival::Done,
            "{source:#x} to {destination:#x}"
        );
    }
    let mut u = layer();
    let d = Datagram {
        addresses: Addresses::V6 {
            source: 2,
            destination: 0xff02 << 112 | 1,
        },
        protocol: 17,
    };
    let o = datagram(&d.addresses, 4000, 54, b"x", Checksum::Computed);
    assert_eq!(u.arrive(0, &d, &o), Arrival::Done);
}

#[test]
fn a_broadcast_goes_to_the_socket_bound_to_the_interface_address() {
    let mut u = layer();
    u.source4 = ME;
    u.rows[0].address = Some(Addresses::V4 {
        source: ME,
        destination: 0,
    });
    let d = v4(YOU, u32::MAX);
    let o = datagram(&d.addresses, 4000, 53, b"all", Checksum::Computed);
    assert_eq!(u.arrive(0, &d, &o), Arrival::Done);
    assert_eq!(u.rows[0].rx.front_data(), b"all");
    u.source4 = 0;
    let o = datagram(&d.addresses, 4000, 53, b"none", Checksum::Computed);
    u.arrive(0, &d, &o);
    assert_eq!(
        u.rows[0].rx.len, 1,
        "with no interface address there is no specific destination"
    );
}

#[test]
fn a_datagram_udp_may_not_send_is_dropped_and_the_next_goes() {
    let mut u = layer();
    u.size4_max = 28 + 8;
    let to = |source| Addresses::V4 {
        source,
        destination: YOU,
    };
    assert!(u.rows[0].tx.push(to(0), 4000, b"no source yet"));
    assert!(
        u.prepare(0).is_none(),
        "RFC 1122 3.3.4.3: no source address"
    );
    assert_eq!(u.rows[0].tx.len, 0);
    u.source4 = ME;
    assert!(u.rows[0].tx.push(to(YOU), 4000, b"not ours"));
    assert!(u.rows[0].tx.push(to(0), 4000, &[0; 29]));
    assert!(u.rows[0].tx.push(to(ME), 4000, &[7; 28]));
    let h = u.prepare(0).expect("the last one fits");
    assert_eq!(h.len, 36);
    assert_eq!(u.rows[0].tx.len, 1);
    let mut out = vec![0u8; h.len];
    u.emit(0, &mut out);
    assert_eq!(
        out,
        datagram(&to(ME), 53, 4000, &[7; 28], Checksum::Computed)
    );
    assert!(u.prepare(0).is_none());
}
