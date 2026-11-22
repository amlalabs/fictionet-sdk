//! The UDP layer alone: datagrams checked and queued for the socket bound
//! to their port, refused for none, and queued datagrams written.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer};
use fictionet_interface_datagrams::{Datagram, Errored, LinkCast, Specific, Up, Upward};
use fictionet_layer_udp::{FromIp, Meta, Queue, Socket, Udp};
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

fn udp_addresses(source: Address, destination: Address) -> datagram::Addresses {
    match (source, destination) {
        (Address::V4(source), Address::V4(destination)) => datagram::Addresses::V4 {
            source,
            destination,
        },
        (Address::V6(source), Address::V6(destination)) => datagram::Addresses::V6 {
            source,
            destination,
        },
        _ => panic!("one family"),
    }
}

/// A UDP datagram's octets.
fn udp(
    source: Address,
    destination: Address,
    from: u16,
    to: u16,
    data: &[u8],
    checksum: Checksum,
) -> Vec<u8> {
    let mut o = vec![0u8; 8 + data.len()];
    o[8..].copy_from_slice(data);
    assert!(datagram::write(
        &udp_addresses(source, destination),
        from,
        to,
        checksum,
        &mut o
    ));
    o
}

/// An IP packet carrying `payload` (its header fields only as UDP reads
/// them: the addresses), and what IP hands up with it.
fn packet(source: Address, destination: Address, payload: &[u8]) -> (Vec<u8>, FromIp) {
    let mut p = match (source, destination) {
        (Address::V4(s), Address::V4(d)) => {
            let mut p = vec![0u8; 20];
            p[0] = 0x45;
            p[12..16].copy_from_slice(&s);
            p[16..20].copy_from_slice(&d);
            p
        }
        (Address::V6(s), Address::V6(d)) => {
            let mut p = vec![0u8; 40];
            p[0] = 0x60;
            p[8..24].copy_from_slice(&s);
            p[24..40].copy_from_slice(&d);
            p
        }
        _ => panic!("one family"),
    };
    let start = p.len() as u32;
    p.extend_from_slice(payload);
    let d = Datagram {
        packet: (),
        start,
        end: p.len() as u32,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    };
    (p, Up::Upward(Upward::Transport { protocol: 17, d }))
}

#[test]
fn a_datagram_is_queued_for_its_port() {
    let mut u = layer();
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let (p, below) = packet(
        you,
        me,
        &udp(you, me, 4000, 53, b"query", Checksum::Computed),
    );
    assert!(matches!(u.arrive(0, &below, &p), Arrival::Done));
    let s = &u.rows[0];
    let m = s.rx.front().unwrap();
    assert_eq!((m.port, m.remote, m.local), (4000, you, me));
    assert_eq!(s.rx.front_data(), b"query");
}

#[test]
fn a_datagram_for_no_port_is_refused() {
    let mut u = layer();
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let (p, below) = packet(you, me, &udp(you, me, 4000, 54, b"x", Checksum::Computed));
    assert!(matches!(u.arrive(0, &below, &p), Arrival::Refused(_)));
}

#[test]
fn a_bad_checksum_is_dropped_and_none_is_taken_on_ipv4_only() {
    let mut u = layer();
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let mut o = udp(you, me, 4000, 53, b"query", Checksum::Computed);
    o[9] ^= 1;
    let (p, below) = packet(you, me, &o);
    assert!(matches!(u.arrive(0, &below, &p), Arrival::Done));
    assert_eq!(u.rows[0].rx.len, 0);
    let (p, below) = packet(
        you,
        me,
        &udp(you, me, 4000, 53, b"query", Checksum::Omitted),
    );
    u.arrive(0, &below, &p);
    assert_eq!(u.rows[0].rx.len, 1);
    let (you6, me6) = (Address::v6(2), Address::v6(1));
    let (p, below) = packet(
        you6,
        me6,
        &udp(you6, me6, 4000, 53, b"query", Checksum::Omitted),
    );
    u.arrive(0, &below, &p);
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
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    assert!(u.rows[0].tx.push(Address::V4([0; 4]), you, 4000, b"answer"));
    let h = u.prepare(0).expect("a datagram to send");
    assert_eq!(h.len, 14);
    assert_eq!(
        (
            h.requested.source,
            h.requested.destination,
            h.requested.protocol
        ),
        (me, you, 17)
    );
    let mut out = vec![0u8; h.len];
    u.emit(0, &mut out);
    assert_eq!(out, udp(me, you, 53, 4000, b"answer", Checksum::Computed));
    assert!(datagram::verify(&udp_addresses(me, you), &out));
    assert!(u.prepare(0).is_none());
}

#[test]
fn a_queue_wraps_and_refuses_when_full() {
    let mut q: Queue<Vec<Meta>, Vec<u8>> = Queue::new(vec![Meta::EMPTY; 4], vec![0; 16]);
    let (a, b) = (Address::v4(1), Address::v4(2));
    assert!(q.push(a, b, 1, &[1; 10]));
    assert!(
        !q.push(a, b, 1, &[2; 10]),
        "no room for a second run of ten"
    );
    q.pop();
    assert!(q.push(a, b, 1, &[3; 10]));
    assert_eq!(q.front_data(), &[3; 10]);
    for _ in 0..3 {
        assert!(q.push(a, b, 1, &[]));
    }
    assert!(!q.push(a, b, 1, &[]), "four entries");
}

/// A change to IP's facts about a datagram.
type Edit = fn(&mut Datagram<()>);

/// What IP hands up with a datagram whose facts `edit` changes.
fn packet_with(
    source: Address,
    destination: Address,
    payload: &[u8],
    edit: impl FnOnce(&mut Datagram<()>),
) -> (Vec<u8>, FromIp) {
    let (p, below) = packet(source, destination, payload);
    let Up::Upward(Upward::Transport { protocol, mut d }) = below else {
        unreachable!()
    };
    edit(&mut d);
    (p, Up::Upward(Upward::Transport { protocol, d }))
}

#[test]
fn a_datagram_from_an_invalid_source_is_dropped() {
    let me = Address::v4(ME);
    for (source, edit) in [
        (0xe000_0001, (|_: &mut Datagram<()>| {}) as Edit),
        (u32::MAX, |_| {}),
        (0x7f00_0001, |_| {}),
        (YOU, |d| d.source_directed_broadcast = true),
    ] {
        let mut u = layer();
        let from = Address::v4(source);
        for port in [53, 54] {
            let o = udp(from, me, 4000, port, b"x", Checksum::Computed);
            let (p, below) = packet_with(from, me, &o, edit);
            assert!(
                matches!(u.arrive(0, &below, &p), Arrival::Done),
                "RFC 1122 4.1.3.6: {source:#x} to port {port}"
            );
        }
        assert_eq!(u.rows[0].rx.len, 0, "RFC 1122 4.1.3.6: {source:#x}");
    }
    let mut u = layer();
    let lo = Address::v4(0x7f00_0001);
    let o = udp(lo, lo, 4000, 53, b"x", Checksum::Computed);
    let (p, below) = packet_with(lo, lo, &o, |d| d.from_outside = false);
    u.arrive(0, &below, &p);
    assert_eq!(u.rows[0].rx.len, 1, "loopback from inside the host");
    let (one, two) = (Address::v6(1), Address::v6(2));
    let mut u = layer();
    let o = udp(one, two, 4000, 53, b"x", Checksum::Computed);
    let (p, below) = packet(one, two, &o);
    u.arrive(0, &below, &p);
    assert_eq!(u.rows[0].rx.len, 0, "RFC 4291 2.5.3: ::1 from outside");
}

#[test]
fn no_port_unreachable_where_rfc_1122_3_2_2_forbids_an_icmp_error() {
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let cases: [(Address, Address, Edit); 7] = [
        (you, Address::v4(u32::MAX), |_| {}),
        (you, Address::v4(0xe000_00fb), |_| {}),
        (Address::v4(0), me, |_| {}),
        (Address::v4(0xf000_0001), me, |_| {}),
        (you, me, |d| d.directed_broadcast = true),
        (you, me, |d| d.link = LinkCast::Broadcast),
        (Address::v6(2), Address::v6(0xff02 << 112 | 1), |_| {}),
    ];
    for (from, to, edit) in cases {
        let mut u = layer();
        let o = udp(from, to, 4000, 54, b"x", Checksum::Computed);
        let (p, below) = packet_with(from, to, &o, edit);
        assert!(
            matches!(u.arrive(0, &below, &p), Arrival::Done),
            "{from:?} to {to:?}"
        );
    }
}

#[test]
fn a_broadcast_goes_to_the_socket_bound_to_its_specific_destination() {
    let (you, me, all) = (Address::v4(YOU), Address::v4(ME), Address::v4(u32::MAX));
    let mut u = layer();
    u.rows[0].address = Some(me);
    let o = udp(you, all, 4000, 53, b"all", Checksum::Computed);
    let (p, below) = packet_with(you, all, &o, |d| d.specific = Specific::Own4([10, 0, 0, 1]));
    assert!(matches!(u.arrive(0, &below, &p), Arrival::Done));
    assert_eq!(u.rows[0].rx.front_data(), b"all");
    let (p, below) = packet_with(you, all, &o, |d| d.specific = Specific::Unknown);
    u.arrive(0, &below, &p);
    assert_eq!(
        u.rows[0].rx.len, 1,
        "with no specific destination only a socket of every address takes it"
    );
}

#[test]
fn a_datagram_udp_may_not_send_is_dropped_and_the_next_goes() {
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let none = Address::V4([0; 4]);
    let mut u = layer();
    u.size4_max = 28 + 8;
    assert!(u.rows[0].tx.push(none, you, 4000, b"no source yet"));
    assert!(
        u.prepare(0).is_none(),
        "RFC 1122 3.3.4.3: no source address"
    );
    assert_eq!(u.rows[0].tx.len, 0);
    u.source4 = ME;
    assert!(u.rows[0].tx.push(you, you, 4000, b"not ours"));
    assert!(
        u.rows[0]
            .tx
            .push(none, Address::v6(2), 4000, b"two families")
    );
    assert!(u.rows[0].tx.push(none, you, 4000, &[0; 29]));
    assert!(u.rows[0].tx.push(me, you, 4000, &[7; 28]));
    let h = u.prepare(0).expect("the last one fits");
    assert_eq!(h.len, 36);
    assert_eq!(u.rows[0].tx.len, 1);
    let mut out = vec![0u8; h.len];
    u.emit(0, &mut out);
    assert_eq!(out, udp(me, you, 53, 4000, &[7; 28], Checksum::Computed));
    assert!(u.prepare(0).is_none());
}

/// An ICMP error of `kind` and `code` from you to me, quoting the
/// datagram me sent from `from` to port 53, and what IP hands up with it.
fn icmp_error(kind: u8, code: u8, from: u16) -> (Vec<u8>, FromIp) {
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[8] = 64;
    p[9] = 1;
    p[12..16].copy_from_slice(&YOU.to_be_bytes());
    p[16..20].copy_from_slice(&ME.to_be_bytes());
    p.extend_from_slice(&[kind, code, 0, 0, 0, 0, 0, 0]);
    let mut quoted = vec![0u8; 20];
    quoted[0] = 0x45;
    quoted[9] = 17;
    quoted[12..16].copy_from_slice(&ME.to_be_bytes());
    quoted[16..20].copy_from_slice(&YOU.to_be_bytes());
    p.extend_from_slice(&quoted);
    p.extend_from_slice(&from.to_be_bytes());
    p.extend_from_slice(&[0, 53, 0, 16, 0, 0]);
    let e = Errored {
        packet: (),
        start: 20,
        upper: 48,
        end: p.len() as u32,
        protocol: 17,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    };
    (p, Up::Upward(Upward::Error { protocol: 17, e }))
}

#[test]
fn an_icmp_error_is_kept_for_the_socket_that_sent_the_datagram() {
    let mut u = layer();
    let (p, up) = icmp_error(3, 3, 53);
    assert!(matches!(u.arrive(0, &up, &p), Arrival::Done));
    let (e, to, port) = u.rows[0].error.take().expect("kept for port 53");
    assert_eq!((e.message.kind, e.message.code), (3, 3));
    assert_eq!(e.control.source, Address::v4(YOU));
    assert_eq!((to, port), (Address::v4(YOU), 53));
    let (p, up) = icmp_error(4, 0, 53);
    u.arrive(0, &up, &p);
    assert!(
        u.rows[0].error.is_none(),
        "RFC 6633 5: a Source Quench is discarded"
    );
    let (p, up) = icmp_error(11, 0, 54);
    assert!(
        matches!(u.arrive(0, &up, &p), Arrival::Done),
        "no socket sent it: discarded, never refused"
    );
    assert!(u.rows.iter().all(|r| r.error.is_none()));
}
