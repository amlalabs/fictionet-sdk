//! On a heap, TCP sockets are not limited in number: a call that opens one
//! takes more memory when the table is full, and a poll makes no table larger.

use std::net::Ipv4Addr;

use fictionet_core::Cidr;
use fictionet_net::error::{ConnectError, ListenError};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpListener};

use super::allocator::{Ledger, builder};

const TCP: TcpBuffers = TcpBuffers::new();

const ADDRESS: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 1);

/// Requests for one more socket: room in two tables, and five blocks for the
/// buffers and run tables of the connection.
const REQUESTS: usize = 7;

fn network<'l>(ledger: &'l Ledger, device: &mut Loopback) -> OwnedNet<&'l Ledger> {
    let mut net: Net<_, _, _, _> = builder()
        .allocator(ledger)
        .build(device, Instant::ZERO)
        .expect("a network");
    net.set_ip_addrs(&[Cidr::new(ADDRESS.into(), 24).expect("a prefix")])
        .expect("an address");
    net
}

#[test]
fn connections_past_the_first_room_open_and_carry_data() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let mut listener = net
        .listen(80, 1, TCP, TcpOptions::new())
        .expect("a listener");
    let mut ends = Vec::new();
    for port in 5000..5020 {
        let client = net
            .connect((ADDRESS, 80), port, TCP, TcpOptions::new())
            .expect("a connection");
        // Octets wait in each client while the table moves for the next one.
        assert_eq!(net.tcp_mut(&client).send(b"hello"), Ok(5));
        ledger.grant(0);
        for _ in 0..8 {
            net.poll(Instant::ZERO, &mut device);
        }
        ledger.grant(usize::MAX);
        let server = net.accept(&mut listener).expect("no refusal");
        ends.push((client, server.expect("a client")));
    }
    for (_, server) in &ends {
        let mut octets = [0; 9];
        assert_eq!(net.tcp_mut(server).recv(&mut octets), Ok(5));
        assert_eq!(&octets[..5], b"hello");
    }
    drop(net);
    assert_eq!(ledger.live(), 0);
}

/// A network in which every TCP socket there is a place for listens, from port 80 on.
/// The allocator grants nothing more.
fn all_listen<'l>(
    ledger: &'l Ledger,
    device: &mut Loopback,
) -> (OwnedNet<&'l Ledger>, Vec<TcpListener>) {
    let mut net = network(ledger, device);
    let open = (80..83).map(|port| {
        net.listen(port, 1, TCP, TcpOptions::new())
            .expect("a place")
    });
    let open = open.collect();
    ledger.grant(0);
    (net, open)
}

#[test]
fn a_refused_request_leaves_the_sockets_as_they_were() {
    for granted in 0..REQUESTS {
        for connects in [false, true] {
            let ledger = Ledger::new(usize::MAX);
            let mut device = Loopback::new(Medium::Ip);
            let (mut net, mut open) = all_listen(&ledger, &mut device);
            ledger.grant(granted);
            if connects {
                let refused = net
                    .connect((ADDRESS, 80), 5000, TCP, TcpOptions::new())
                    .err();
                assert_eq!(refused, Some(ConnectError::Full), "{granted}");
            } else {
                assert_eq!(
                    net.listen(700, 1, TCP, TcpOptions::new()).err(),
                    Some(ListenError::Full),
                    "{granted}"
                );
            }
            ledger.grant(usize::MAX);
            let _client = net
                .connect((ADDRESS, 80), 5000, TCP, TcpOptions::new())
                .expect("it is granted now");
            for _ in 0..8 {
                net.poll(Instant::ZERO, &mut device);
            }
            let server = net.accept(&mut open[0]).expect("no refusal");
            assert!(server.is_some(), "the open sockets work");
            drop(net);
            assert_eq!(ledger.live(), 0);
        }
    }
}

#[test]
fn a_refused_accept_hands_the_connection_over_and_listens_later() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let (mut net, mut open) = all_listen(&ledger, &mut device);
    ledger.grant(usize::MAX);
    let _client = net
        .connect((ADDRESS, 80), 5000, TCP, TcpOptions::new())
        .expect("a connection");
    for _ in 0..8 {
        net.poll(Instant::ZERO, &mut device);
    }
    ledger.grant(0);
    let server = net.accept(&mut open[0]).expect("no refusal");
    assert!(server.is_some());
    assert_eq!(net.listener(&open[0]).is_listening(), Ok(false));
    ledger.grant(usize::MAX);
    assert!(net.accept(&mut open[0]).expect("no refusal").is_none());
    assert_eq!(net.listener(&open[0]).is_listening(), Ok(true));
}

#[test]
fn a_table_that_can_not_double_grows_by_one() {
    // Each of the two tables asks for twice as much first, and then for one place.
    for granted in [0, 1] {
        let ledger = Ledger::new(usize::MAX);
        let mut device = Loopback::new(Medium::Ip);
        let (mut net, _open) = all_listen(&ledger, &mut device);
        ledger.grant(usize::MAX);
        ledger.refuse_one_after(granted);
        assert!(
            net.listen(700, 1, TCP, TcpOptions::new()).is_ok(),
            "{granted}"
        );
    }
}
