//! On a heap, a TCP socket takes its memory when it opens and gives it back
//! when its connection is over.

use std::net::Ipv4Addr;

use fictionet_core::Cidr;
use fictionet_net::error::{ConnectError, ListenError};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpListener, TcpStream};

use super::allocator::{Ledger, builder};

const TCP: TcpBuffers = TcpBuffers::new();

const ADDRESS: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 1);

/// The blocks of one socket: two buffers and three run tables.
const BLOCKS: usize = 5;

fn network<'l>(ledger: &'l Ledger, device: &mut Loopback) -> OwnedNet<&'l Ledger> {
    let mut net: Net<_, _, _, _> = builder()
        .allocator(ledger)
        .build(device, Instant::ZERO)
        .expect("a network");
    net.set_ip_addrs(&[Cidr::new(ADDRESS.into(), 24).expect("a prefix")])
        .expect("an address");
    net
}

/// Polls eight times at `ms`.
fn settle(net: &mut OwnedNet<&Ledger>, device: &mut Loopback, ms: i64) {
    for _ in 0..8 {
        net.poll(Instant::from_millis(ms), device);
    }
}

/// A listener, and a connection made on it.
fn connected(
    net: &mut OwnedNet<&Ledger>,
    device: &mut Loopback,
) -> (TcpListener, TcpStream, TcpStream) {
    let mut listener = net
        .listen(80, 1, TCP, TcpOptions::new())
        .expect("a listener");
    let client = net
        .connect((ADDRESS, 80), 5000, TCP, TcpOptions::new())
        .expect("a connection");
    settle(net, device, 0);
    let server = net.accept(&mut listener).expect("no refusal");
    (listener, client, server.expect("a client"))
}

#[test]
fn a_socket_takes_its_memory_when_it_opens() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let empty = ledger.live();
    let _first = net
        .listen(80, 1, TCP, TcpOptions::new())
        .expect("a listener");
    assert_eq!(ledger.live(), empty + BLOCKS);
    let _second = net
        .connect((ADDRESS, 80), 5000, TCP, TcpOptions::new())
        .expect("a connection");
    assert_eq!(ledger.live(), empty + 2 * BLOCKS);
}

#[test]
fn a_socket_closed_by_a_call_gives_its_memory_back_in_it() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let empty = ledger.live();
    let listener = net
        .listen(80, 1, TCP, TcpOptions::new())
        .expect("a listener");
    net.close(listener).expect("it was open");
    assert_eq!(ledger.live(), empty);
}

#[test]
fn a_connection_that_ends_in_a_poll_gives_its_memory_back_in_it() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let empty = ledger.live();
    let (listener, client, server) = connected(&mut net, &mut device);
    assert_eq!(ledger.live(), empty + 3 * BLOCKS);
    ledger.grant(0);
    net.close(client).expect("it was open");
    settle(&mut net, &mut device, 0);
    net.close(server).expect("it was open");
    settle(&mut net, &mut device, 0);
    // The end that closed second is over. The other waits four minutes for
    // segments still on their way (TIME-WAIT).
    assert_eq!(ledger.live(), empty + 2 * BLOCKS);
    settle(&mut net, &mut device, 241_000);
    assert_eq!(ledger.live(), empty + BLOCKS);
    net.close(listener).expect("it was open");
    assert_eq!(ledger.live(), empty);
}

#[test]
fn an_ended_connection_keeps_its_memory_until_it_is_closed() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let (_listener, client, server) = connected(&mut net, &mut device);
    assert_eq!(net.tcp_mut(&client).send(b"last words"), Ok(10));
    settle(&mut net, &mut device, 0);
    net.close(client).expect("it was open");
    net.tcp_mut(&server).shutdown().expect("it is open");
    settle(&mut net, &mut device, 0);
    settle(&mut net, &mut device, 241_000);
    let mut octets = [0; 16];
    assert_eq!(net.tcp_mut(&server).recv(&mut octets), Ok(10));
    assert_eq!(&octets[..10], b"last words");
    let before = ledger.live();
    net.close(server).expect("its handle was good");
    assert_eq!(ledger.live(), before - BLOCKS);
}

#[test]
fn a_refused_block_leaves_every_socket_as_it_was() {
    for granted in 0..BLOCKS {
        let ledger = Ledger::new(usize::MAX);
        let mut device = Loopback::new(Medium::Ip);
        let mut net = network(&ledger, &mut device);
        let mut listener = net
            .listen(80, 1, TCP, TcpOptions::new())
            .expect("a listener");
        let before = ledger.live();
        ledger.grant(granted);
        assert_eq!(
            net.listen(81, 1, TCP, TcpOptions::new()).err(),
            Some(ListenError::Full),
            "{granted}"
        );
        assert_eq!(ledger.live(), before, "{granted}");
        ledger.grant(granted);
        let refused = net
            .connect((ADDRESS, 80), 5000, TCP, TcpOptions::new())
            .err();
        assert_eq!(refused, Some(ConnectError::Full), "{granted}");
        assert_eq!(ledger.live(), before, "{granted}");
        ledger.grant(usize::MAX);
        let client = net
            .connect((ADDRESS, 80), 5000, TCP, TcpOptions::new())
            .expect("it is granted now");
        assert_eq!(net.tcp_mut(&client).send(b"hello"), Ok(5));
        settle(&mut net, &mut device, 0);
        let server = net.accept(&mut listener).expect("no refusal");
        let mut octets = [0; 9];
        let read = net.tcp_mut(&server.expect("a client")).recv(&mut octets);
        assert_eq!((read, &octets[..5]), (Ok(5), &b"hello"[..]));
    }
}

#[test]
fn a_refused_connect_gives_back_what_it_took() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let empty = ledger.live();
    let refused = net
        .connect((ADDRESS, 0), 5000, TCP, TcpOptions::new())
        .err();
    assert_eq!(refused, Some(ConnectError::Unaddressable));
    assert_eq!(ledger.live(), empty);
}

#[test]
fn a_place_is_used_again_and_no_more_memory_is_kept() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let empty = ledger.live();
    for _ in 0..50 {
        let (listener, client, server) = connected(&mut net, &mut device);
        net.abort(client).expect("it was open");
        settle(&mut net, &mut device, 0);
        net.abort(server).expect("its handle was good");
        net.close(listener).expect("it was open");
        settle(&mut net, &mut device, 0);
        assert_eq!(ledger.live(), empty);
    }
}
