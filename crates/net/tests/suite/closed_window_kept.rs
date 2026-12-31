//! RFC 9293 3.8.6.1 (MUST-37): a connection stays open as long as its peer answers the probes of a
//! closed window. RFC 6429 lets a system that runs short abort one; this host never does.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Net;
use fictionet_net::error::{ConnectError, RecvError};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;

use super::accept_wire::{ACK, FIN, ISS, RST, SYN, Wire, peer, read};
use super::allocator::{Ledger, builder};

const TCP: TcpBuffers = TcpBuffers::new();
const DAY: i64 = 24 * 60 * 60 * 1000;

/// The peer keeps its window closed for a day and answers every probe, while the system has no
/// memory for one more connection. The text that waited goes when the window opens.
#[test]
fn a_connection_behind_a_closed_window_is_kept_when_memory_runs_out() {
    let ledger = Ledger::new(usize::MAX);
    let mut wire = Wire::new(Medium::Ip);
    let mut net: Net<_, _, _, _> = builder()
        .allocator(&ledger)
        .build(&mut wire, Instant::ZERO)
        .expect("a network");
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).expect("a prefix")])
        .expect("an address");
    let there = Endpoint::new(Address::V4([10, 0, 0, 9]), 80);
    let stream = net
        .connect(there, LocalPort::Any, TCP, TcpOptions::new())
        .expect("a connection");
    net.poll(Instant::ZERO, &mut wire);
    let (port, syn) = read(&wire.tx.remove(0)).expect("a segment");
    assert_eq!(syn.flags, SYN);
    let number = syn.seq.wrapping_add(1);
    wire.rx.push(peer(port, ISS, number, SYN | ACK, 0, b""));
    net.poll(Instant::ZERO, &mut wire);
    wire.tx.clear();
    assert_eq!(net.tcp_mut(&stream).send(b"waits"), Ok(5));

    ledger.grant(0);
    let mut now = Instant::ZERO;
    let mut probes = 0;
    while let Some(at) = net.poll_at(now).filter(|at| at.total_millis() < DAY) {
        now = at;
        net.poll(now, &mut wire);
        for packet in std::mem::take(&mut wire.tx) {
            let (_, probe) = read(&packet).expect("a segment");
            assert_eq!(probe.flags & (FIN | RST), 0, "at {now:?}");
            assert!(probe.text.is_empty(), "at {now:?}");
            probes += 1;
            wire.rx.push(peer(port, ISS + 1, number, ACK, 0, b""));
        }
        net.poll(now, &mut wire);
        assert_eq!(
            net.tcp_mut(&stream).recv(&mut [0]),
            Err(RecvError::WouldBlock),
            "at {now:?}"
        );
        assert!(matches!(
            net.connect(there, LocalPort::Any, TCP, TcpOptions::new()),
            Err(ConnectError::Full)
        ));
    }
    // At most a minute lies between two probes.
    assert!(probes >= 24 * 60, "{probes} probes");

    wire.rx.push(peer(port, ISS + 1, number, ACK, 100, b""));
    net.poll(now, &mut wire);
    let sent: Vec<_> = wire.tx.iter().filter_map(|packet| read(packet)).collect();
    assert_eq!(sent.len(), 1);
    assert_eq!(
        (sent[0].1.seq, &sent[0].1.text[..]),
        (number, &b"waits"[..])
    );
}
