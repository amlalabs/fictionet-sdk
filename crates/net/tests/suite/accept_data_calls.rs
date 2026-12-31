//! The native run beside `NetAccept.DataCallsMeet` and `ReadsThroughMeet`: each call that
//! moves octets, in every way a program can write it, each answer a program can get, and the calls
//! that are not translated.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use super::accept_socket_calls::{World, host, strangers, v4};
use super::allocator::FullNet;
use fictionet_core::{Address, Endpoint};
use fictionet_net::error::{RecvError, SendError, UdpRecvError, UdpSendError};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, TcpStream, UdpMetadata, UdpSocket};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

pub struct Dice(pub u64);

impl Dice {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }
}

/// Host 1's stream and host 2's, open.
fn open() -> (World, TcpStream) {
    let mut w = World::new();
    w.settle(1);
    let server = w.b.accept(&mut w.listener).unwrap().unwrap();
    w.settle(2);
    (w, server)
}

#[test]
fn accept_data_calls_move_the_octets_in_order() {
    let mut dice = Dice(0x9e37_79b9_7f4a_7c15);
    let (mut w, server) = open();
    let (mut next, mut under_way) = (0u8, VecDeque::new());
    let (mut short, mut empty, mut past, mut wrapped, mut across) = (0, 0, 0, 0, 0);
    // What the peeks showed and no call took yet.
    let mut shown = 0;
    let mut now = 10;
    for _ in 0..20_000 {
        let status = w.a.tcp(&w.client).status().unwrap();
        let room = status.send_capacity - status.send_queue;
        let wish = dice.below(3000);
        let data: Vec<u8> = (0..wish).map(|i| next.wrapping_add(i as u8)).collect();
        let mut stream = w.a.tcp_mut(&w.client);
        // A refused commit sends nothing. What it leaves of the room is not looked at.
        if let Ok(most) = stream.reserve().map(|lent| lent.len()) {
            assert_eq!(stream.commit(most + 1), Err(SendError::InvalidCount));
        }
        let sent = match dice.below(8) {
            0 => {
                let sent = wish.min(room);
                let answer = if sent == 0 && wish > 0 {
                    Err(SendError::WouldBlock)
                } else {
                    Ok(sent)
                };
                assert_eq!(stream.send(&data), answer, "all there is room for");
                short += usize::from(sent < wish);
                sent
            }
            1 => match stream.reserve() {
                Ok(lent) => {
                    assert!(!lent.is_empty() && lent.len() <= room);
                    let count = wish.min(lent.len());
                    lent[..count].copy_from_slice(&data[..count]);
                    lent[count..].fill(0xee);
                    stream.commit(count).unwrap();
                    assert_eq!(stream.commit(1), Err(SendError::InvalidCount), "used up");
                    count
                }
                Err(e) => {
                    assert_eq!((e, room), (SendError::WouldBlock, 0));
                    0
                }
            },
            2 => {
                let fill = |lent: &mut [u8]| {
                    let count = wish.min(lent.len());
                    lent[..count].copy_from_slice(&data[..count]);
                    (count, count)
                };
                match stream.send_with(fill) {
                    Ok(count) => count,
                    Err(e) => {
                        assert_eq!((e, room), (SendError::WouldBlock, 0));
                        0
                    }
                }
            }
            3 => {
                let too_many = stream.send_with(|lent| (lent.len() + 1, ()));
                let why = if room == 0 {
                    SendError::WouldBlock
                } else {
                    SendError::InvalidCount
                };
                assert_eq!(too_many, Err(why));
                0
            }
            _ => 0,
        };
        let queued = w.a.tcp(&w.client).status().unwrap().send_queue;
        assert_eq!(queued, status.send_queue + sent, "no more and no less");
        under_way.extend(&data[..sent]);
        next = next.wrapping_add(sent as u8);
        if dice.below(3) == 0 {
            now += 50;
            w.settle(now);
        }

        let ready = w.b.tcp(&server).status().unwrap().recv_queue;
        let first = match w.b.tcp(&server).peek(usize::MAX) {
            Ok(lent) => lent.to_vec(),
            Err(e) => {
                assert_eq!((e, ready), (RecvError::WouldBlock, 0));
                Vec::new()
            }
        };
        let again = w.b.tcp_mut(&server);
        assert_eq!(again.peek(usize::MAX).unwrap_or(&[]), first);
        assert_eq!(first.is_empty(), ready == 0);
        wrapped += usize::from(first.len() < ready);
        assert!(first.iter().eq(under_way.iter().take(first.len())));
        let most = dice.below(3000);
        let arrived = |answer| match ready {
            0 => Err(RecvError::WouldBlock),
            _ => Ok(answer),
        };
        let peeked = arrived(&first[..most.min(first.len())]);
        assert_eq!(w.b.tcp(&server).peek(most), peeked);
        assert_eq!(w.b.tcp_mut(&server).peek(most), peeked);
        let mut out = vec![0xcc; most];
        let copied = most.min(ready);
        let answer = arrived(&[]).map(|_| copied);
        assert_eq!(w.b.tcp_mut(&server).peek_slice(&mut out), answer);
        assert!(out[..copied].iter().eq(under_way.iter().take(copied)));
        assert!(out[copied..].iter().all(|&x| x == 0xcc));
        let mut again = vec![0xcc; most];
        assert_eq!(w.b.tcp_mut(&server).peek_slice(&mut again), answer);
        assert_eq!(out, again);
        shown = shown.max(copied);

        let mut stream = w.b.tcp_mut(&server);
        let most_taken = first.len().max(shown);
        let taken = match dice.below(8) {
            0 | 1 => {
                let mut again = vec![0xcc; most];
                assert_eq!(stream.recv(&mut again), answer, "as the peek said");
                assert_eq!(out, again);
                empty += usize::from(copied == 0);
                copied
            }
            2 => {
                let count = most.min(most_taken);
                stream.consume(count).unwrap();
                across += usize::from(count > first.len());
                count
            }
            3 => {
                let refused = stream.consume(most_taken + 1);
                assert_eq!(refused, Err(RecvError::InvalidCount));
                past += 1;
                0
            }
            4 => {
                let took = stream.recv_with(|lent| {
                    assert_eq!(lent, first);
                    (most.min(lent.len()), lent.len())
                });
                if ready == 0 {
                    assert_eq!(took, Err(RecvError::WouldBlock));
                } else {
                    assert_eq!(took, Ok(first.len()));
                }
                most.min(first.len())
            }
            5 => {
                let refused = stream.recv_with(|lent| (lent.len() + 1, ()));
                let why = if ready == 0 {
                    RecvError::WouldBlock
                } else {
                    RecvError::InvalidCount
                };
                assert_eq!(refused, Err(why));
                0
            }
            _ => 0,
        };
        let left = w.b.tcp(&server).status().unwrap().recv_queue;
        assert_eq!(left, ready - taken, "no more and no less");
        under_way.drain(..taken);
        shown = shown.saturating_sub(taken);
    }
    println!("short {short}, empty {empty}, past {past}, wrapped {wrapped}, across {across}");
    assert!(short > 50 && empty > 50 && past > 50 && wrapped > 50 && across > 50);
}

/// Every call that reads the stream answers `why`; the octets of a buffer stay.
fn no_read(net: &mut FullNet, stream: &TcpStream, why: RecvError) {
    let mut out = [7; 9];
    assert_eq!(net.tcp(stream).peek(usize::MAX), Err(why));
    assert_eq!(net.tcp(stream).peek(3), Err(why));
    assert_eq!(net.tcp_mut(stream).peek_slice(&mut out), Err(why));
    assert_eq!(net.tcp_mut(stream).recv(&mut out), Err(why));
    assert_eq!(net.tcp_mut(stream).recv_with(|_| (0, ())), Err(why));
    assert_eq!(out, [7; 9]);
}

/// Every call that reads the stream says that nothing came yet, as on an open connection with nothing to read; the
/// octets of a buffer stay, and no function is called.
fn nothing_yet(net: &mut FullNet, stream: &TcpStream) {
    let mut out = [7; 9];
    assert_eq!(net.tcp(stream).peek(usize::MAX), Err(RecvError::WouldBlock));
    assert_eq!(net.tcp(stream).peek(0), Err(RecvError::WouldBlock));
    for most in [9, 0] {
        let out = &mut out[..most];
        assert_eq!(
            net.tcp_mut(stream).peek_slice(out),
            Err(RecvError::WouldBlock)
        );
        assert_eq!(net.tcp_mut(stream).recv(out), Err(RecvError::WouldBlock));
    }
    let lent = net
        .tcp_mut(stream)
        .recv_with(|_| -> (usize, ()) { panic!("nothing to lend") });
    assert_eq!(lent, Err(RecvError::WouldBlock));
    assert_eq!(out, [7; 9]);
}

fn no_send(net: &mut FullNet, stream: &TcpStream, why: SendError) {
    let mut stream = net.tcp_mut(stream);
    assert_eq!(stream.send(b"x"), Err(why));
    assert_eq!(stream.reserve().map(|room| room.len()), Err(why));
    assert_eq!(stream.send_with(|_| (0, ())), Err(why));
}

#[test]
fn accept_data_calls_of_a_stream_that_does_not_carry() {
    // Not one of this network's.
    let mut w = World::new();
    let (stranger, _) = strangers();
    no_read(&mut w.a, &stranger, RecvError::InvalidHandle);
    no_send(&mut w.a, &stranger, SendError::InvalidHandle);
    let mut view = w.a.tcp_mut(&stranger);
    assert_eq!(view.consume(0), Err(RecvError::InvalidHandle));
    assert_eq!(view.commit(0), Err(SendError::InvalidHandle));

    // Before the handshake is done a read waits: "Queue for processing after entering ESTABLISHED state" (RFC 9293
    // 3.10.3, SYN-SENT).
    nothing_yet(&mut w.a, &w.client);
    // "Queue the data for transmission after entering ESTABLISHED state" (RFC 9293 3.10.2).
    assert_eq!(w.a.tcp_mut(&w.client).send(b"early"), Ok(5));

    // No socket listens there.
    let refused =
        w.a.connect(
            Endpoint::new(v4(2), 81),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    w.settle(1);
    no_read(&mut w.a, &refused, RecvError::Refused);
    no_send(&mut w.a, &refused, SendError::InvalidState);

    // The peer closed, and later has closed for good.
    let (mut w, server) = open();
    w.b.tcp_mut(&server).send(b"bye").unwrap();
    w.b.tcp_mut(&server).shutdown().unwrap();
    no_send(&mut w.b, &server, SendError::InvalidState);
    w.settle(20);
    let mut out = [0; 9];
    assert_eq!(w.a.tcp_mut(&w.client).recv(&mut out), Ok(3));
    assert_eq!(&out[..3], b"bye");
    no_read(&mut w.a, &w.client, RecvError::Finished);
    assert_eq!(w.a.tcp_mut(&w.client).send(b"on"), Ok(2), "half closed");

    // The peer reset it.
    let (mut w, server) = open();
    w.b.abort(server).unwrap();
    w.settle(20);
    no_read(&mut w.a, &w.client, RecvError::Reset);
    no_send(&mut w.a, &w.client, SendError::InvalidState);

    // The peer is gone.
    let (mut w, _server) = open();
    let options =
        w.a.tcp(&w.client)
            .options()
            .unwrap()
            .timeout(Some(fictionet_net::time::Duration::from_secs(5)));
    w.a.tcp_mut(&w.client).set_options(options).unwrap();
    w.a.tcp_mut(&w.client).send(b"anyone?").unwrap();
    for second in 1..30 {
        w.a.poll(Instant::from_secs(second), &mut w.wa);
    }
    no_read(&mut w.a, &w.client, RecvError::TimedOut);
}

#[test]
fn accept_data_calls_of_datagrams() {
    let (mut w, _server) = open();
    let (from, to) = (
        w.a.bind_udp(1000, UDP, UdpOptions::new()).unwrap(),
        w.b.bind_udp(2000, UDP, UdpOptions::new()).unwrap(),
    );
    let there = Endpoint::new(v4(2), 2000);
    let named = UdpMetadata::new(there, Some(v4(1)));

    // One datagram for each way to send, and for each way to name where it goes.
    let mut socket = w.a.udp_mut(&from);
    socket.send_to(b"one", there).unwrap();
    socket.send_to(b"second", (v4(2), 2000)).unwrap();
    socket.reserve(5, named).unwrap().copy_from_slice(b"third");
    socket.commit().unwrap();
    assert_eq!(socket.commit(), Err(UdpSendError::InvalidCount), "used up");
    let gave = socket.send_to_with(4, there, |room| {
        room.copy_from_slice(b"last");
        Some(17)
    });
    assert_eq!(gave, Ok(Some(17)));
    // The queue of four is full.
    let full = Err(UdpSendError::WouldBlock);
    assert_eq!(socket.send_to(b"no", there), full);
    assert_eq!(
        socket.reserve(2, there).map(|r| r.len()),
        Err(UdpSendError::WouldBlock)
    );
    w.settle(20);

    // One for each way to read.
    let mut out = [0; 16];
    let addresses = |to: UdpMetadata| (to.endpoint(), to.local_address());
    let sender = (Endpoint::new(v4(1), 1000), Some(v4(2)));
    let view = w.b.udp(&to);
    let (lent, whose) = view.peek().unwrap();
    assert_eq!((lent, addresses(whose)), (&b"one"[..], sender));
    let again = w.b.udp_mut(&to);
    let (lent, whose) = again.peek().unwrap();
    assert_eq!((lent, addresses(whose)), (&b"one"[..], sender));
    let (count, whose) = w.b.udp(&to).peek_slice(&mut out).unwrap();
    assert_eq!((&out[..count], addresses(whose)), (&b"one"[..], sender));
    let mut socket = w.b.udp_mut(&to);
    let (count, whose) = socket.recv_from(&mut out).unwrap();
    assert_eq!((&out[..count], addresses(whose)), (&b"one"[..], sender));
    // "nothing is copied and the datagram stays the oldest"
    let mut small = [9; 5];
    assert_eq!(
        socket.recv_from(&mut small).err(),
        Some(UdpRecvError::Truncated)
    );
    assert_eq!(
        socket.peek_slice(&mut small).err(),
        Some(UdpRecvError::Truncated)
    );
    assert_eq!(small, [9; 5]);
    let read = socket.recv_from_with(|lent, whose| (lent.to_vec(), addresses(whose)));
    assert_eq!(read, Ok((b"second".to_vec(), sender)));
    assert_eq!(socket.recv_from(&mut out).unwrap().0, 5);
    assert_eq!(&out[..5], b"third");
    assert_eq!(socket.recv_from(&mut out).unwrap().0, 4);
    assert_eq!(&out[..4], b"last");
    assert_eq!(
        socket.recv_from(&mut out).err(),
        Some(UdpRecvError::WouldBlock)
    );
    assert_eq!(
        socket.recv_from_with(|_, _| ()),
        Err(UdpRecvError::WouldBlock)
    );
    assert_eq!(socket.peek().err(), Some(UdpRecvError::WouldBlock));
    assert_eq!(
        socket.peek_slice(&mut out).err(),
        Some(UdpRecvError::WouldBlock)
    );

    // What no socket may send; a reservation that stands is not lost by it.
    let mut socket = w.a.udp_mut(&from);
    socket.reserve(4, there).unwrap().copy_from_slice(b"held");
    let nowhere = Endpoint::new(Address::V4([0, 0, 0, 0]), 2000);
    for (len, to, why) in [
        (4, nowhere, UdpSendError::Unaddressable),
        (4, Endpoint::new(v4(2), 0), UdpSendError::Unaddressable),
        (65_536, there, UdpSendError::TooLarge),
    ] {
        let refused = socket.reserve(len, to).map(|room| room.len());
        assert_eq!(refused, Err(why), "{len} to {to}");
    }
    socket.commit().unwrap();
    assert_eq!(
        socket.send_to(b"x", nowhere),
        Err(UdpSendError::Unaddressable)
    );
    let dropped = socket.send_to_with(3, there, |_| None::<()>);
    assert_eq!(dropped, Ok(None));
    w.settle(21);
    let mut socket = w.b.udp_mut(&to);
    assert_eq!(socket.recv_from(&mut out).unwrap().0, 4);
    assert_eq!(&out[..4], b"held");
    assert_eq!(
        socket.recv_from(&mut out).err(),
        Some(UdpRecvError::WouldBlock)
    );

    let (_, stranger) = strangers();
    let dead = UdpRecvError::InvalidHandle;
    assert_eq!(w.a.udp(&stranger).peek().err(), Some(dead));
    assert_eq!(w.a.udp(&stranger).peek_slice(&mut out).err(), Some(dead));
    let mut socket = w.a.udp_mut(&stranger);
    assert_eq!(socket.recv_from(&mut out).err(), Some(dead));
    assert_eq!(socket.recv_from_with(|_, _| ()), Err(dead));
    let dead = UdpSendError::InvalidHandle;
    assert_eq!(socket.send_to(b"x", there), Err(dead));
    assert_eq!(socket.reserve(1, there).map(|room| room.len()), Err(dead));
    assert_eq!(socket.commit(), Err(dead));
}

/// The native run beside `ProgramOf.next`: the datagram a peek showed stays the one shown until it
/// is taken, whatever arrives behind it, and a socket bound after a close sees none of the old ones.
#[test]
fn a_datagram_shown_stays_the_oldest_until_it_is_taken() {
    let (mut w, _server) = open();
    let (from, to) = (
        w.a.bind_udp(1000, UDP, UdpOptions::new()).unwrap(),
        w.b.bind_udp(2000, UDP, UdpOptions::new()).unwrap(),
    );
    let there = Endpoint::new(v4(2), 2000);
    let shown = |w: &World, to: &UdpSocket| w.b.udp(to).peek().map(|(lent, _)| lent.to_vec());
    let mut out = [0; 16];

    w.a.udp_mut(&from).send_to(b"one", there).unwrap();
    w.a.udp_mut(&from).send_to(b"second", there).unwrap();
    w.settle(20);
    assert_eq!(shown(&w, &to), Ok(b"one".to_vec()));
    assert_eq!(shown(&w, &to), Ok(b"one".to_vec()), "shown again");
    w.a.udp_mut(&from).send_to(b"third", there).unwrap();
    w.settle(21);
    assert_eq!(shown(&w, &to), Ok(b"one".to_vec()), "after a delivery");
    assert_eq!(w.b.udp_mut(&to).recv_from(&mut out).unwrap().0, 3);
    assert_eq!(&out[..3], b"one", "the one shown is the one taken");
    assert_eq!(shown(&w, &to), Ok(b"second".to_vec()), "then the next");

    // Closed with two waiting: the next socket on the port is shown neither.
    w.b.close(to).unwrap();
    let next = w.b.bind_udp(2000, UDP, UdpOptions::new()).unwrap();
    assert_eq!(shown(&w, &next), Err(UdpRecvError::WouldBlock));
    w.a.udp_mut(&from).send_to(b"fresh", there).unwrap();
    w.settle(22);
    assert_eq!(shown(&w, &next), Ok(b"fresh".to_vec()));
}

#[test]
fn accept_data_calls_to_every_host() {
    let (_, mut wire) = host(1);
    let mut net = Net::builder(
        fictionet_net::address::HardwareAddress::Ip,
        super::secrets_of(1, 1),
    )
    .tcp_capacity(1)
    .udp_capacity(2)
    .acquiring()
    .build(&mut wire, Instant::ZERO)
    .unwrap();
    let one = UDP.datagrams(1);
    let socket = net.bind_udp(68, one, UdpOptions::new()).unwrap();
    let socket = net.start_bootstrap(socket).ok().unwrap();
    for turn in 0..2 {
        if turn == 0 {
            net.send_broadcast(&socket, 67, b"who am I").unwrap();
        } else {
            let gave = net.send_broadcast_with(&socket, 67, 8, |room| {
                room.copy_from_slice(b"who am I");
                Some(5)
            });
            assert_eq!(gave, Ok(Some(5)));
        }
        let full = net.send_broadcast(&socket, 67, b"again");
        assert_eq!(full, Err(UdpSendError::WouldBlock));
        net.poll(Instant::from_millis(turn), &mut wire);
        let sent = wire.tx.pop().unwrap();
        assert_eq!(sent[12..20], [0, 0, 0, 0, 255, 255, 255, 255]);
        assert_eq!(sent[20..24], [0, 68, 0, 67]);
        assert_eq!(&sent[28..], b"who am I");
        assert!(wire.tx.is_empty(), "one datagram");
    }
    let long = [0; 1473];
    assert_eq!(
        net.send_broadcast(&socket, 67, &long),
        Err(UdpSendError::TooLarge)
    );
    assert_eq!(
        net.send_broadcast(&socket, 0, b"x"),
        Err(UdpSendError::Unaddressable)
    );
}
