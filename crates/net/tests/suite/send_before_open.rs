//! SEND before the handshake is done (RFC 9293 section 3.10.2): the octets
//! written in place in SYN-SENT and SYN-RECEIVED are queued, go once the
//! connection is established, and arrive once and in order. Each rule runs
//! on owned and on borrowed memory.

use fictionet_core::{Address, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{RecvError, SendError};
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, TcpStream};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::tcp_read_after_end::{BUFFER, LIMITS, Port, TCP, World, secrets};

/// Writes `data` at the start of the send room and commits it.
fn queue<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    s: &TcpStream,
    data: &[u8],
) -> Result<(), SendError> {
    let mut tcp = net.tcp_mut(s);
    tcp.reserve()?[..data.len()].copy_from_slice(data);
    tcp.commit(data.len())
}

/// Every octet ready on `s`, taken run by run.
fn take<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    s: &TcpStream,
) -> Vec<u8> {
    let mut got = Vec::new();
    while let Ok(()) = net.tcp_mut(s).recv_with(|run| {
        got.extend_from_slice(run);
        (run.len(), ())
    }) {}
    got
}

/// Both send calls refuse with `error`.
fn refused<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    s: &TcpStream,
    error: SendError,
) {
    let mut tcp = net.tcp_mut(s);
    assert_eq!(tcp.reserve().err(), Some(error));
    assert_eq!(tcp.send_with(|_| (1, ())), Err(error));
}

fn state<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &Net<TM, UM, LM, IM>,
    s: &TcpStream,
) -> State {
    net.tcp(s).status().unwrap().state
}

/// `$rule` on owned and on borrowed memory.
macro_rules! on_each_memory {
    ($($rule:ident),* $(,)?) => {$(
        #[test]
        fn $rule() {
            let mut port = Port::default();
            let net = Net::builder(HardwareAddress::Ip, secrets(1)).build(&mut port, Instant::ZERO).unwrap();
            rules::$rule(World::new(net, port));

            let mut port = Port::default();
            let mut memory = super::memory::octets_for(&LIMITS);
            let net = Net::builder_in(HardwareAddress::Ip, secrets(1), LIMITS).build_in(&mut memory, &mut port, Instant::ZERO).unwrap();
            rules::$rule(World::new(net, port));
        }
    )*};
}

on_each_memory!(
    in_syn_sent_the_octets_wait_for_the_handshake,
    in_syn_received_the_octets_wait_for_the_handshake,
    the_send_buffer_fills_before_the_handshake,
    a_refused_open_takes_no_more,
    an_open_reset_in_syn_received_takes_no_more,
    after_our_close_nothing_more_is_taken,
    a_shutdown_in_syn_sent_drops_the_octets,
    a_shutdown_in_syn_received_sends_the_octets_first,
);

mod rules {
    use super::*;

    const HERE: Address = Address::V4([10, 0, 0, 1]);
    const THERE: Address = Address::V4([10, 0, 0, 2]);

    /// Two opens that cross (RFC 9293 section 3.5): both ends, each in
    /// SYN-RECEIVED, their SYN-ACKs not yet carried.
    fn crossed<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        w: &mut World<TM, UM, LM, IM>,
    ) -> (TcpStream, TcpStream) {
        let ours = w
            .net
            .connect(Endpoint::new(THERE, 702), 701, TCP, TcpOptions::new())
            .unwrap();
        let theirs = w
            .peer
            .connect(Endpoint::new(HERE, 701), 702, TCP, TcpOptions::new())
            .unwrap();
        w.now += 1;
        let now = Instant::from_millis(w.now);
        w.net.poll(now, &mut w.port);
        w.peer.poll(now, &mut w.peer_port);
        // Each end's SYN reaches the other; what they answer waits.
        w.peer_port.rx.extend(core::mem::take(&mut w.port.tx));
        w.port.rx.extend(core::mem::take(&mut w.peer_port.tx));
        w.net.poll(now, &mut w.port);
        w.peer.poll(now, &mut w.peer_port);
        assert_eq!(state(&w.net, &ours), State::SynReceived);
        assert_eq!(state(&w.peer, &theirs), State::SynReceived);
        (ours, theirs)
    }

    pub fn in_syn_sent_the_octets_wait_for_the_handshake<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let mut listener = w.peer.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let ours = w
            .net
            .connect(
                Endpoint::new(THERE, 80),
                LocalPort::Any,
                TCP,
                TcpOptions::new(),
            )
            .unwrap();
        assert_eq!(state(&w.net, &ours), State::SynSent);
        assert_eq!(queue(&mut w.net, &ours, b"one "), Ok(()));
        // The SYN is out and unanswered.
        w.net.poll(Instant::from_millis(w.now), &mut w.port);
        assert_eq!(state(&w.net, &ours), State::SynSent);
        assert_eq!(queue(&mut w.net, &ours, b"two "), Ok(()));
        let wrote = w.net.tcp_mut(&ours).send_with(|room| {
            room[..5].copy_from_slice(b"three");
            (5, 5)
        });
        assert_eq!(wrote, Ok(5));
        assert_eq!(w.net.tcp(&ours).status().unwrap().send_queue, 13);
        w.settle();
        let theirs = w.peer.accept(&mut listener).unwrap().expect("accepted");
        assert_eq!(take(&mut w.peer, &theirs), b"one two three");
        // Once: nothing of it comes again.
        w.run(5000);
        assert_eq!(take(&mut w.peer, &theirs), b"");
        assert_eq!(w.net.tcp(&ours).status().unwrap().send_queue, 0);
    }

    pub fn in_syn_received_the_octets_wait_for_the_handshake<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = crossed(&mut w);
        assert_eq!(queue(&mut w.net, &ours, b"one "), Ok(()));
        assert_eq!(queue(&mut w.net, &ours, b"two"), Ok(()));
        assert_eq!(w.net.tcp(&ours).status().unwrap().send_queue, 7);
        w.settle();
        assert_eq!(state(&w.net, &ours), State::Established);
        assert_eq!(take(&mut w.peer, &theirs), b"one two");
        w.run(5000);
        assert_eq!(take(&mut w.peer, &theirs), b"");
    }

    pub fn the_send_buffer_fills_before_the_handshake<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let mut listener = w.peer.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let ours = w
            .net
            .connect(
                Endpoint::new(THERE, 80),
                LocalPort::Any,
                TCP,
                TcpOptions::new(),
            )
            .unwrap();
        let mut sent = Vec::new();
        loop {
            let from = sent.len();
            let run = w.net.tcp_mut(&ours).send_with(|room| {
                for (i, octet) in room.iter_mut().enumerate() {
                    *octet = (from + i) as u8;
                }
                (room.len(), room.to_vec())
            });
            match run {
                Ok(run) => sent.extend(run),
                Err(e) => {
                    assert_eq!(e, SendError::WouldBlock, "full, not refused");
                    break;
                }
            }
        }
        assert_eq!(sent.len(), BUFFER);
        w.settle();
        let theirs = w.peer.accept(&mut listener).unwrap().expect("accepted");
        let mut got = take(&mut w.peer, &theirs);
        for _ in 0..50 {
            w.run(100);
            got.extend(take(&mut w.peer, &theirs));
        }
        assert_eq!(got, sent);
    }

    pub fn a_refused_open_takes_no_more<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let ours = w
            .net
            .connect(
                Endpoint::new(THERE, 81),
                LocalPort::Any,
                TCP,
                TcpOptions::new(),
            )
            .unwrap();
        assert_eq!(queue(&mut w.net, &ours, b"lost"), Ok(()));
        assert!(w.net.tcp_mut(&ours).reserve().is_ok());
        w.settle();
        assert_eq!(state(&w.net, &ours), State::Closed);
        assert_eq!(w.net.tcp_mut(&ours).commit(1), Err(SendError::InvalidCount));
        refused(&mut w.net, &ours, SendError::InvalidState);
        let read = w.net.tcp_mut(&ours).recv_with(|run| (run.len(), ()));
        assert_eq!(read, Err(RecvError::Refused));
    }

    pub fn an_open_reset_in_syn_received_takes_no_more<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = crossed(&mut w);
        assert_eq!(queue(&mut w.net, &ours, b"lost"), Ok(()));
        // The peer's SYN-ACK is lost; its reset arrives.
        w.peer_port.tx.clear();
        w.port.tx.clear();
        w.peer.abort(theirs).unwrap();
        w.settle();
        assert_eq!(state(&w.net, &ours), State::Closed);
        refused(&mut w.net, &ours, SendError::InvalidState);
    }

    pub fn after_our_close_nothing_more_is_taken<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, _theirs) = crossed(&mut w);
        assert_eq!(queue(&mut w.net, &ours, b"last"), Ok(()));
        w.net.tcp_mut(&ours).shutdown().unwrap();
        refused(&mut w.net, &ours, SendError::InvalidState);
    }

    /// "Delete the TCB" (RFC 9293 section 3.10.4, SYN-SENT).
    pub fn a_shutdown_in_syn_sent_drops_the_octets<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let mut listener = w.peer.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let to = Endpoint::new(THERE, 80);
        let ours = w.net.connect(to, 701, TCP, TcpOptions::new()).unwrap();
        w.net.poll(Instant::from_millis(w.now), &mut w.port);
        assert_eq!(queue(&mut w.net, &ours, b"lost"), Ok(()));
        w.net.tcp_mut(&ours).shutdown().unwrap();
        assert_eq!(state(&w.net, &ours), State::Closed);
        w.run(5000);
        assert!(w.peer.accept(&mut listener).unwrap().is_none());
    }

    /// "otherwise, queue for processing after entering ESTABLISHED state" (the same section,
    /// SYN-RECEIVED).
    pub fn a_shutdown_in_syn_received_sends_the_octets_first<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = crossed(&mut w);
        assert_eq!(queue(&mut w.net, &ours, b"last"), Ok(()));
        w.net.tcp_mut(&ours).shutdown().unwrap();
        w.settle();
        assert_eq!(take(&mut w.peer, &theirs), b"last");
        let end = w.peer.tcp_mut(&theirs).recv(&mut [0; 8]);
        assert_eq!(end, Err(RecvError::Finished));
    }
}
