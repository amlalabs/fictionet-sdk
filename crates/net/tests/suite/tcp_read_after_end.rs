//! What a TCP socket reads once its connection has ended, or once both sides
//! have closed it: the octets it received in order first, then the end, the
//! same answer from every read call every time. Each rule runs on owned and on
//! borrowed memory; the peer is a second network on one in-memory IP link.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_net::memory::{IpMemory, LinkMemory};
use std::collections::VecDeque;

use super::allocator::build_full;
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{CloseError, ListenError, RecvError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Limits, Net, OwnedNet, Secrets, TcpListener, TcpStream};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

pub(super) const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(BUFFER).send_bytes(BUFFER);

pub(super) const BUFFER: usize = 4096;
pub(super) const LIMITS: Limits<'_> = Limits::new().tcp(&[(2, TCP)]);

/// One end of the link.
#[derive(Default)]
pub(super) struct Port {
    pub(super) rx: VecDeque<Vec<u8>>,
    pub(super) tx: VecDeque<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.tx.push_back(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

pub(super) const fn secrets(last: u8) -> Secrets {
    Secrets {
        tcp_sequence_numbers: [last; 32],
        tcp_ports: [last ^ 1; 32],
        udp_ports: [5; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [last ^ 2; 32],
        duplicate_address_nonces: [last ^ 3; 32],
    }
}

/// The network under test, 10.0.0.1, and its peer, 10.0.0.2.
pub(super) struct World<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory> {
    pub(super) net: Net<TM, UM, LM, IM>,
    pub(super) port: Port,
    pub(super) peer: OwnedNet,
    pub(super) peer_port: Port,
    pub(super) now: i64,
    /// The link carries frames.
    up: bool,
}

impl<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory> World<TM, UM, LM, IM> {
    pub(super) fn new(mut net: Net<TM, UM, LM, IM>, port: Port) -> Self {
        let mut peer_port = Port::default();
        let mut peer = Net::builder(HardwareAddress::Ip, secrets(2))
            .build(&mut peer_port, Instant::ZERO)
            .unwrap();
        let address = |last| Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap();
        net.set_ip_addrs(&[address(1)]).unwrap();
        peer.set_ip_addrs(&[address(2)]).unwrap();
        Self {
            net,
            port,
            peer,
            peer_port,
            now: 0,
            up: true,
        }
    }

    /// Polls both, a millisecond later, until the link is empty.
    pub(super) fn settle(&mut self) {
        self.now += 1;
        let now = Instant::from_millis(self.now);
        for _ in 0..64 {
            self.net.poll(now, &mut self.port);
            self.peer.poll(now, &mut self.peer_port);
            if self.port.tx.is_empty() && self.peer_port.tx.is_empty() {
                return;
            }
            let (there, back) = (
                core::mem::take(&mut self.port.tx),
                core::mem::take(&mut self.peer_port.tx),
            );
            if self.up {
                self.peer_port.rx.extend(there);
                self.port.rx.extend(back);
            }
        }
        panic!("the link never emptied");
    }

    /// Runs for `ms` milliseconds.
    pub(super) fn run(&mut self, ms: i64) {
        let end = self.now + ms;
        while self.now < end {
            self.now = (self.now + 99).min(end - 1);
            self.settle();
        }
    }

    /// A connection the peer accepted: ours, and the peer's.
    fn connected(&mut self) -> (TcpStream, TcpStream) {
        let mut listener = self.peer.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
        let ours = self
            .net
            .connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
        self.settle();
        let theirs = self.peer.accept(&mut listener).unwrap().expect("accepted");
        self.peer.close(listener).unwrap();
        (ours, theirs)
    }

    /// A connection of the peer's to our listener, not yet accepted.
    fn waiting(&mut self) -> (TcpListener, TcpStream) {
        let listener = self.net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
        let theirs = self
            .peer
            .connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
        self.settle();
        (listener, theirs)
    }

    /// The peer sends `data`, which we ACK and do not read.
    fn deliver(&mut self, theirs: &TcpStream, data: &[u8]) {
        assert_eq!(self.peer.tcp_mut(theirs).send(data), Ok(data.len()));
        self.settle();
        // Past the delay of the ACK.
        self.run(20);
        assert_eq!(self.peer.tcp_mut(theirs).status().unwrap().send_queue, 0);
    }

    /// Our connection is CLOSED, `data` is read from it by every call, and
    /// then every call answers `end`, twice.
    fn reads(&mut self, ours: &TcpStream, data: &[u8], end: RecvError) {
        assert!(data.len() >= 8);
        let status = self.net.tcp_mut(ours).status().unwrap();
        assert_eq!(status.state, State::Closed);
        assert_eq!(status.recv_queue, data.len());
        assert!(status.can_recv & status.may_recv);
        assert!(!status.may_send & !status.can_send & !status.is_open & !status.is_active);

        let mut s = self.net.tcp_mut(ours);
        assert_eq!(s.peek(2), Ok(&data[..2]));
        let mut copy = vec![0; data.len()];
        assert_eq!(s.peek_slice(&mut copy), Ok(data.len()));
        assert_eq!(copy, data);
        assert_eq!(
            s.peek(usize::MAX).map(|d| d[..8].to_vec()),
            Ok(data[..8].to_vec())
        );
        assert_eq!(s.consume(2), Ok(()));
        assert_eq!(s.recv_with(|d| (1, d[0])), Ok(data[2]));
        assert_eq!(s.recv_with(|d| (0, d[0])), Ok(data[3]), "none taken");
        let mut two = [0; 2];
        assert_eq!(s.recv(&mut two), Ok(2));
        assert_eq!(two, data[3..5]);
        assert_eq!(s.status().unwrap().recv_queue, data.len() - 5);
        assert_eq!(s.recv(&mut copy), Ok(data.len() - 5));
        assert_eq!(copy[..data.len() - 5], data[5..]);
        self.ended(ours, end);
    }

    /// In `state`, which both sides' CLOSE led to, `data` is read from our
    /// connection in two parts, and then every read answers `Finished`.
    fn reads_while_closing(&mut self, ours: &TcpStream, state: State, data: &[u8]) {
        let mut s = self.net.tcp_mut(ours);
        let mut out = vec![0; data.len()];
        for (left, part) in [(data.len(), &data[..5]), (data.len() - 5, &data[5..])] {
            let status = s.status().unwrap();
            assert_eq!((status.state, status.recv_queue), (state, left));
            assert_eq!(s.recv(&mut out[..part.len()]), Ok(part.len()));
            assert_eq!(out[..part.len()], *part);
        }
        for _ in 0..2 {
            let status = s.status().unwrap();
            assert_eq!((status.state, status.recv_queue), (state, 0));
            assert_eq!(s.recv(&mut out), Err(RecvError::Finished));
        }
    }

    /// Every read call answers `end`, now and after further polls.
    fn ended(&mut self, ours: &TcpStream, end: RecvError) {
        for _ in 0..2 {
            let mut s = self.net.tcp_mut(ours);
            let status = s.status().unwrap();
            assert_eq!(status.state, State::Closed);
            assert_eq!(status.recv_queue, 0);
            assert!(!status.can_recv & !status.may_recv);
            for _ in 0..2 {
                assert_eq!(s.recv(&mut [0; 4]), Err(end));
                assert_eq!(s.recv(&mut []), Err(end));
                assert_eq!(s.recv_with(|d| (d.len(), ())), Err(end));
                assert_eq!(s.peek(usize::MAX), Err(end));
                assert_eq!(s.peek(4), Err(end));
                assert_eq!(s.peek_slice(&mut [0; 4]), Err(end));
            }
            self.settle();
        }
    }
}

/// `$rule` on owned and on borrowed memory.
macro_rules! on_each_memory {
    ($($rule:ident),* $(,)?) => {$(
        #[test]
        fn $rule() {
            let mut port = Port::default();
            let net = build_full(Net::builder(HardwareAddress::Ip, secrets(1)).tcp_capacity(2), &mut port);
            rules::$rule(World::new(net, port));

            let mut port = Port::default();
            let mut memory = super::memory::octets_for(&LIMITS);
            let net = Net::builder_in(HardwareAddress::Ip, secrets(1), LIMITS).build_in(&mut memory, &mut port, Instant::ZERO)
            .unwrap();
            rules::$rule(World::new(net, port));
        }
    )*};
}

on_each_memory!(
    octets_left_in_closing,
    octets_left_in_last_ack,
    octets_left_in_time_wait,
    after_both_sides_closed_and_our_fin_was_acknowledged,
    after_time_wait,
    across_the_end_of_the_buffer,
    after_a_reset,
    after_a_reset_that_follows_our_close,
    after_a_fin_and_then_a_reset,
    after_the_user_timeout,
    after_unanswered_keep_alives,
    a_reset_or_a_timeout_with_nothing_unread,
    a_refused_connect,
    a_shutdown_with_no_connection_left_is_refused,
    the_end_stays_once_everything_was_read,
    giving_the_handle_up_frees_the_row_at_once,
    a_new_open_starts_empty,
    a_connection_reset_before_accept_is_handed_over,
    a_connection_that_timed_out_before_accept_is_handed_over,
);

mod rules {
    use super::*;

    const DATA: &[u8] = b"the body of a request";

    pub fn octets_left_in_closing<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        // Our FIN is lost, so the peer's FIN does not acknowledge it.
        w.up = false;
        w.net.tcp_mut(&ours).shutdown().unwrap();
        w.settle();
        w.up = true;
        w.peer.tcp_mut(&theirs).shutdown().unwrap();
        w.settle();
        w.reads_while_closing(&ours, State::Closing, DATA);
    }

    pub fn octets_left_in_last_ack<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        w.peer.tcp_mut(&theirs).shutdown().unwrap();
        w.settle();
        // Our FIN is lost, so nothing acknowledges it.
        w.up = false;
        w.net.tcp_mut(&ours).shutdown().unwrap();
        w.settle();
        w.reads_while_closing(&ours, State::LastAck, DATA);
    }

    pub fn octets_left_in_time_wait<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.net.tcp_mut(&ours).shutdown().unwrap();
        w.settle();
        w.deliver(&theirs, DATA);
        w.peer.tcp_mut(&theirs).shutdown().unwrap();
        w.settle();
        w.reads_while_closing(&ours, State::TimeWait, DATA);
    }

    pub fn after_both_sides_closed_and_our_fin_was_acknowledged<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        w.peer.tcp_mut(&theirs).shutdown().unwrap();
        w.settle();
        w.net.tcp_mut(&ours).shutdown().unwrap();
        w.settle();
        w.reads(&ours, DATA, RecvError::Finished);
    }

    pub fn after_time_wait<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.net.tcp_mut(&ours).shutdown().unwrap();
        w.settle();
        w.deliver(&theirs, DATA);
        w.peer.tcp_mut(&theirs).shutdown().unwrap();
        w.settle();
        assert_eq!(
            w.net.tcp_mut(&ours).status().unwrap().state,
            State::TimeWait
        );
        w.run(241_000);
        w.reads(&ours, DATA, RecvError::Finished);
    }

    pub fn across_the_end_of_the_buffer<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        let mut out = vec![0; BUFFER];
        // All but one octet read, so the buffer does not start again.
        w.deliver(&theirs, &[1; 3000]);
        assert_eq!(w.net.tcp_mut(&ours).recv(&mut out[..2999]), Ok(2999));
        let data: Vec<u8> = (0..3000).map(|i| i as u8).collect();
        w.deliver(&theirs, &data);
        w.peer.abort(theirs).unwrap();
        w.settle();
        assert!(
            w.net.tcp_mut(&ours).peek(usize::MAX).unwrap().len() < 3001,
            "two runs"
        );
        assert_eq!(w.net.tcp_mut(&ours).recv(&mut out), Ok(3001));
        assert_eq!(out[1..3001], data);
        w.ended(&ours, RecvError::Reset);
    }

    pub fn after_a_reset<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        w.peer.abort(theirs).unwrap();
        w.settle();
        w.reads(&ours, DATA, RecvError::Reset);
    }

    pub fn after_a_reset_that_follows_our_close<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        w.net.tcp_mut(&ours).shutdown().unwrap();
        w.settle();
        assert_eq!(
            w.net.tcp_mut(&ours).status().unwrap().state,
            State::FinWait2
        );
        w.peer.abort(theirs).unwrap();
        w.settle();
        w.reads(&ours, DATA, RecvError::Reset);
    }

    pub fn after_a_fin_and_then_a_reset<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        w.peer.tcp_mut(&theirs).shutdown().unwrap();
        w.settle();
        w.peer.abort(theirs).unwrap();
        w.settle();
        w.reads(&ours, DATA, RecvError::Finished);
    }

    pub fn after_the_user_timeout<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        let options = w
            .net
            .tcp_mut(&ours)
            .options()
            .unwrap()
            .timeout(Some(Duration::from_millis(2000)));
        w.net.tcp_mut(&ours).set_options(options).unwrap();
        w.up = false;
        assert_eq!(w.net.tcp_mut(&ours).send(b"lost"), Ok(4));
        w.run(5000);
        w.reads(&ours, DATA, RecvError::TimedOut);
    }

    pub fn after_unanswered_keep_alives<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        let options = w
            .net
            .tcp_mut(&ours)
            .options()
            .unwrap()
            .keep_alive(Some(Duration::from_millis(1000)));
        w.net.tcp_mut(&ours).set_options(options).unwrap();
        w.up = false;
        w.run(60_000);
        w.reads(&ours, DATA, RecvError::TimedOut);
    }

    pub fn a_reset_or_a_timeout_with_nothing_unread<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.peer.abort(theirs).unwrap();
        w.settle();
        w.ended(&ours, RecvError::Reset);
        w.net.close(ours).unwrap();

        let (ours, _theirs) = w.connected();
        let options = w
            .net
            .tcp_mut(&ours)
            .options()
            .unwrap()
            .timeout(Some(Duration::from_millis(2000)));
        w.net.tcp_mut(&ours).set_options(options).unwrap();
        w.up = false;
        assert_eq!(w.net.tcp_mut(&ours).send(b"lost"), Ok(4));
        w.run(5000);
        w.ended(&ours, RecvError::TimedOut);
    }

    pub fn a_refused_connect<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 81);
        let ours = w
            .net
            .connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
        // RFC 9293 section 3.10.3, SYN-SENT: "Queue for processing after
        // entering ESTABLISHED state."
        assert_eq!(
            w.net.tcp_mut(&ours).recv(&mut [0; 4]),
            Err(RecvError::WouldBlock)
        );
        w.settle();
        w.ended(&ours, RecvError::Refused);
    }

    /// RFC 9293 section 3.10.4, CLOSE in CLOSED: "error: connection does not
    /// exist". A reset, a timeout and a refused connect each leave none.
    pub fn a_shutdown_with_no_connection_left_is_refused<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.peer.abort(theirs).unwrap();
        w.settle();
        assert_eq!(
            w.net.tcp_mut(&ours).shutdown(),
            Err(CloseError::InvalidState)
        );
        w.ended(&ours, RecvError::Reset);
        w.net.close(ours).unwrap();

        let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 81);
        let ours = w
            .net
            .connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
        w.settle();
        assert_eq!(
            w.net.tcp_mut(&ours).shutdown(),
            Err(CloseError::InvalidState)
        );
        w.net.close(ours).unwrap();

        let (ours, _theirs) = w.connected();
        let options = w
            .net
            .tcp_mut(&ours)
            .options()
            .unwrap()
            .timeout(Some(Duration::from_millis(2000)));
        w.net.tcp_mut(&ours).set_options(options).unwrap();
        w.up = false;
        assert_eq!(w.net.tcp_mut(&ours).send(b"lost"), Ok(4));
        w.run(5000);
        assert_eq!(
            w.net.tcp_mut(&ours).shutdown(),
            Err(CloseError::InvalidState)
        );
    }

    pub fn the_end_stays_once_everything_was_read<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.peer.tcp_mut(&theirs).shutdown().unwrap();
        w.settle();
        assert_eq!(
            w.net.tcp_mut(&ours).recv(&mut [0; 4]),
            Err(RecvError::Finished)
        );
        w.net.tcp_mut(&ours).shutdown().unwrap();
        w.settle();
        w.ended(&ours, RecvError::Finished);
    }

    pub fn giving_the_handle_up_frees_the_row_at_once<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        for close in [true, false] {
            let (ours, theirs) = w.connected();
            w.deliver(&theirs, DATA);
            w.peer.abort(theirs).unwrap();
            w.settle();
            assert_eq!(
                w.net.tcp_mut(&ours).status().unwrap().recv_queue,
                DATA.len()
            );
            let spare = w.net.listen(90, 1, TCP, TcpOptions::new()).unwrap();
            assert_eq!(
                w.net.listen(91, 1, TCP, TcpOptions::new()).err(),
                Some(ListenError::Full)
            );
            if close {
                w.net.close(ours).unwrap();
            } else {
                w.net.abort(ours).unwrap();
            }
            let next = w
                .net
                .listen(91, 1, TCP, TcpOptions::new())
                .expect("the row is free");
            w.net.close(next).unwrap();
            w.net.close(spare).unwrap();
        }
    }

    pub fn a_new_open_starts_empty<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (ours, theirs) = w.connected();
        w.deliver(&theirs, DATA);
        w.peer.abort(theirs).unwrap();
        w.settle();
        w.net.close(ours).unwrap();
        // The two rows in turn, so one is the row that held the octets.
        let (first, _a) = w.connected();
        let (second, theirs) = w.connected();
        for s in [&first, &second] {
            assert_eq!(
                w.net.tcp_mut(s).recv(&mut [0; 4]),
                Err(RecvError::WouldBlock)
            );
        }
        w.deliver(&theirs, b"new");
        assert_eq!(w.net.tcp_mut(&second).peek(8), Ok(&b"new"[..]));
    }

    pub fn a_connection_reset_before_accept_is_handed_over<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let (mut listener, theirs) = w.waiting();
        w.deliver(&theirs, DATA);
        w.peer.abort(theirs).unwrap();
        w.settle();
        let ours = w.net.accept(&mut listener).unwrap().expect("handed over");
        w.reads(&ours, DATA, RecvError::Reset);
        assert!(w.net.listener(&listener).is_listening().unwrap());
        w.net.close(ours).unwrap();

        // With nothing unread, the reset alone.
        let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
        let theirs = w
            .peer
            .connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
        w.settle();
        w.peer.abort(theirs).unwrap();
        w.settle();
        let ours = w.net.accept(&mut listener).unwrap().expect("handed over");
        w.ended(&ours, RecvError::Reset);
    }

    pub fn a_connection_that_timed_out_before_accept_is_handed_over<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        IM: IpMemory,
    >(
        mut w: World<TM, UM, LM, IM>,
    ) {
        let mut listener = w
            .net
            .listen(
                80,
                1,
                TCP,
                TcpOptions::new().keep_alive(Some(Duration::from_millis(1000))),
            )
            .unwrap();
        let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
        let theirs = w
            .peer
            .connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
        w.settle();
        w.deliver(&theirs, DATA);
        w.up = false;
        w.run(60_000);
        let ours = w.net.accept(&mut listener).unwrap().expect("handed over");
        w.reads(&ours, DATA, RecvError::TimedOut);
    }
}
