//! The SYN,ACK that carries a cookie has the type of service (RFC 791) or the
//! traffic class (RFC 8200) that the program set for the listener (RFC 9293
//! section 3.9.1.9, MUST-48), as in Linux: `tcp_v4_send_synack` and
//! `tcp_v6_send_synack` take it from the listener's socket.

use fictionet_core::Cidr;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::Medium;
use fictionet_net::socket::ListenEndpoint;
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpListener};

use super::accept_wire::{ACK, SYN, Wire};
use super::memory::tcp_of;
use super::reset_type_of_service::{address, packet, read};

pub(super) const PORT: u16 = 5000;
const NOW: Instant = Instant::from_millis(5000);

/// The type of service of every segment of the peer.
const PEER: u8 = 0x20;

/// Host 1, which answers with cookies when no listener is free.
pub(super) struct Host {
    v6: bool,
    pub(super) net: OwnedNet,
    pub(super) wire: Wire,
}

impl Host {
    pub(super) fn new(v6: bool) -> Self {
        let mut wire = Wire::new(Medium::Ip);
        let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
            .syn_cookies([7; 32])
            .build(&mut wire, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(address(v6, 1), if v6 { 64 } else { 24 }).unwrap()])
            .unwrap();
        // An IPv6 address is the host's once its uniqueness test has ended.
        for ms in (0..5000).step_by(100) {
            net.poll(Instant::from_millis(ms), &mut wire);
        }
        wire.tx.clear();
        Self { v6, net, wire }
    }

    pub(super) fn listen(&mut self, local: impl Into<ListenEndpoint>, service: u8) -> TcpListener {
        self.net
            .listen(local, 1, tcp_of(4096), TcpOptions::new().tos(service))
            .unwrap()
    }

    /// The packets that leave when the peer sends a segment from `port`.
    pub(super) fn answers(&mut self, port: u16, numbers: [u32; 2], flags: u8) -> Vec<Vec<u8>> {
        self.wire
            .rx
            .push(packet(self.v6, PEER, [port, PORT], numbers, flags));
        self.sent()
    }

    pub(super) fn sent(&mut self) -> Vec<Vec<u8>> {
        self.net.poll(NOW, &mut self.wire);
        core::mem::take(&mut self.wire.tx)
    }

    /// The type of service of the one SYN,ACK that answers a SYN from `port`.
    fn service(&mut self, port: u16) -> u8 {
        let sent = self.answers(port, [1, 0], SYN);
        one_syn_ack(self.v6, &sent)
    }

    /// The peer opens a connection from `port`.
    fn connect(&mut self, port: u16) {
        let sent = self.answers(port, [1, 0], SYN);
        let at = if self.v6 { 44 } else { 24 };
        let number = u32::from_be_bytes(sent[0][at..at + 4].try_into().unwrap());
        self.answers(port, [2, number + 1], ACK);
    }
}

fn one_syn_ack(v6: bool, sent: &[Vec<u8>]) -> u8 {
    let [packet] = sent else {
        panic!("{} packets", sent.len());
    };
    let (service, flags) = read(v6, packet);
    assert_eq!(flags, SYN | ACK);
    service
}

#[test]
fn a_cookie_has_the_type_of_service_of_its_listener() {
    for v6 in [false, true] {
        let mut host = Host::new(v6);
        let mut listener = host.listen(PORT, 0xb8);
        assert_eq!(host.service(81), 0xb8);
        assert_eq!(host.service(82), 0xb8, "the cookie, IPv6 {v6}");
        host.net
            .listener_mut(&mut listener)
            .set_options(TcpOptions::new().tos(0x10))
            .unwrap();
        assert_eq!(host.service(83), 0x10, "after a change, IPv6 {v6}");
    }
}

/// The listener on the address of the SYN answers, though the other one is in
/// a lower row, as when both are free (Linux: `__inet_lookup_listener`).
#[test]
fn a_cookie_is_of_the_listener_on_the_address() {
    for v6 in [false, true] {
        let mut host = Host::new(v6);
        let _any = host.listen(PORT, 0x10);
        let _bound = host.listen((address(v6, 1), PORT), 0xb8);
        assert_eq!(host.service(81), 0xb8);
        assert_eq!(host.service(82), 0x10);
        assert_eq!(host.service(83), 0xb8, "the cookie, IPv6 {v6}");
    }
}

/// An option of an accepted connection is not the listener's.
#[test]
fn a_cookie_does_not_have_the_type_of_service_of_an_accepted_connection() {
    for v6 in [false, true] {
        let mut host = Host::new(v6);
        let mut listener = host.listen(PORT, 0xb8);
        host.connect(81);
        let stream = host.net.accept(&mut listener).unwrap().unwrap();
        host.net
            .tcp_mut(&stream)
            .set_options(TcpOptions::new().tos(0x10))
            .unwrap();
        assert_eq!(host.service(82), 0xb8, "IPv6 {v6}");
    }
}

/// The cookie that waits for the device keeps the type of service that the
/// listener had when the SYN came.
#[test]
fn a_waiting_cookie_keeps_its_type_of_service() {
    for v6 in [false, true] {
        let mut host = Host::new(v6);
        let mut listener = host.listen(PORT, 0xb8);
        assert_eq!(host.service(81), 0xb8);
        host.wire.room = 0;
        assert_eq!(host.answers(82, [1, 0], SYN), [[0u8; 0]; 0]);
        host.net
            .listener_mut(&mut listener)
            .set_options(TcpOptions::new().tos(0x10))
            .unwrap();
        host.wire.room = usize::MAX;
        let sent = host.sent();
        assert_eq!(one_syn_ack(v6, &sent), 0xb8, "IPv6 {v6}");
    }
}
