//! A stack with a fault planted in it.

use std::net::{IpAddr, SocketAddr};

use fictionet_difftest::stack::{
    Answer, Lease, Received, Stack, TcpOptions, TcpSetting, TcpState, Way,
};
use fictionet_difftest::wire::{Packet, Tcp, Transport, parse};

/// The TCP segment in `frame`.
pub fn tcp(frame: &[u8]) -> Option<Tcp> {
    match parse(frame)?.packet {
        Packet::Ip(ip) => match ip.transport {
            Transport::Tcp(t) => Some(t),
            _ => None,
        },
        _ => None,
    }
}

/// What a planted stack does otherwise than the one it is made of.
pub trait Fault {
    /// Changes how the stack makes a socket.
    fn makes(&self, _options: &mut TcpOptions) {}
    /// Changes a frame before the stack has it. The capture has it as it came.
    fn hears(&mut self, _frame: &mut Vec<u8>) {}
    /// Changes what the stack sends in one poll.
    fn says(&mut self, _sent: &mut Vec<Vec<u8>>) {}
    /// Changes the octets the stack hands to its application.
    fn hands(&mut self, _octets: &mut [u8]) {}
    /// Changes what a RECEIVE that gave no octets says.
    fn tells(&self, received: Received) -> Received {
        received
    }
    /// Changes how many errors about its datagrams the stack tells a socket.
    fn blames(&mut self, _socket: usize, errors: Option<u64>) -> Option<u64> {
        errors
    }
    /// Whether the stack gives up its last route when it is told to.
    fn gives_up_routes(&self) -> bool {
        true
    }
    /// Changes the state the stack says it is in.
    fn claims(&self, state: TcpState) -> TcpState {
        state
    }
    /// Changes when the stack wants to run next.
    fn wakes(&self, at: Option<i64>) -> Option<i64> {
        at
    }
}

/// No fault.
pub struct Sound;

impl Fault for Sound {}

/// `stack` with `fault`.
pub struct Planted<F> {
    pub stack: Box<dyn Stack>,
    pub fault: F,
}

impl<F: Fault> Stack for Planted<F> {
    fn name(&self) -> &'static str {
        self.stack.name()
    }
    fn receive(&mut self, mut frame: Vec<u8>) {
        self.fault.hears(&mut frame);
        self.stack.receive(frame);
    }
    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        let mut sent = Vec::new();
        self.stack.poll(now_us, &mut sent);
        self.fault.says(&mut sent);
        out.append(&mut sent);
    }
    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        let at = self.stack.poll_at(now_us);
        self.fault.wakes(at)
    }
    fn rx_pending(&self) -> Option<usize> {
        self.stack.rx_pending()
    }
    fn device_room(&mut self, frames: usize) -> bool {
        self.stack.device_room(frames)
    }
    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        let mut options = *options;
        self.fault.makes(&mut options);
        self.stack.tcp_socket(&options)
    }
    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        self.stack.tcp_listen(socket, port)
    }
    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        self.stack.tcp_connect(socket, remote, local_port)
    }
    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        self.stack.tcp_send(socket, data)
    }
    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        let received = self.stack.tcp_recv(socket, buffer);
        if let Received::Data(n) = received {
            self.fault.hands(&mut buffer[..n]);
            return received;
        }
        self.fault.tells(received)
    }
    fn tcp_close(&mut self, socket: usize) {
        self.stack.tcp_close(socket);
    }
    fn tcp_abort(&mut self, socket: usize) {
        self.stack.tcp_abort(socket);
    }
    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        self.stack.tcp_set(socket, setting)
    }
    fn tcp_state(&self, socket: usize) -> TcpState {
        self.fault.claims(self.stack.tcp_state(socket))
    }
    fn tcp_send_queue(&self, socket: usize) -> usize {
        self.stack.tcp_send_queue(socket)
    }
    fn udp_socket(&mut self, port: u16) -> usize {
        self.stack.udp_socket(port)
    }
    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        self.stack.udp_send(socket, data, to)
    }
    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        self.stack.udp_recv(socket)
    }
    fn udp_close(&mut self, socket: usize) {
        self.stack.udp_close(socket);
    }
    fn udp_errors(&mut self, socket: usize) -> Option<u64> {
        let errors = self.stack.udp_errors(socket);
        self.fault.blames(socket, errors)
    }
    fn set_routes(&mut self, routes: &[Way]) -> bool {
        if routes.is_empty() && !self.fault.gives_up_routes() {
            return true;
        }
        self.stack.set_routes(routes)
    }
    fn dhcp_socket(&mut self) -> usize {
        self.stack.dhcp_socket()
    }
    fn dhcp_lease(&mut self, socket: usize) -> Option<Lease> {
        self.stack.dhcp_lease(socket)
    }
    fn dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        self.stack.dns_socket(servers)
    }
    fn dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String> {
        self.stack.dns_query(socket, name, v6)
    }
    fn dns_answer(&mut self, socket: usize, query: usize) -> Answer {
        self.stack.dns_answer(socket, query)
    }
}
