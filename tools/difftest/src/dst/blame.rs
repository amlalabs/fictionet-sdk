//! Which stack a panic came from, without a panic hook.
//!
//! Each stack's calls run inside `catch_unwind`, and a panic there goes on
//! with the stack's name in its payload. std's default hook has already
//! printed the panic and where it happened to stderr.

use std::any::Any;
use std::net::{IpAddr, SocketAddr};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use crate::stack::{Answer, Lease, Received, Stack, TcpOptions, TcpSetting, TcpState, Way};

/// A panic in a stack's call: the stack's name and the panic's message.
pub struct StackPanic {
    /// The stack whose call panicked.
    pub stack: &'static str,
    /// The panic's message.
    pub message: String,
}

/// A panic payload's message: the `&str` or `String` that `panic!` gave.
pub fn message(payload: &(dyn Any + Send)) -> String {
    payload
        .downcast_ref::<&str>()
        .map(|m| (*m).to_owned())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .or_else(|| {
            payload
                .downcast_ref::<StackPanic>()
                .map(|p| p.message.clone())
        })
        .unwrap_or_default()
}

/// A stack whose panics carry its name.
pub struct Named {
    stack: Box<dyn Stack>,
    name: &'static str,
}

impl Named {
    /// `stack`, its panics named `name`.
    #[must_use]
    pub fn new(stack: Box<dyn Stack>, name: &'static str) -> Self {
        Self { stack, name }
    }

    fn call<T>(&mut self, go: impl FnOnce(&mut dyn Stack) -> T) -> T {
        let name = self.name;
        let stack = self.stack.as_mut();
        catch_unwind(AssertUnwindSafe(|| go(stack))).unwrap_or_else(|payload| named(name, payload))
    }

    fn look<T>(&self, go: impl FnOnce(&dyn Stack) -> T) -> T {
        let name = self.name;
        let stack = self.stack.as_ref();
        catch_unwind(AssertUnwindSafe(|| go(stack))).unwrap_or_else(|payload| named(name, payload))
    }
}

/// Goes on unwinding with the panic named for `stack`.
fn named(stack: &'static str, payload: Box<dyn Any + Send>) -> ! {
    if payload.is::<StackPanic>() {
        resume_unwind(payload);
    }
    resume_unwind(Box::new(StackPanic {
        stack,
        message: message(payload.as_ref()),
    }))
}

impl Stack for Named {
    fn name(&self) -> &'static str {
        self.look(|s| s.name())
    }
    fn receive(&mut self, frame: Vec<u8>) {
        self.call(|s| s.receive(frame));
    }
    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        self.call(|s| s.poll(now_us, out));
    }
    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        self.call(|s| s.poll_at(now_us))
    }
    fn rx_pending(&self) -> Option<usize> {
        self.look(|s| s.rx_pending())
    }
    fn device_room(&mut self, frames: usize) -> bool {
        self.call(|s| s.device_room(frames))
    }
    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        self.call(|s| s.tcp_socket(options))
    }
    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        self.call(|s| s.tcp_listen(socket, port))
    }
    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        self.call(|s| s.tcp_connect(socket, remote, local_port))
    }
    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        self.call(|s| s.tcp_send(socket, data))
    }
    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        self.call(|s| s.tcp_recv(socket, buffer))
    }
    fn tcp_close(&mut self, socket: usize) {
        self.call(|s| s.tcp_close(socket));
    }
    fn tcp_abort(&mut self, socket: usize) {
        self.call(|s| s.tcp_abort(socket));
    }
    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        self.call(|s| s.tcp_set(socket, setting))
    }
    fn tcp_state(&self, socket: usize) -> TcpState {
        self.look(|s| s.tcp_state(socket))
    }
    fn tcp_send_queue(&self, socket: usize) -> usize {
        self.look(|s| s.tcp_send_queue(socket))
    }
    fn tcp_abandoned(&mut self, socket: usize) -> u64 {
        self.call(|s| s.tcp_abandoned(socket))
    }
    fn udp_socket(&mut self, port: u16) -> usize {
        self.call(|s| s.udp_socket(port))
    }
    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        self.call(|s| s.udp_send(socket, data, to))
    }
    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        self.call(|s| s.udp_recv(socket))
    }
    fn udp_errors(&mut self, socket: usize) -> Option<u64> {
        self.call(|s| s.udp_errors(socket))
    }
    fn udp_close(&mut self, socket: usize) {
        self.call(|s| s.udp_close(socket));
    }
    fn set_routes(&mut self, routes: &[Way]) -> bool {
        self.call(|s| s.set_routes(routes))
    }
    fn dhcp_socket(&mut self) -> usize {
        self.call(|s| s.dhcp_socket())
    }
    fn dhcp_lease(&mut self, socket: usize) -> Option<Lease> {
        self.call(|s| s.dhcp_lease(socket))
    }
    fn dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        self.call(|s| s.dns_socket(servers))
    }
    fn dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String> {
        self.call(|s| s.dns_query(socket, name, v6))
    }
    fn dns_answer(&mut self, socket: usize, query: usize) -> Answer {
        self.call(|s| s.dns_answer(socket, query))
    }
}
