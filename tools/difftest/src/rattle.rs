//! rattle-network as a [`Stack`]: its C interface (`rattle_network.h`,
//! version 1), which does no I/O, on Ethernet frames handed over in memory.
//!
//! The library keeps one stack behind each `rn_stack` pointer and nothing
//! between them, so any number of hosts run at once and runs may have it on
//! both ends. All its random numbers come from the keys in its settings,
//! which are drawn here from the host's seed, so a run repeats exactly.
//!
//! What differs from the other stacks:
//!
//! - TCP's settings are the stack's, not a socket's: a host takes them from
//!   [`HostConfig::tcp`], and [`Stack::tcp_set`] says no. The receive and the
//!   send buffer have one size, the receive buffer's. The hop limit of TCP is
//!   always 64.
//! - A listener is the stack's and gives any number of connections. Here a
//!   listening socket becomes one connection, as smoltcp's do: the listener
//!   ends with the last socket waiting at its port, and a connection no
//!   socket waits for is reset. A waiting socket is LISTEN until its
//!   connection is ESTABLISHED, so SYN-RECEIVED never shows.
//! - The MTU is at least 1280 octets ([`MIN_MTU`]).
//! - It has no DHCP or DNS client.

#![allow(
    unsafe_code,
    reason = "calls into the rattle-network library: each call passes a stack rn_new gave, buffers that live for the call and lengths that match them"
)]

use std::collections::VecDeque;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

use crate::dst::plan::Rng;
use crate::stack::{
    AckDelay, Answer, Congestion, HostConfig, Lease, Received, Stack, TcpOptions, TcpState,
};

/// The smallest MTU the library takes.
pub const MIN_MTU: usize = 1280;

const NAME: &str = "rattle";

/// Connections the stack has room for besides the host's sockets: those
/// whose handshake no socket waits for.
const SPARE_CONNECTIONS: usize = 8;

/// UDP sockets of a host, each with room for this many datagrams and octets.
const UDP_SOCKETS: usize = 64;
const UDP_DATAGRAMS: u32 = 64;
const UDP_BYTES: u32 = 262_144;

const RN_OK: i32 = 0;
const RN_END: i64 = -21;

/// `rn_stack`, known only by its pointer.
#[repr(C)]
struct RnStack {
    _private: [u8; 0],
}

/// `rn_address`.
#[repr(C)]
#[derive(Clone, Copy, Default)]
struct RnAddress {
    version: u8,
    bytes: [u8; 16],
}

/// `rn_settings`.
#[repr(C)]
#[derive(Default)]
struct RnSettings {
    version: u32,
    is_ethernet: u32,
    mtu: u32,
    connections: u32,
    stream_bytes: u32,
    listeners: u32,
    sockets: u32,
    datagrams: u32,
    datagram_bytes: u32,
    groups: u32,
    members: u32,
    group_sockets: u32,
    group_datagrams: u32,
    group_bytes: u32,
    neighbors: u32,
    waiting: u32,
    messages: u32,
    message_bytes: u32,
    parts: u32,
    part_bytes: u32,
    long_datagrams: u32,
    long_bytes: u32,
    min_timeout: u32,
    ack_delay: u32,
    time_wait: u32,
    tail_probe: u32,
    user_timeout: u64,
    keep_alive: u64,
    timestamps: u32,
    sack: u32,
    congestion: u32,
    cubic: u32,
    nagle: u32,
    old_modes: u32,
    memory_limit: u64,
    mac: [u8; 6],
    unused: [u8; 2],
    keys: [u64; 4],
}

/// `rn_made`.
#[repr(C)]
struct RnMade {
    status: i32,
    stack: *mut RnStack,
}

/// `rn_id`.
#[repr(C)]
struct RnId {
    status: i32,
    id: u64,
}

/// `rn_event`.
#[repr(C)]
struct RnEvent {
    status: i32,
    kind: u32,
    id: u64,
}

/// `rn_info`.
#[repr(C)]
struct RnInfo {
    status: i32,
    state: u32,
    reason: u32,
    port: u16,
    remote_port: u16,
    readable: u64,
    room: u64,
    local: RnAddress,
    remote: RnAddress,
}

/// `rn_datagram`.
#[repr(C)]
struct RnDatagram {
    status: i32,
    port: u16,
    from_port: u16,
    time: u64,
    text: *const u8,
    len: usize,
    from: RnAddress,
    to: RnAddress,
}

unsafe extern "C" {
    fn rn_settings_default(settings: *mut RnSettings) -> i32;
    fn rn_new(settings: *const RnSettings) -> RnMade;
    fn rn_free(stack: *mut RnStack) -> i32;
    fn rn_add_address(stack: *mut RnStack, own: *const RnAddress, prefix: u8) -> i32;
    fn rn_add_route(
        stack: *mut RnStack,
        net: *const RnAddress,
        prefix: u8,
        gateway: *const RnAddress,
    ) -> i32;
    fn rn_receive(stack: *mut RnStack, now: u64, packet: *const u8, len: usize) -> RnEvent;
    fn rn_buffer_bytes(stack: *const RnStack) -> i64;
    fn rn_transmit(stack: *mut RnStack, now: u64, buffer: *mut u8, len: usize) -> i64;
    fn rn_deadline(stack: *const RnStack) -> u64;
    fn rn_tcp_connect(
        stack: *mut RnStack,
        now: u64,
        to: *const RnAddress,
        port: u16,
        remote_port: u16,
    ) -> RnId;
    fn rn_tcp_listen(stack: *mut RnStack, listener: u32, local: *const RnAddress, port: u16)
    -> i32;
    fn rn_tcp_unlisten(stack: *mut RnStack, listener: u32) -> i32;
    fn rn_tcp_accept(stack: *mut RnStack) -> RnId;
    fn rn_tcp_write(stack: *mut RnStack, id: u64, text: *const u8, len: usize) -> i64;
    fn rn_tcp_read(stack: *mut RnStack, id: u64, buffer: *mut u8, len: usize) -> i64;
    fn rn_tcp_close(stack: *mut RnStack, id: u64) -> i32;
    fn rn_tcp_abort(stack: *mut RnStack, id: u64) -> i32;
    fn rn_tcp_release(stack: *mut RnStack, now: u64, id: u64, patience: u64) -> i32;
    fn rn_tcp_info(stack: *const RnStack, id: u64) -> RnInfo;
    fn rn_udp_bind(stack: *mut RnStack, socket: u32, local: *const RnAddress, port: u16) -> i32;
    fn rn_udp_send(
        stack: *mut RnStack,
        socket: u32,
        to: *const RnAddress,
        port: u16,
        text: *const u8,
        len: usize,
    ) -> i32;
    fn rn_udp_receive(stack: *mut RnStack, socket: u32) -> RnDatagram;
}

/// A TCP socket of the harness.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tcp {
    /// Not opened, or closed before it had a connection.
    Closed,
    /// Waiting at this port.
    Listening(u16),
    /// The connection with this id.
    Connection(u64),
}

/// A rattle-network stack and its sockets.
pub struct Host {
    stack: *mut RnStack,
    /// The octets of each of a connection's two buffers.
    stream_bytes: usize,
    /// The time of the last poll (or of the start).
    now: u64,
    rx: VecDeque<Vec<u8>>,
    tcp: Vec<Tcp>,
    /// The port of each of the stack's listeners in use.
    listeners: Vec<Option<u16>>,
    udp_sockets: u32,
}

fn to_rn(ip: IpAddr) -> RnAddress {
    let mut bytes = [0; 16];
    let version = match ip {
        IpAddr::V4(a) => {
            bytes[..4].copy_from_slice(&a.octets());
            4
        }
        IpAddr::V6(a) => {
            bytes = a.octets();
            6
        }
    };
    RnAddress { version, bytes }
}

fn from_rn(a: RnAddress) -> IpAddr {
    if a.version == 4 {
        let [a, b, c, d, ..] = a.bytes;
        IpAddr::V4(Ipv4Addr::new(a, b, c, d))
    } else {
        IpAddr::V6(Ipv6Addr::from(a.bytes))
    }
}

fn refusal(status: i32) -> Result<(), String> {
    if status == RN_OK {
        Ok(())
    } else {
        Err(format!("rattle-network status {status}"))
    }
}

/// The library's settings for `config`: its own defaults, but for what the
/// host asks for.
fn settings(config: &HostConfig) -> RnSettings {
    let mut s = RnSettings::default();
    // SAFETY: a `rn_settings` to write.
    let status = unsafe { rn_settings_default(&raw mut s) };
    assert_eq!(status, RN_OK, "rn_settings_default");
    let us = |ms: Option<u64>| ms.map_or(0, |ms| ms * 1000);
    let mut random = Rng::new(config.seed);
    s.is_ethernet = 1;
    s.mac = config.mac;
    s.mtu = config.mtu as u32;
    s.connections = (config.tcp_sockets + SPARE_CONNECTIONS) as u32;
    s.listeners = config.tcp_sockets as u32;
    s.stream_bytes = config.tcp.rx_bytes as u32;
    s.sockets = UDP_SOCKETS as u32;
    s.datagrams = UDP_DATAGRAMS;
    s.datagram_bytes = UDP_BYTES;
    s.timestamps = config.tcp.timestamps.into();
    s.nagle = config.tcp.nagle.into();
    s.cubic = (config.tcp.congestion == Congestion::Cubic).into();
    s.keep_alive = us(config.tcp.keep_alive_ms);
    s.user_timeout = us(config.tcp.timeout_ms);
    match config.tcp.ack_delay {
        AckDelay::Default => {}
        AckDelay::Off => s.ack_delay = 0,
        // The library takes less than half a second.
        AckDelay::Ms(ms) => s.ack_delay = (ms * 1000).min(499_999) as u32,
    }
    s.memory_limit = u64::MAX;
    s.keys = [(); 4].map(|()| random.next());
    s
}

impl Host {
    /// rattle-network on `config`, started at `now_us`.
    ///
    /// # Panics
    ///
    /// When the library refuses the settings or an address.
    #[must_use]
    pub fn new(config: &HostConfig, now_us: i64) -> Self {
        let settings = settings(config);
        // SAFETY: the settings live through the call.
        let made = unsafe { rn_new(&raw const settings) };
        assert_eq!(made.status, RN_OK, "rn_new");
        for (ip, prefix) in &config.addresses {
            let own = to_rn(*ip);
            // SAFETY: the stack just made; the address lives through the call.
            let status = unsafe { rn_add_address(made.stack, &raw const own, *prefix) };
            assert_eq!(status, RN_OK, "rn_add_address {ip}");
        }
        if let Some(router) = config.router4 {
            let (net, gateway) = (to_rn(Ipv4Addr::UNSPECIFIED.into()), to_rn(router));
            // SAFETY: as above.
            let status = unsafe { rn_add_route(made.stack, &raw const net, 0, &raw const gateway) };
            assert_eq!(status, RN_OK, "rn_add_route {router}");
        }
        Self {
            stack: made.stack,
            stream_bytes: config.tcp.rx_bytes,
            now: now_us as u64,
            rx: VecDeque::new(),
            tcp: Vec::new(),
            listeners: vec![None; config.tcp_sockets],
            udp_sockets: 0,
        }
    }

    fn info(&self, id: u64) -> RnInfo {
        // SAFETY: the host's stack.
        unsafe { rn_tcp_info(self.stack, id) }
    }

    /// Gives each connection whose handshake is done to the socket that has
    /// waited longest at its port, or resets it when none waits.
    fn accept(&mut self) {
        loop {
            // SAFETY: the host's stack.
            let taken = unsafe { rn_tcp_accept(self.stack) };
            if taken.status != RN_OK {
                return;
            }
            let port = self.info(taken.id).port;
            if let Some(waiting) = self.tcp.iter_mut().find(|t| **t == Tcp::Listening(port)) {
                *waiting = Tcp::Connection(taken.id);
                self.unlisten(port);
            } else {
                // SAFETY: the host's stack.
                unsafe {
                    rn_tcp_abort(self.stack, taken.id);
                    rn_tcp_release(self.stack, self.now, taken.id, 0);
                }
            }
        }
    }

    /// Ends the listener at `port` once no socket waits there.
    fn unlisten(&mut self, port: u16) {
        if self.tcp.contains(&Tcp::Listening(port)) {
            return;
        }
        if let Some(at) = self.listeners.iter().position(|l| *l == Some(port)) {
            self.listeners[at] = None;
            // SAFETY: the host's stack.
            unsafe { rn_tcp_unlisten(self.stack, at as u32) };
        }
    }

    /// CLOSE or ABORT, whichever `end` is.
    fn end(&mut self, socket: usize, end: unsafe extern "C" fn(*mut RnStack, u64) -> i32) {
        match self.tcp[socket] {
            Tcp::Closed => {}
            Tcp::Listening(port) => {
                self.tcp[socket] = Tcp::Closed;
                self.unlisten(port);
            }
            Tcp::Connection(id) => {
                // SAFETY: the host's stack.
                unsafe { end(self.stack, id) };
            }
        }
    }
}

impl Drop for Host {
    fn drop(&mut self) {
        // SAFETY: the host's stack, which nothing uses after this.
        unsafe { rn_free(self.stack) };
    }
}

impl Stack for Host {
    fn name(&self) -> &'static str {
        NAME
    }

    fn receive(&mut self, frame: Vec<u8>) {
        self.rx.push_back(frame);
    }

    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        self.now = now_us as u64;
        while let Some(frame) = self.rx.pop_front() {
            // SAFETY: the frame lives through the call.
            unsafe { rn_receive(self.stack, self.now, frame.as_ptr(), frame.len()) };
            self.accept();
        }
        // SAFETY: the host's stack.
        let room = unsafe { rn_buffer_bytes(self.stack) };
        let mut buffer = vec![0; room as usize];
        loop {
            // SAFETY: the library writes at most the buffer's length.
            let len =
                unsafe { rn_transmit(self.stack, self.now, buffer.as_mut_ptr(), buffer.len()) };
            assert!(len >= 0, "rn_transmit: {len}");
            if len == 0 {
                return;
            }
            out.push(buffer[..len as usize].to_vec());
        }
    }

    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        if !self.rx.is_empty() {
            return Some(now_us);
        }
        // SAFETY: the host's stack.
        let at = unsafe { rn_deadline(self.stack) };
        (at != u64::MAX).then_some(at as i64)
    }

    fn rx_pending(&self) -> Option<usize> {
        Some(self.rx.len())
    }

    fn tcp_socket(&mut self, _options: &TcpOptions) -> usize {
        self.tcp.push(Tcp::Closed);
        self.tcp.len() - 1
    }

    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        if !self.listeners.contains(&Some(port)) {
            let at = self
                .listeners
                .iter()
                .position(Option::is_none)
                .ok_or("no listener is free")?;
            // SAFETY: the host's stack; null is for all its addresses.
            refusal(unsafe { rn_tcp_listen(self.stack, at as u32, std::ptr::null(), port) })?;
            self.listeners[at] = Some(port);
        }
        self.tcp[socket] = Tcp::Listening(port);
        Ok(())
    }

    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        let to = to_rn(remote.ip());
        // SAFETY: the address lives through the call.
        let opened = unsafe {
            rn_tcp_connect(
                self.stack,
                self.now,
                &raw const to,
                local_port,
                remote.port(),
            )
        };
        refusal(opened.status)?;
        self.tcp[socket] = Tcp::Connection(opened.id);
        Ok(())
    }

    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        let Tcp::Connection(id) = self.tcp[socket] else {
            return 0;
        };
        // SAFETY: the data lives through the call.
        let taken = unsafe { rn_tcp_write(self.stack, id, data.as_ptr(), data.len()) };
        taken.max(0) as usize
    }

    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        let Tcp::Connection(id) = self.tcp[socket] else {
            return Received::Invalid;
        };
        // SAFETY: the library writes at most the buffer's length.
        match unsafe { rn_tcp_read(self.stack, id, buffer.as_mut_ptr(), buffer.len()) } {
            0 => Received::Nothing,
            RN_END => Received::Finished,
            n if n > 0 => Received::Data(n as usize),
            _ => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, socket: usize) {
        self.end(socket, rn_tcp_close);
    }

    fn tcp_abort(&mut self, socket: usize) {
        self.end(socket, rn_tcp_abort);
    }

    fn tcp_state(&self, socket: usize) -> TcpState {
        let id = match self.tcp[socket] {
            Tcp::Closed => return TcpState::Closed,
            Tcp::Listening(_) => return TcpState::Listen,
            Tcp::Connection(id) => id,
        };
        match self.info(id).state {
            1 => TcpState::SynSent,
            2 => TcpState::SynReceived,
            3 => TcpState::Established,
            4 => TcpState::FinWait1,
            5 => TcpState::FinWait2,
            6 => TcpState::CloseWait,
            7 => TcpState::Closing,
            8 => TcpState::LastAck,
            9 => TcpState::TimeWait,
            _ => TcpState::Closed,
        }
    }

    /// The library gives the room left, which is 0 after CLOSE whatever is
    /// queued: then this is the whole buffer.
    fn tcp_send_queue(&self, socket: usize) -> usize {
        match self.tcp[socket] {
            Tcp::Connection(id) => self
                .stream_bytes
                .saturating_sub(self.info(id).room as usize),
            Tcp::Closed | Tcp::Listening(_) => 0,
        }
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        let socket = self.udp_sockets;
        // SAFETY: the host's stack; null is for all its addresses.
        let bound = unsafe { rn_udp_bind(self.stack, socket, std::ptr::null(), port) };
        assert_eq!(bound, i32::from(port), "rn_udp_bind {port}");
        self.udp_sockets += 1;
        socket as usize
    }

    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let address = to_rn(to.ip());
        // SAFETY: the address and the data live through the call.
        refusal(unsafe {
            rn_udp_send(
                self.stack,
                socket as u32,
                &raw const address,
                to.port(),
                data.as_ptr(),
                data.len(),
            )
        })
    }

    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        // SAFETY: the host's stack.
        let got = unsafe { rn_udp_receive(self.stack, socket as u32) };
        if got.status != RN_OK {
            return None;
        }
        let data = if got.len == 0 {
            Vec::new()
        } else {
            // SAFETY: the library's octets are good until the next call with
            // this stack, and they are copied here.
            unsafe { std::slice::from_raw_parts(got.text, got.len) }.to_vec()
        };
        Some((data, SocketAddr::new(from_rn(got.from), got.from_port)))
    }

    fn dhcp_socket(&mut self) -> usize {
        0
    }

    fn dhcp_lease(&mut self, _socket: usize) -> Option<Lease> {
        None
    }

    fn dns_socket(&mut self, _servers: &[IpAddr]) -> usize {
        0
    }

    fn dns_query(&mut self, _socket: usize, _name: &str, _v6: bool) -> Result<usize, String> {
        Err("rattle-network has no DNS client".into())
    }

    fn dns_answer(&mut self, _socket: usize, _query: usize) -> Answer {
        Answer::Failed
    }
}
