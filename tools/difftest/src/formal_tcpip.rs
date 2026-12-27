//! Formal-TCPIP as a [`Stack`]: its single-threaded build
//! (`FSA_HOST_NO_SYS`), through the functions of `host_runtime.h`, on
//! Ethernet frames handed over in memory.
//!
//! The library keeps each stack behind its own pointer. Its one global, the
//! clock function, is read only for a time below 0 or a call that waits, and
//! no call here is either, so any number of hosts run at once and runs may
//! have it on both ends. It asks for no random numbers: the caller gives the
//! first sequence number of a connection it opens (drawn here from the
//! host's seed), and those a listener makes all start at the same number. So
//! a run repeats exactly.
//!
//! What differs from the other stacks:
//!
//! - Its clock counts milliseconds.
//! - A receive buffer has 1460 to 32768 octets, a send buffer at most 8192:
//!   a socket that asks for another size gets the nearest.
//! - Timestamps, window scaling and SACK are always offered. It has no user
//!   timeout and no CUBIC.
//! - The hop limit is the host's: it is the one its sockets ask for when they
//!   all ask for the same ([`HostConfig::tcp`]).
//! - A listener gives any number of connections. Here a listening socket
//!   becomes one connection, as smoltcp's do: the listener ends with the last
//!   socket waiting at its port, and a connection no socket waits for is
//!   reset. A waiting socket is LISTEN until its connection is ESTABLISHED, so
//!   SYN-RECEIVED never shows there.
//! - RECEIVE says the same at the peer's FIN and after a reset. They are told
//!   apart here by the states the connection went through.
//! - The MTU is at most 1500 octets ([`MAX_MTU`]).
//! - Its DHCP and DNS clients are not driven.

#![allow(
    unsafe_code,
    reason = "calls into the Formal-TCPIP library: each call passes a stack fsa_host_create gave, buffers that live for the call and lengths that match them"
)]

use std::collections::VecDeque;
use std::ffi::{c_int, c_void};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::ptr::null;

use crate::dst::plan::Rng;
use crate::stack::{
    AckDelay, Answer, HostConfig, Lease, Received, Stack, TcpOptions, TcpSetting, TcpState,
};

/// The largest MTU the library takes.
pub const MAX_MTU: usize = 1500;

const NAME: &str = "formal";

/// Octets of a datagram the library keeps for the program
/// (`FSA_HOST_UDP_MAX_PAYLOAD`, which `build.rs` sets).
const DATAGRAM_BYTES: usize = 6600;

/// The connections a listener lets wait, the most the library takes.
const BACKLOG: i64 = 16;

const FSA_OK: c_int = 0;

/// The option numbers of `fsa_host_tcp_setopt`, as `tcpip_sock.c` uses them.
mod option {
    use std::ffi::c_int;
    pub const KEEP_ALIVE: c_int = 1;
    pub const NO_DELAY: c_int = 2;
    pub const BACKLOG: c_int = 3;
    pub const KEEP_IDLE_MS: c_int = 5;
    pub const KEEP_INTERVAL_MS: c_int = 6;
    pub const RECEIVE_BUFFER: c_int = 8;
    pub const SEND_BUFFER: c_int = 9;
    pub const ACK_DELAY_MS: c_int = 10;
}

/// `fsa_host_stack_t`, known only by its pointer.
#[repr(C)]
struct FsaHost {
    _private: [u8; 0],
}

/// `fsa_host_udp_dgram_t`.
#[repr(C)]
struct FsaDatagram {
    from: [u8; 4],
    from6: [u8; 16],
    ip_len: u8,
    from_port: u16,
    port: u16,
    len: u16,
    data: [u8; DATAGRAM_BYTES],
}

type Transmit = unsafe extern "C" fn(*mut c_void, *const u8, u16, i64);

unsafe extern "C" {
    fn fsa_host_create(transmit: Transmit, context: *mut c_void, pcap: *mut c_void)
    -> *mut FsaHost;
    fn fsa_host_destroy(host: *mut FsaHost, now: i64);
    fn fsa_host_set_loopback(host: *mut FsaHost, enabled: c_int) -> c_int;
    fn fsa_host_init_if(
        host: *mut FsaHost,
        now: i64,
        ip: *const u8,
        mask: *const u8,
        gateway: *const u8,
        mac: *const u8,
        mtu: u16,
    ) -> c_int;
    fn fsa_host_init_if6(
        host: *mut FsaHost,
        now: i64,
        ip: *const u8,
        prefix: u8,
        gateway: *const u8,
        mac: *const u8,
        mtu: u16,
    ) -> c_int;
    fn fsa_host_set_ip_ttl(host: *mut FsaHost, ttl: u8) -> c_int;
    fn fsa_host_set_ipv6_hlim(host: *mut FsaHost, hop_limit: u8) -> c_int;
    fn fsa_host_input_frame(host: *mut FsaHost, now: i64, frame: *const u8, len: u16) -> c_int;
    fn fsa_host_tick(host: *mut FsaHost, now: i64) -> c_int;
    fn fsa_host_next_due_ms(host: *mut FsaHost) -> i64;
    fn fsa_host_tcp_open(host: *mut FsaHost) -> c_int;
    fn fsa_host_tcp_state(host: *mut FsaHost, slot: c_int) -> c_int;
    fn fsa_host_tcp_listen(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        ip: *const u8,
        port: u16,
    ) -> c_int;
    fn fsa_host_tcp_accept(
        host: *mut FsaHost,
        slot: c_int,
        accepted: *mut c_void,
        timeout: u32,
    ) -> c_int;
    fn fsa_host_tcp_connect(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        ip: *const u8,
        port: u16,
        remote: *const u8,
        remote_port: u16,
        first: u32,
    ) -> c_int;
    fn fsa_host_tcp6_connect(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        ip: *const u8,
        port: u16,
        remote: *const u8,
        remote_port: u16,
        first: u32,
    ) -> c_int;
    fn fsa_host_tcp_write(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        data: *const u8,
        len: u32,
    ) -> c_int;
    fn fsa_host_tcp_recv(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        buffer: *mut u8,
        len: u32,
        end: *mut c_int,
        timeout: u32,
    ) -> c_int;
    fn fsa_host_tcp_close(host: *mut FsaHost, now: i64, slot: c_int) -> c_int;
    fn fsa_host_tcp_abort(host: *mut FsaHost, now: i64, slot: c_int) -> c_int;
    fn fsa_host_tcp_setopt(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        option: c_int,
        value: i64,
    ) -> c_int;
    fn fsa_host_udp_open(host: *mut FsaHost) -> c_int;
    fn fsa_host_udp_bind(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        ip: *const u8,
        port: u16,
    ) -> c_int;
    fn fsa_host_udp_sendto(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        from: *const u8,
        to: *const u8,
        port: u16,
        data: *const u8,
        len: u16,
    ) -> c_int;
    fn fsa_host_udp6_sendto(
        host: *mut FsaHost,
        now: i64,
        slot: c_int,
        from: *const u8,
        to: *const u8,
        port: u16,
        data: *const u8,
        len: u16,
    ) -> c_int;
    fn fsa_host_udp_recv(
        host: *mut FsaHost,
        slot: c_int,
        datagram: *mut FsaDatagram,
        timeout: u32,
    ) -> c_int;
    fn formal_tcpip_queued(host: *const FsaHost, slot: c_int) -> u16;
    fn formal_tcpip_datagram_bytes() -> u32;
}

/// Takes a frame the library sends; `context` is the host's list of them.
unsafe extern "C" fn transmit(context: *mut c_void, frame: *const u8, len: u16, _now: i64) {
    // SAFETY: the context `Host::new` gave, which nothing else borrows while
    // the library runs, and the library's frame of `len` octets.
    unsafe {
        let sent = &mut *context.cast::<Vec<Vec<u8>>>();
        sent.push(std::slice::from_raw_parts(frame, usize::from(len)).to_vec());
    }
}

/// A TCP socket of the harness.
struct Tcp {
    options: TcpOptions,
    at: At,
}

/// Where a socket stands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum At {
    /// Not opened, or without a place in the library again.
    Closed,
    /// Waiting at this port.
    Listening(u16),
    /// The connection in this place of the library's.
    Connection {
        slot: c_int,
        /// The peer's FIN was taken.
        fin: bool,
        /// The connection reached CLOSED: the library may give its place to
        /// another at any time.
        over: bool,
    },
}

/// A listener of the library's.
struct Listener {
    slot: c_int,
    port: u16,
    /// Not closed. A closed one still gets the connections whose handshake
    /// had begun.
    open: bool,
}

/// A Formal-TCPIP stack and its sockets.
pub struct Host {
    library: *mut FsaHost,
    /// The frames sent and not yet taken: a `Vec` in a box of its own, which
    /// the library writes to through [`transmit`].
    sent: *mut Vec<Vec<u8>>,
    addresses: Vec<IpAddr>,
    /// The time of the last poll (or of the start), in milliseconds.
    now: i64,
    rx: VecDeque<Vec<u8>>,
    tcp: Vec<Tcp>,
    listeners: Vec<Listener>,
    random: Rng,
}

fn refusal(status: c_int) -> Result<(), String> {
    if status == FSA_OK {
        Ok(())
    } else {
        Err(format!("Formal-TCPIP status {status}"))
    }
}

impl Host {
    /// Formal-TCPIP on `config`, started at `now_us`.
    ///
    /// # Panics
    ///
    /// When the library refuses the host's settings.
    #[must_use]
    pub fn new(config: &HostConfig, now_us: i64) -> Self {
        // SAFETY: a constant of the library's build.
        let datagram = unsafe { formal_tcpip_datagram_bytes() };
        assert_eq!(datagram as usize, size_of::<FsaDatagram>());
        let sent: *mut Vec<Vec<u8>> = Box::into_raw(Box::default());
        // SAFETY: the list lives until the host is dropped.
        let host = unsafe { fsa_host_create(transmit, sent.cast(), std::ptr::null_mut()) };
        assert!(!host.is_null(), "fsa_host_create");
        let now = now_us / 1000;
        let mtu = config.mtu as u16;
        let router = match config.router4 {
            Some(IpAddr::V4(router)) => router,
            _ => Ipv4Addr::UNSPECIFIED,
        };
        // SAFETY: the host just made; the addresses live through each call.
        unsafe {
            // Without its loopback, each frame goes out as it is made.
            fsa_host_set_loopback(host, 0);
            for (ip, prefix) in &config.addresses {
                let status = match ip {
                    IpAddr::V4(ip) => fsa_host_init_if(
                        host,
                        now,
                        ip.octets().as_ptr(),
                        Ipv4Addr::from(u32::MAX << (32 - prefix)).octets().as_ptr(),
                        router.octets().as_ptr(),
                        config.mac.as_ptr(),
                        mtu,
                    ),
                    IpAddr::V6(ip) => fsa_host_init_if6(
                        host,
                        now,
                        ip.octets().as_ptr(),
                        *prefix,
                        Ipv6Addr::UNSPECIFIED.octets().as_ptr(),
                        config.mac.as_ptr(),
                        mtu,
                    ),
                };
                assert_eq!(status, FSA_OK, "address {ip}, MTU {mtu}");
            }
            if let Some(hops) = config.tcp.hop_limit {
                assert_eq!(fsa_host_set_ip_ttl(host, hops), 0, "TTL {hops}");
                assert_eq!(fsa_host_set_ipv6_hlim(host, hops), 0, "hop limit {hops}");
            }
        }
        Self {
            library: host,
            sent,
            addresses: config.addresses.iter().map(|(ip, _)| *ip).collect(),
            now,
            rx: VecDeque::new(),
            tcp: Vec::new(),
            listeners: Vec::new(),
            random: Rng::new(config.seed),
        }
    }

    fn state(&self, slot: c_int) -> TcpState {
        // SAFETY: the host's stack.
        match unsafe { fsa_host_tcp_state(self.library, slot) } {
            1 => TcpState::Listen,
            2 => TcpState::SynSent,
            3 => TcpState::SynReceived,
            4 => TcpState::Established,
            5 => TcpState::FinWait1,
            6 => TcpState::FinWait2,
            7 => TcpState::CloseWait,
            8 => TcpState::Closing,
            9 => TcpState::LastAck,
            10 => TcpState::TimeWait,
            _ => TcpState::Closed,
        }
    }

    /// Notes which connections took a FIN and which ended.
    fn look(&mut self) {
        for socket in 0..self.tcp.len() {
            let At::Connection {
                slot,
                fin,
                over: false,
            } = self.tcp[socket].at
            else {
                continue;
            };
            let state = self.state(slot);
            self.tcp[socket].at = At::Connection {
                slot,
                fin: fin
                    || matches!(
                        state,
                        TcpState::CloseWait
                            | TcpState::Closing
                            | TcpState::LastAck
                            | TcpState::TimeWait
                    ),
                over: state == TcpState::Closed,
            };
        }
    }

    /// The library gave `slot` to a new connection or listener: what had it
    /// before is gone.
    fn given(&mut self, slot: c_int) {
        for socket in &mut self.tcp {
            if matches!(socket.at, At::Connection { slot: had, .. } if had == slot) {
                socket.at = At::Closed;
            }
        }
        self.listeners.retain(|l| l.slot != slot);
    }

    /// A free place of the library's.
    fn open(&mut self) -> Result<c_int, String> {
        // SAFETY: the host's stack.
        let slot = unsafe { fsa_host_tcp_open(self.library) };
        if slot < 0 {
            return Err("no TCP place is free".into());
        }
        self.given(slot);
        Ok(slot)
    }

    fn set(&self, slot: c_int, option: c_int, value: i64) -> bool {
        // SAFETY: the host's stack.
        unsafe { fsa_host_tcp_setopt(self.library, self.now, slot, option, value) == FSA_OK }
    }

    fn set_keep_alive(&self, slot: c_int, interval: Option<u64>) -> bool {
        let Some(ms) = interval else {
            return self.set(slot, option::KEEP_ALIVE, 0);
        };
        self.set(slot, option::KEEP_IDLE_MS, ms as i64)
            && self.set(slot, option::KEEP_INTERVAL_MS, ms as i64)
            && self.set(slot, option::KEEP_ALIVE, 1)
    }

    fn set_ack_delay(&self, slot: c_int, delay: AckDelay) -> bool {
        let ms = match delay {
            // What the library starts with.
            AckDelay::Default => 40,
            AckDelay::Off => 0,
            // The library takes at most half a second.
            AckDelay::Ms(ms) => ms.min(500) as i64,
        };
        self.set(slot, option::ACK_DELAY_MS, ms)
    }

    /// Gives a place what its socket asks for.
    fn configure(&self, slot: c_int, options: &TcpOptions) -> Result<(), String> {
        let set = self.set(slot, option::NO_DELAY, i64::from(!options.nagle))
            && self.set(slot, option::RECEIVE_BUFFER, options.rx_bytes as i64)
            && self.set(slot, option::SEND_BUFFER, options.tx_bytes as i64)
            && self.set_ack_delay(slot, options.ack_delay)
            && self.set_keep_alive(slot, options.keep_alive_ms);
        set.then_some(())
            .ok_or_else(|| "Formal-TCPIP refused a socket option".into())
    }

    /// Gives each connection whose handshake is done to the socket that has
    /// waited longest at its port, or resets it when none waits.
    fn accept(&mut self) {
        let mut next = 0;
        while let Some(&Listener { slot, port, .. }) = self.listeners.get(next) {
            // SAFETY: the host's stack; null asks for nothing but the place.
            let child = unsafe { fsa_host_tcp_accept(self.library, slot, std::ptr::null_mut(), 0) };
            if child < 0 {
                next += 1;
                continue;
            }
            self.given(child);
            let waiting = self.tcp.iter().position(|t| t.at == At::Listening(port));
            if let Some(socket) = waiting {
                // A connection has its listener's buffers and Nagle setting,
                // and not its ACK delay.
                self.set_ack_delay(child, self.tcp[socket].options.ack_delay);
                self.tcp[socket].at = At::Connection {
                    slot: child,
                    fin: false,
                    over: false,
                };
                self.unlisten(port);
            } else {
                // SAFETY: the host's stack.
                unsafe { fsa_host_tcp_abort(self.library, self.now, child) };
            }
        }
    }

    /// Ends the listener at `port` once no socket waits there.
    fn unlisten(&mut self, port: u16) {
        if self.tcp.iter().any(|t| t.at == At::Listening(port)) {
            return;
        }
        for listener in &mut self.listeners {
            if listener.port == port && listener.open {
                listener.open = false;
                // SAFETY: the host's stack.
                unsafe { fsa_host_tcp_close(self.library, self.now, listener.slot) };
            }
        }
    }

    /// CLOSE or ABORT, whichever `end` is.
    fn end(&mut self, socket: usize, end: unsafe extern "C" fn(*mut FsaHost, i64, c_int) -> c_int) {
        match self.tcp[socket].at {
            At::Closed | At::Connection { over: true, .. } => {}
            At::Listening(port) => {
                self.tcp[socket].at = At::Closed;
                self.unlisten(port);
            }
            At::Connection { slot, .. } => {
                // SAFETY: the host's stack.
                unsafe { end(self.library, self.now, slot) };
                self.look();
            }
        }
    }

    /// The host's address of `to`'s family.
    fn own(&self, to: IpAddr) -> Result<IpAddr, String> {
        self.addresses
            .iter()
            .copied()
            .find(|own| own.is_ipv4() == to.is_ipv4())
            .ok_or_else(|| format!("no address to reach {to} from"))
    }
}

impl Drop for Host {
    fn drop(&mut self) {
        // SAFETY: the host's stack and its list, which nothing uses after
        // this.
        unsafe {
            fsa_host_destroy(self.library, self.now);
            drop(Box::from_raw(self.sent));
        }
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
        self.now = now_us / 1000;
        while let Some(frame) = self.rx.pop_front() {
            // SAFETY: the frame lives through the call.
            unsafe {
                fsa_host_input_frame(self.library, self.now, frame.as_ptr(), frame.len() as u16);
            }
            self.look();
            self.accept();
        }
        // SAFETY: the host's stack, and its list while the library is not
        // running.
        unsafe {
            fsa_host_tick(self.library, self.now);
            out.append(&mut *self.sent);
        }
        self.look();
    }

    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        // SAFETY: the host's list while the library is not running.
        if !self.rx.is_empty() || unsafe { !(*self.sent).is_empty() } {
            return Some(now_us);
        }
        // SAFETY: the host's stack.
        let at = unsafe { fsa_host_next_due_ms(self.library) };
        (at >= 0).then_some(at * 1000)
    }

    fn rx_pending(&self) -> Option<usize> {
        Some(self.rx.len())
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        self.tcp.push(Tcp {
            options: *options,
            at: At::Closed,
        });
        self.tcp.len() - 1
    }

    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        if !self.listeners.iter().any(|l| l.port == port && l.open) {
            let slot = self.open()?;
            self.configure(slot, &self.tcp[socket].options)?;
            self.set(slot, option::BACKLOG, BACKLOG);
            // SAFETY: the host's stack; null is for all its addresses.
            refusal(unsafe { fsa_host_tcp_listen(self.library, self.now, slot, null(), port) })?;
            self.listeners.push(Listener {
                slot,
                port,
                open: true,
            });
        }
        self.tcp[socket].at = At::Listening(port);
        Ok(())
    }

    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        let own = self.own(remote.ip())?;
        let slot = self.open()?;
        self.configure(slot, &self.tcp[socket].options)?;
        let first = self.random.next() as u32;
        let (host, now, port) = (self.library, self.now, remote.port());
        // SAFETY: the addresses live through the call.
        refusal(unsafe {
            match (own, remote.ip()) {
                (IpAddr::V4(own), IpAddr::V4(to)) => fsa_host_tcp_connect(
                    host,
                    now,
                    slot,
                    own.octets().as_ptr(),
                    local_port,
                    to.octets().as_ptr(),
                    port,
                    first,
                ),
                (own, to) => fsa_host_tcp6_connect(
                    host,
                    now,
                    slot,
                    octets6(own).as_ptr(),
                    local_port,
                    octets6(to).as_ptr(),
                    port,
                    first,
                ),
            }
        })?;
        self.tcp[socket].at = At::Connection {
            slot,
            fin: false,
            over: false,
        };
        Ok(())
    }

    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        let At::Connection {
            slot, over: false, ..
        } = self.tcp[socket].at
        else {
            return 0;
        };
        // SAFETY: the data lives through the call.
        let taken = unsafe {
            fsa_host_tcp_write(
                self.library,
                self.now,
                slot,
                data.as_ptr(),
                data.len() as u32,
            )
        };
        taken.max(0) as usize
    }

    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        let At::Connection { slot, fin, .. } = self.tcp[socket].at else {
            return Received::Invalid;
        };
        let mut end = 0;
        // SAFETY: the library writes at most the buffer's length.
        let got = unsafe {
            fsa_host_tcp_recv(
                self.library,
                self.now,
                slot,
                buffer.as_mut_ptr(),
                buffer.len() as u32,
                &raw mut end,
                0,
            )
        };
        match (got, end != 0) {
            (1.., _) => Received::Data(got as usize),
            (0, false) => Received::Nothing,
            (0, true) if fin => Received::Finished,
            _ => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, socket: usize) {
        self.end(socket, fsa_host_tcp_close);
    }

    fn tcp_abort(&mut self, socket: usize) {
        self.end(socket, fsa_host_tcp_abort);
    }

    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        let options = &mut self.tcp[socket].options;
        match setting {
            TcpSetting::Nagle(on) => options.nagle = on,
            TcpSetting::KeepAlive(interval) => options.keep_alive_ms = interval,
            TcpSetting::AckDelay(delay) => options.ack_delay = delay,
            TcpSetting::Timeout(_)
            | TcpSetting::HopLimit(_)
            | TcpSetting::Congestion(_)
            | TcpSetting::Timestamps(_) => return false,
        }
        let At::Connection {
            slot, over: false, ..
        } = self.tcp[socket].at
        else {
            return true;
        };
        match setting {
            TcpSetting::Nagle(on) => self.set(slot, option::NO_DELAY, i64::from(!on)),
            TcpSetting::KeepAlive(interval) => self.set_keep_alive(slot, interval),
            TcpSetting::AckDelay(delay) => self.set_ack_delay(slot, delay),
            _ => false,
        }
    }

    fn tcp_state(&self, socket: usize) -> TcpState {
        match self.tcp[socket].at {
            At::Closed | At::Connection { over: true, .. } => TcpState::Closed,
            At::Listening(_) => TcpState::Listen,
            At::Connection { slot, .. } => self.state(slot),
        }
    }

    fn tcp_send_queue(&self, socket: usize) -> usize {
        match self.tcp[socket].at {
            At::Connection {
                slot, over: false, ..
            } => {
                // SAFETY: the host's stack.
                usize::from(unsafe { formal_tcpip_queued(self.library, slot) })
            }
            _ => 0,
        }
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        // SAFETY: the host's stack; null is for all its addresses.
        unsafe {
            let slot = fsa_host_udp_open(self.library);
            assert!(slot >= 0, "no UDP place is free");
            let bound = fsa_host_udp_bind(self.library, self.now, slot, null(), port);
            assert_eq!(bound, FSA_OK, "fsa_host_udp_bind {port}");
            slot as usize
        }
    }

    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let own = self.own(to.ip())?;
        let (host, now, slot, port) = (self.library, self.now, socket as c_int, to.port());
        let (text, len) = (data.as_ptr(), data.len() as u16);
        // SAFETY: the addresses and the data live through the call.
        refusal(unsafe {
            match (own, to.ip()) {
                (IpAddr::V4(own), IpAddr::V4(to)) => fsa_host_udp_sendto(
                    host,
                    now,
                    slot,
                    own.octets().as_ptr(),
                    to.octets().as_ptr(),
                    port,
                    text,
                    len,
                ),
                (own, to) => fsa_host_udp6_sendto(
                    host,
                    now,
                    slot,
                    octets6(own).as_ptr(),
                    octets6(to).as_ptr(),
                    port,
                    text,
                    len,
                ),
            }
        })
    }

    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        let mut got = FsaDatagram {
            from: [0; 4],
            from6: [0; 16],
            ip_len: 0,
            from_port: 0,
            port: 0,
            len: 0,
            data: [0; DATAGRAM_BYTES],
        };
        // SAFETY: a datagram of the library's layout to write.
        let len = unsafe { fsa_host_udp_recv(self.library, socket as c_int, &raw mut got, 0) };
        let data = got.data[..usize::try_from(len).ok()?].to_vec();
        let from = if got.ip_len == 4 {
            IpAddr::from(got.from)
        } else {
            IpAddr::from(got.from6)
        };
        Some((data, SocketAddr::new(from, got.from_port)))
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
        Err("Formal-TCPIP's DNS client is not driven here".into())
    }

    fn dns_answer(&mut self, _socket: usize, _query: usize) -> Answer {
        Answer::Failed
    }
}

/// The octets of an IPv6 address; an IPv4 address does not occur
/// ([`Host::own`] gives an address of the destination's family).
const fn octets6(ip: IpAddr) -> [u8; 16] {
    match ip {
        IpAddr::V6(ip) => ip.octets(),
        IpAddr::V4(ip) => ip.to_ipv6_mapped().octets(),
    }
}
