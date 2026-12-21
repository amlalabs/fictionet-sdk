//! lwIP as a [`Stack`]: its raw callback API (`NO_SYS=1`) behind the
//! C shim in `lwip/shim.c`, frames handed over in memory.
//!
//! lwIP keeps its state in globals, many of them file statics `lwip_init`
//! does not reset, so lwIP and the shim are a shared library `build.rs`
//! makes, which each [`Host`] loads afresh and unloads at its end: one lwIP
//! host exists at a time in the process (a [`Host`] holds its turn at the
//! library, a [`Turn`], for its life), and runs with lwIP on both ends cannot be made. Settings lwIP fixes at build time for every
//! connection (`lwip/lwipopts.h`) are not the socket's: the receive window
//! (`TCP_WND`), timestamps (offered on every SYN), delayed ACKs (lwIP's
//! 250 ms timer) and congestion control (lwIP has one). lwIP has no user
//! timeout. The send buffer, Nagle, keep-alive and the hop limit are set per
//! socket.
//!
//! The shim's own state (the clock, the random state, the frames sent, the
//! interface, the sockets and the DNS queries) is one `struct lwip_host`,
//! which lives in a [`Context`] the [`Host`] owns and passes to every call.

#![allow(
    unsafe_code,
    reason = "loads the lwIP library and calls into it: each call passes buffers that live for the call and lengths that match them"
)]

use std::collections::VecDeque;
use std::ffi::{CString, c_void};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

use crate::library::{Context, Library};
use crate::stack::{Answer, HostConfig, Lease, Received, Stack, TcpOptions, TcpState};
use crate::suite::{Turn, Turns};

/// The shim's functions (`lwip/shim.c`), each `lwip_difftest_<name>`.
macro_rules! shim {
    ($($name:ident: fn($($arg:ident: $ty:ty),*) $(-> $ret:ty)?;)*) => {
        /// The shim's functions in one loaded copy of the library.
        struct Shim {
            $($name: unsafe extern "C" fn($($ty),*) $(-> $ret)?,)*
        }

        impl Shim {
            /// # Safety
            ///
            /// The library is the shim's, and outlives what this gives.
            unsafe fn find(library: &Library) -> Self {
                // SAFETY: each type is the shim function's signature.
                unsafe {
                    Self {
                        $($name: library.function(
                            &CString::new(concat!("lwip_difftest_", stringify!($name)))
                                .expect("no NUL"),
                        ),)*
                    }
                }
            }
        }
    };
}

shim! {
    host_size: fn() -> usize;
    host_align: fn() -> usize;
    host_new: fn(host: *mut c_void, mac: *const u8, seed: u64, mtu: u16, v4: *const u8, prefix4: u8, router4: *const u8, v6: *const u8);
    set_time: fn(host: *mut c_void, now_ms: u32);
    input: fn(host: *mut c_void, data: *const u8, len: usize);
    timers: fn(host: *mut c_void);
    next_ms: fn(host: *mut c_void) -> i64;
    has_frame: fn(host: *mut c_void) -> i32;
    frame_len: fn(host: *mut c_void) -> usize;
    frame_pop: fn(host: *mut c_void, out: *mut u8);
    tcp_socket: fn(host: *mut c_void, rx: u32, tx: u32, nagle: i32, keep_alive_ms: u32, ttl: u8) -> i32;
    tcp_listen: fn(host: *mut c_void, socket: i32, port: u16) -> i32;
    tcp_connect: fn(host: *mut c_void, socket: i32, v6: i32, addr: *const u8, port: u16, local_port: u16) -> i32;
    tcp_send: fn(host: *mut c_void, socket: i32, data: *const u8, len: usize) -> usize;
    tcp_recv: fn(host: *mut c_void, socket: i32, buffer: *mut u8, len: usize) -> i64;
    tcp_close: fn(host: *mut c_void, socket: i32);
    tcp_abort: fn(host: *mut c_void, socket: i32);
    tcp_state: fn(host: *mut c_void, socket: i32) -> i32;
    tcp_send_queue: fn(host: *mut c_void, socket: i32) -> usize;
    udp_socket: fn(host: *mut c_void, port: u16) -> i32;
    udp_send: fn(host: *mut c_void, socket: i32, data: *const u8, len: usize, v6: i32, addr: *const u8, port: u16) -> i32;
    udp_peek: fn(host: *mut c_void, socket: i32) -> i64;
    udp_pop: fn(host: *mut c_void, socket: i32, out: *mut u8, v6: *mut i32, addr: *mut u8, port: *mut u16);
    dhcp_socket: fn(host: *mut c_void) -> i32;
    dhcp_lease: fn(host: *mut c_void, addr: *mut u8, prefix: *mut u8, router: *mut u8, dns: *mut u8, max: i32) -> i32;
    dns_socket: fn(host: *mut c_void, servers: *const u8, v6: *const i32, n: i32) -> i32;
    dns_query: fn(host: *mut c_void, name: *const std::ffi::c_char, v6: i32) -> i32;
    dns_answer: fn(host: *mut c_void, query: i32, v6: *mut i32, addr: *mut u8) -> i32;
    host_end: fn(host: *mut c_void);
}

const NAME: &str = "lwip";

/// The library `build.rs` made.
const LIBRARY: &str = env!("LWIP_DIFFTEST_LIBRARY");

/// lwIP and the frames given to it but not yet run.
pub struct Host {
    shim: Shim,
    rx: VecDeque<Vec<u8>>,
    /// The shim's state for this host, which lwIP's lists point into.
    context: Context,
    /// Before the turn: unloaded before the next host can load it.
    _library: Library,
    _turn: Turn,
}

fn octets(ip: IpAddr) -> (i32, [u8; 16]) {
    let mut out = [0u8; 16];
    match ip {
        IpAddr::V4(a) => {
            out[..4].copy_from_slice(&a.octets());
            (0, out)
        }
        IpAddr::V6(a) => (1, a.octets()),
    }
}

fn address(v6: i32, bytes: &[u8; 16]) -> IpAddr {
    if v6 == 0 {
        IpAddr::V4(Ipv4Addr::new(bytes[0], bytes[1], bytes[2], bytes[3]))
    } else {
        IpAddr::V6(Ipv6Addr::from(*bytes))
    }
}

fn refusal(err: i32) -> Result<(), String> {
    if err == 0 {
        Ok(())
    } else {
        Err(format!("lwIP err_t {err}"))
    }
}

const fn socket(index: usize) -> i32 {
    index as i32
}

impl Host {
    /// lwIP on `config`, started at `now_us`; waits in `turns` for any
    /// other lwIP host made with them to end.
    #[must_use]
    pub fn new(config: &HostConfig, now_us: i64, turns: &Turns) -> Self {
        let turn = turns.take(LIBRARY);
        let library = Library::load(LIBRARY);
        // SAFETY: the shim's library; the host keeps it loaded for as long
        // as it has the functions.
        let shim = unsafe { Shim::find(&library) };
        // SAFETY: no arguments.
        let context = unsafe { Context::new((shim.host_size)(), (shim.host_align)()) };
        let v4 = config.addresses.iter().find_map(|(ip, prefix)| match ip {
            IpAddr::V4(a) => Some((a.octets(), *prefix)),
            IpAddr::V6(_) => None,
        });
        let v6 = config.addresses.iter().find_map(|(ip, _)| match ip {
            IpAddr::V6(a) => Some(a.octets()),
            IpAddr::V4(_) => None,
        });
        let router = match config.router4 {
            Some(IpAddr::V4(a)) => Some(a.octets()),
            _ => None,
        };
        let v4_ptr = v4.as_ref().map_or(std::ptr::null(), |(a, _)| a.as_ptr());
        let v6_ptr = v6.as_ref().map_or(std::ptr::null(), |a| a.as_ptr());
        let router_ptr = router.as_ref().map_or(std::ptr::null(), |a| a.as_ptr());
        // SAFETY: the context is a zeroed `struct lwip_host`; the addresses
        // are 6, 4, 4 and 16 octets, or null where the shim takes "none";
        // they live through the call.
        unsafe {
            (shim.host_new)(
                context.host(),
                config.mac.as_ptr(),
                config.seed,
                config.mtu as u16,
                v4_ptr,
                v4.map_or(0, |(_, p)| p),
                router_ptr,
                v6_ptr,
            );
            (shim.set_time)(context.host(), (now_us / 1000) as u32);
        }
        Self {
            shim,
            rx: VecDeque::new(),
            context,
            _library: library,
            _turn: turn,
        }
    }

    fn drain(&self, out: &mut Vec<Vec<u8>>) {
        // SAFETY: each frame is copied into a buffer of the length the shim
        // gave for it.
        unsafe {
            while (self.shim.has_frame)(self.context.host()) != 0 {
                let mut frame = vec![0u8; (self.shim.frame_len)(self.context.host())];
                (self.shim.frame_pop)(self.context.host(), frame.as_mut_ptr());
                out.push(frame);
            }
        }
    }
}

impl Drop for Host {
    fn drop(&mut self) {
        // SAFETY: the host's context; the library is still loaded.
        unsafe { (self.shim.host_end)(self.context.host()) };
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
        // SAFETY: each frame lives through its call.
        unsafe {
            (self.shim.set_time)(self.context.host(), (now_us / 1000) as u32);
            while let Some(frame) = self.rx.pop_front() {
                (self.shim.input)(self.context.host(), frame.as_ptr(), frame.len());
            }
            (self.shim.timers)(self.context.host());
        }
        self.drain(out);
    }

    fn poll_at(&mut self, _now_us: i64) -> Option<i64> {
        // SAFETY: the host's context.
        let next = unsafe { (self.shim.next_ms)(self.context.host()) };
        (next >= 0).then_some(next * 1000)
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        // SAFETY: the host's context and plain values.
        let index = unsafe {
            (self.shim.tcp_socket)(
                self.context.host(),
                options.rx_bytes as u32,
                options.tx_bytes as u32,
                i32::from(options.nagle),
                options.keep_alive_ms.map_or(0, |ms| ms as u32),
                options.hop_limit.unwrap_or(0),
            )
        };
        assert!(index >= 0, "lwIP: out of sockets");
        index as usize
    }

    fn tcp_listen(&mut self, index: usize, port: u16) -> Result<(), String> {
        // SAFETY: the host's context and plain values.
        refusal(unsafe { (self.shim.tcp_listen)(self.context.host(), socket(index), port) })
    }

    fn tcp_connect(
        &mut self,
        index: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        let (v6, addr) = octets(remote.ip());
        // SAFETY: `addr` is 16 octets and lives through the call.
        refusal(unsafe {
            (self.shim.tcp_connect)(
                self.context.host(),
                socket(index),
                v6,
                addr.as_ptr(),
                remote.port(),
                local_port,
            )
        })
    }

    fn tcp_send(&mut self, index: usize, data: &[u8]) -> usize {
        // SAFETY: `data` lives through the call; the shim reads `len` octets.
        unsafe {
            (self.shim.tcp_send)(
                self.context.host(),
                socket(index),
                data.as_ptr(),
                data.len(),
            )
        }
    }

    fn tcp_recv(&mut self, index: usize, buffer: &mut [u8]) -> Received {
        // SAFETY: the shim writes at most `len` octets into `buffer`.
        match unsafe {
            (self.shim.tcp_recv)(
                self.context.host(),
                socket(index),
                buffer.as_mut_ptr(),
                buffer.len(),
            )
        } {
            0 => Received::Nothing,
            -1 => Received::Finished,
            n if n > 0 => Received::Data(n as usize),
            _ => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, index: usize) {
        // SAFETY: the host's context and plain values.
        unsafe { (self.shim.tcp_close)(self.context.host(), socket(index)) }
    }

    fn tcp_abort(&mut self, index: usize) {
        // SAFETY: the host's context and plain values.
        unsafe { (self.shim.tcp_abort)(self.context.host(), socket(index)) }
    }

    fn tcp_state(&self, index: usize) -> TcpState {
        // SAFETY: the host's context and plain values.
        match unsafe { (self.shim.tcp_state)(self.context.host(), socket(index)) } {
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

    fn tcp_send_queue(&self, index: usize) -> usize {
        // SAFETY: the host's context and plain values.
        unsafe { (self.shim.tcp_send_queue)(self.context.host(), socket(index)) }
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        // SAFETY: the host's context and plain values.
        let index = unsafe { (self.shim.udp_socket)(self.context.host(), port) };
        assert!(index >= 0, "lwIP: out of sockets");
        index as usize
    }

    fn udp_send(&mut self, index: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let (v6, addr) = octets(to.ip());
        // SAFETY: `data` and the 16-octet `addr` live through the call.
        refusal(unsafe {
            (self.shim.udp_send)(
                self.context.host(),
                socket(index),
                data.as_ptr(),
                data.len(),
                v6,
                addr.as_ptr(),
                to.port(),
            )
        })
    }

    fn udp_recv(&mut self, index: usize) -> Option<(Vec<u8>, SocketAddr)> {
        // SAFETY: the datagram is copied into a buffer of the length the
        // shim gave for it, the address into 16 octets.
        unsafe {
            let len = (self.shim.udp_peek)(self.context.host(), socket(index));
            if len < 0 {
                return None;
            }
            let mut data = vec![0u8; len as usize];
            let (mut v6, mut addr, mut port) = (0i32, [0u8; 16], 0u16);
            (self.shim.udp_pop)(
                self.context.host(),
                socket(index),
                data.as_mut_ptr(),
                &raw mut v6,
                addr.as_mut_ptr(),
                &raw mut port,
            );
            Some((data, SocketAddr::new(address(v6, &addr), port)))
        }
    }

    fn dhcp_socket(&mut self) -> usize {
        // SAFETY: the host's context.
        let index = unsafe { (self.shim.dhcp_socket)(self.context.host()) };
        assert!(index >= 0, "lwIP: out of sockets");
        index as usize
    }

    fn dhcp_lease(&mut self, _index: usize) -> Option<Lease> {
        let (mut addr, mut prefix, mut router, mut dns) = ([0u8; 4], 0u8, [0u8; 4], [0u8; 16]);
        // SAFETY: 4, 1, 4 and 4 * 4 octets, as the shim writes for max = 4.
        let n = unsafe {
            (self.shim.dhcp_lease)(
                self.context.host(),
                addr.as_mut_ptr(),
                &raw mut prefix,
                router.as_mut_ptr(),
                dns.as_mut_ptr(),
                4,
            )
        };
        if n < 0 {
            return None;
        }
        let router = Ipv4Addr::from(router);
        Some(Lease {
            address: (IpAddr::V4(Ipv4Addr::from(addr)), prefix),
            router: (!router.is_unspecified()).then_some(IpAddr::V4(router)),
            dns: dns
                .chunks(4)
                .take(n as usize)
                .map(|c| IpAddr::V4(Ipv4Addr::new(c[0], c[1], c[2], c[3])))
                .collect(),
        })
    }

    fn dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        let mut bytes = Vec::new();
        let mut v6 = Vec::new();
        for server in servers {
            let (six, o) = octets(*server);
            bytes.extend_from_slice(&o);
            v6.push(six);
        }
        // SAFETY: 16 octets and one flag per server, alive through the call.
        let index = unsafe {
            (self.shim.dns_socket)(
                self.context.host(),
                bytes.as_ptr(),
                v6.as_ptr(),
                servers.len() as i32,
            )
        };
        assert!(index >= 0, "lwIP: out of sockets");
        index as usize
    }

    fn dns_query(&mut self, _index: usize, name: &str, v6: bool) -> Result<usize, String> {
        let name = CString::new(name).map_err(|e| e.to_string())?;
        // SAFETY: a NUL-terminated name alive through the call (lwIP copies it).
        let query =
            unsafe { (self.shim.dns_query)(self.context.host(), name.as_ptr(), i32::from(v6)) };
        if query < 0 {
            return Err(format!("lwIP err_t {query}"));
        }
        Ok(query as usize)
    }

    fn dns_answer(&mut self, _index: usize, query: usize) -> Answer {
        let (mut v6, mut addr) = (0i32, [0u8; 16]);
        // SAFETY: 16 octets for the address.
        match unsafe {
            (self.shim.dns_answer)(
                self.context.host(),
                query as i32,
                &raw mut v6,
                addr.as_mut_ptr(),
            )
        } {
            0 => Answer::Pending,
            1 => Answer::Addresses(vec![address(v6, &addr)]),
            _ => Answer::Failed,
        }
    }
}
