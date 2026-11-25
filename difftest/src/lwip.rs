//! lwIP 2.1.3 as a [`Stack`]: its raw callback API (`NO_SYS=1`) behind the
//! C shim in `lwip/shim.c`, frames handed over in memory.
//!
//! lwIP keeps its state in globals, so one lwIP host exists at a time in the
//! process: a [`Host`] holds [`LOCK`] for its life, and runs with lwIP on
//! both ends cannot be made. Settings lwIP fixes at build time for every
//! connection (`lwip/lwipopts.h`) are not the socket's: the receive window
//! (`TCP_WND`), timestamps (offered on every SYN), delayed ACKs (lwIP's
//! 250 ms timer) and congestion control (lwIP has one). lwIP has no user
//! timeout. The send buffer, Nagle, keep-alive and the hop limit are set per
//! socket.

#![allow(
    unsafe_code,
    reason = "calls into lwIP's C code: each call passes buffers that live for the call and lengths that match them"
)]

use std::collections::VecDeque;
use std::ffi::CString;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::sync::{Mutex, MutexGuard};

use crate::stack::{Answer, HostConfig, Lease, Received, Stack, TcpOptions, TcpState};

unsafe extern "C" {
    fn lwip_difftest_host_new(
        mac: *const u8,
        seed: u64,
        mtu: u16,
        v4: *const u8,
        prefix4: u8,
        router4: *const u8,
        v6: *const u8,
    );
    fn lwip_difftest_set_time(now_ms: u32);
    fn lwip_difftest_input(data: *const u8, len: usize);
    fn lwip_difftest_timers();
    fn lwip_difftest_next_ms() -> i64;
    fn lwip_difftest_has_frame() -> i32;
    fn lwip_difftest_frame_len() -> usize;
    fn lwip_difftest_frame_pop(out: *mut u8);
    fn lwip_difftest_tcp_socket(rx: u32, tx: u32, nagle: i32, keep_alive_ms: u32, ttl: u8) -> i32;
    fn lwip_difftest_tcp_listen(socket: i32, port: u16) -> i32;
    fn lwip_difftest_tcp_connect(
        socket: i32,
        v6: i32,
        addr: *const u8,
        port: u16,
        local_port: u16,
    ) -> i32;
    fn lwip_difftest_tcp_send(socket: i32, data: *const u8, len: usize) -> usize;
    fn lwip_difftest_tcp_recv(socket: i32, buffer: *mut u8, len: usize) -> i64;
    fn lwip_difftest_tcp_close(socket: i32);
    fn lwip_difftest_tcp_abort(socket: i32);
    fn lwip_difftest_tcp_state(socket: i32) -> i32;
    fn lwip_difftest_tcp_send_queue(socket: i32) -> usize;
    fn lwip_difftest_udp_socket(port: u16) -> i32;
    fn lwip_difftest_udp_send(
        socket: i32,
        data: *const u8,
        len: usize,
        v6: i32,
        addr: *const u8,
        port: u16,
    ) -> i32;
    fn lwip_difftest_udp_peek(socket: i32) -> i64;
    fn lwip_difftest_udp_pop(
        socket: i32,
        out: *mut u8,
        v6: *mut i32,
        addr: *mut u8,
        port: *mut u16,
    );
    fn lwip_difftest_dhcp_socket() -> i32;
    fn lwip_difftest_dhcp_lease(
        addr: *mut u8,
        prefix: *mut u8,
        router: *mut u8,
        dns: *mut u8,
        max: i32,
    ) -> i32;
    fn lwip_difftest_dns_socket(servers: *const u8, v6: *const i32, n: i32) -> i32;
    fn lwip_difftest_dns_query(name: *const std::ffi::c_char, v6: i32) -> i32;
    fn lwip_difftest_dns_answer(query: i32, v6: *mut i32, addr: *mut u8) -> i32;
}

/// Held by the one lwIP host alive.
static LOCK: Mutex<()> = Mutex::new(());

const NAME: &str = "lwip";

/// lwIP and the frames given to it but not yet run.
pub struct Host {
    rx: VecDeque<Vec<u8>>,
    _one: MutexGuard<'static, ()>,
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
    /// lwIP on `config`, started at `now_us`; waits for any other lwIP host
    /// in the process to end.
    #[must_use]
    pub fn new(config: &HostConfig, now_us: i64) -> Self {
        let one = LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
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
        // SAFETY: the addresses are 6, 4, 4 and 16 octets, or null where the
        // shim takes "none"; they live through the call.
        unsafe {
            lwip_difftest_host_new(
                config.mac.as_ptr(),
                config.seed,
                config.mtu as u16,
                v4_ptr,
                v4.map_or(0, |(_, p)| p),
                router_ptr,
                v6_ptr,
            );
            lwip_difftest_set_time((now_us / 1000) as u32);
        }
        Self {
            rx: VecDeque::new(),
            _one: one,
        }
    }

    fn drain(out: &mut Vec<Vec<u8>>) {
        // SAFETY: each frame is copied into a buffer of the length the shim
        // gave for it.
        unsafe {
            while lwip_difftest_has_frame() != 0 {
                let mut frame = vec![0u8; lwip_difftest_frame_len()];
                lwip_difftest_frame_pop(frame.as_mut_ptr());
                out.push(frame);
            }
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
        crate::stack::set_clock(now_us);
        // SAFETY: each frame lives through its call.
        unsafe {
            lwip_difftest_set_time((now_us / 1000) as u32);
            while let Some(frame) = self.rx.pop_front() {
                lwip_difftest_input(frame.as_ptr(), frame.len());
            }
            lwip_difftest_timers();
        }
        Self::drain(out);
    }

    fn poll_at(&mut self, _now_us: i64) -> Option<i64> {
        // SAFETY: no arguments.
        let next = unsafe { lwip_difftest_next_ms() };
        (next >= 0).then_some(next * 1000)
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        // SAFETY: plain values.
        let index = unsafe {
            lwip_difftest_tcp_socket(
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
        // SAFETY: plain values.
        refusal(unsafe { lwip_difftest_tcp_listen(socket(index), port) })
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
            lwip_difftest_tcp_connect(socket(index), v6, addr.as_ptr(), remote.port(), local_port)
        })
    }

    fn tcp_send(&mut self, index: usize, data: &[u8]) -> usize {
        // SAFETY: `data` lives through the call; the shim reads `len` octets.
        unsafe { lwip_difftest_tcp_send(socket(index), data.as_ptr(), data.len()) }
    }

    fn tcp_recv(&mut self, index: usize, buffer: &mut [u8]) -> Received {
        // SAFETY: the shim writes at most `len` octets into `buffer`.
        match unsafe { lwip_difftest_tcp_recv(socket(index), buffer.as_mut_ptr(), buffer.len()) } {
            0 => Received::Nothing,
            -1 => Received::Finished,
            n if n > 0 => Received::Data(n as usize),
            _ => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, index: usize) {
        // SAFETY: plain values.
        unsafe { lwip_difftest_tcp_close(socket(index)) }
    }

    fn tcp_abort(&mut self, index: usize) {
        // SAFETY: plain values.
        unsafe { lwip_difftest_tcp_abort(socket(index)) }
    }

    fn tcp_state(&self, index: usize) -> TcpState {
        // SAFETY: plain values.
        match unsafe { lwip_difftest_tcp_state(socket(index)) } {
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
        // SAFETY: plain values.
        unsafe { lwip_difftest_tcp_send_queue(socket(index)) }
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        // SAFETY: plain values.
        let index = unsafe { lwip_difftest_udp_socket(port) };
        assert!(index >= 0, "lwIP: out of sockets");
        index as usize
    }

    fn udp_send(&mut self, index: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let (v6, addr) = octets(to.ip());
        // SAFETY: `data` and the 16-octet `addr` live through the call.
        refusal(unsafe {
            lwip_difftest_udp_send(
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
            let len = lwip_difftest_udp_peek(socket(index));
            if len < 0 {
                return None;
            }
            let mut data = vec![0u8; len as usize];
            let (mut v6, mut addr, mut port) = (0i32, [0u8; 16], 0u16);
            lwip_difftest_udp_pop(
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
        // SAFETY: no arguments.
        let index = unsafe { lwip_difftest_dhcp_socket() };
        assert!(index >= 0, "lwIP: out of sockets");
        index as usize
    }

    fn dhcp_lease(&mut self, _index: usize) -> Option<Lease> {
        let (mut addr, mut prefix, mut router, mut dns) = ([0u8; 4], 0u8, [0u8; 4], [0u8; 16]);
        // SAFETY: 4, 1, 4 and 4 * 4 octets, as the shim writes for max = 4.
        let n = unsafe {
            lwip_difftest_dhcp_lease(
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
        let index =
            unsafe { lwip_difftest_dns_socket(bytes.as_ptr(), v6.as_ptr(), servers.len() as i32) };
        assert!(index >= 0, "lwIP: out of sockets");
        index as usize
    }

    fn dns_query(&mut self, _index: usize, name: &str, v6: bool) -> Result<usize, String> {
        let name = CString::new(name).map_err(|e| e.to_string())?;
        // SAFETY: a NUL-terminated name alive through the call (lwIP copies it).
        let query = unsafe { lwip_difftest_dns_query(name.as_ptr(), i32::from(v6)) };
        if query < 0 {
            return Err(format!("lwIP err_t {query}"));
        }
        Ok(query as usize)
    }

    fn dns_answer(&mut self, _index: usize, query: usize) -> Answer {
        let (mut v6, mut addr) = (0i32, [0u8; 16]);
        // SAFETY: 16 octets for the address.
        match unsafe { lwip_difftest_dns_answer(query as i32, &raw mut v6, addr.as_mut_ptr()) } {
            0 => Answer::Pending,
            1 => Answer::Addresses(vec![address(v6, &addr)]),
            _ => Answer::Failed,
        }
    }
}
