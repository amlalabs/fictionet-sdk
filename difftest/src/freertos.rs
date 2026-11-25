//! `FreeRTOS-Plus-TCP` 4.4.2, on the `FreeRTOS` kernel 11.1.0, as a [`Stack`]:
//! the C shim in `freertos/shim.c` behind its one entry point, frames handed
//! over in memory.
//!
//! The kernel and the stack keep their state in the globals of a shared
//! library `build.rs` makes, so each [`Host`] loads the library afresh and
//! unloads it at its end: one `FreeRTOS` host exists at a time in the process
//! (a [`Host`] holds [`LOCK`] for its life), and runs with `FreeRTOS` on both
//! ends cannot be made.
//!
//! What `FreeRTOS-Plus-TCP` fixes at build time for every connection
//! (`freertos/FreeRTOSIPConfig.h`) is not the socket's: it has no Nagle
//! setting, no timestamps, no setting for delayed ACKs, no congestion
//! controller to choose, keep-alive only for every socket at once (off
//! here), no user timeout and no per-socket hop limit. The buffers are set
//! per socket. It has no ABORT: [`Stack::tcp_abort`] closes the socket,
//! which frees it without a RST. The DHCP and DNS clients are not built: the
//! in-process suite does not use them, and asking for them is refused.

#![allow(
    unsafe_code,
    reason = "loads the FreeRTOS library and calls into it: each call passes buffers that live for the call and lengths that match them"
)]

use std::cell::Cell;
use std::collections::VecDeque;
use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::sync::{Mutex, MutexGuard};

use crate::stack::{Answer, HostConfig, Lease, Received, Stack, TcpOptions, TcpState};

unsafe extern "C" {
    fn dlopen(file: *const c_char, mode: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn dlerror() -> *const c_char;
}

const RTLD_NOW: c_int = 2;
const RTLD_NOLOAD: c_int = 4;

/// The shared library `build.rs` made.
const LIBRARY: &str = env!("FREERTOS_DIFFTEST_LIBRARY");

/// `enum ft_operation` (`freertos/adapter.h`).
#[derive(Debug, Clone, Copy)]
#[repr(C)]
enum Operation {
    Init,
    Poll,
    Input,
    FrameLen,
    FramePop,
    Next,
    TcpSocket,
    Listen,
    Connect,
    Send,
    Recv,
    Close,
    Abort,
    State,
    SendQueue,
    UdpSocket,
    UdpSend,
    UdpRecv,
}

/// `struct ft_config`.
#[repr(C)]
struct Config {
    mac: [u8; 6],
    ipv4: [u8; 4],
    router4: [u8; 4],
    ipv6: [u8; 16],
    prefix4: u8,
    prefix6: u8,
    has4: u8,
    has6: u8,
    has_router4: u8,
    mtu: u16,
    seed: u64,
}

/// `struct ft_call`.
#[repr(C)]
struct Call {
    operation: Operation,
    socket: u32,
    data: *mut u8,
    len: usize,
    receive_bytes: usize,
    send_bytes: usize,
    now_us: i64,
    address: [u8; 16],
    port: u16,
    local_port: u16,
    ipv6: c_int,
    result: i64,
}

impl Call {
    const fn new(operation: Operation) -> Self {
        Self {
            operation,
            socket: 0,
            data: std::ptr::null_mut(),
            len: 0,
            receive_bytes: 0,
            send_bytes: 0,
            now_us: 0,
            address: [0; 16],
            port: 0,
            local_port: 0,
            ipv6: 0,
            result: -1,
        }
    }

    const fn on(operation: Operation, socket: usize) -> Self {
        let mut call = Self::new(operation);
        call.socket = socket as u32;
        call
    }

    fn to(mut self, remote: SocketAddr) -> Self {
        match remote.ip() {
            IpAddr::V4(a) => self.address[..4].copy_from_slice(&a.octets()),
            IpAddr::V6(a) => {
                self.address = a.octets();
                self.ipv6 = 1;
            }
        }
        self.port = remote.port();
        self
    }

    fn sender(&self) -> SocketAddr {
        let ip = if self.ipv6 == 0 {
            let [a, b, c, d, ..] = self.address;
            IpAddr::V4(Ipv4Addr::new(a, b, c, d))
        } else {
            IpAddr::V6(Ipv6Addr::from(self.address))
        };
        SocketAddr::new(ip, self.port)
    }
}

type Entry = unsafe extern "C" fn(*mut Call) -> c_int;
type Error = unsafe extern "C" fn() -> *const c_char;

/// The library, loaded for one host.
struct Library {
    handle: *mut c_void,
    entry: Entry,
    error: Error,
}

fn loader_error() -> String {
    // SAFETY: dlerror gives null or a NUL-terminated message.
    let text = unsafe { dlerror() };
    if text.is_null() {
        String::from("unknown")
    } else {
        // SAFETY: non-null, NUL-terminated, alive until the next dl call.
        unsafe { CStr::from_ptr(text) }
            .to_string_lossy()
            .into_owned()
    }
}

impl Library {
    fn load() -> Self {
        let path = CString::new(LIBRARY).expect("the library path has no NUL");
        // SAFETY: a NUL-terminated path. RTLD_NOLOAD only asks whether the
        // library is loaded: it must not be, or its globals would carry the
        // last host's state.
        let stale = unsafe { dlopen(path.as_ptr(), RTLD_NOW | RTLD_NOLOAD) };
        assert!(
            stale.is_null(),
            "{LIBRARY} is still loaded from the last host"
        );
        // SAFETY: as above; the library's initialisers are the C library's.
        let handle = unsafe { dlopen(path.as_ptr(), RTLD_NOW) };
        assert!(!handle.is_null(), "loading {LIBRARY}: {}", loader_error());
        let symbol = |name: &CStr| {
            // SAFETY: a live handle and a NUL-terminated name.
            let found = unsafe { dlsym(handle, name.as_ptr()) };
            assert!(!found.is_null(), "{LIBRARY} has no {name:?}");
            found
        };
        // SAFETY: the shim defines both with these signatures (adapter.h).
        unsafe {
            Self {
                entry: std::mem::transmute::<*mut c_void, Entry>(symbol(c"ft_entry")),
                error: std::mem::transmute::<*mut c_void, Error>(symbol(c"ft_error")),
                handle,
            }
        }
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        // SAFETY: the handle dlopen gave; nothing from the library is used
        // after this.
        unsafe { dlclose(self.handle) };
    }
}

/// Held by the one `FreeRTOS` host alive.
static LOCK: Mutex<()> = Mutex::new(());

const NAME: &str = "freertos";

/// A `FreeRTOS` host and the frames given to it but not yet run.
pub struct Host {
    library: Library,
    rx: VecDeque<Vec<u8>>,
    /// Once a `FreeRTOS` assertion fails, the host does nothing more.
    failed: Cell<bool>,
    _one: MutexGuard<'static, ()>,
}

impl Host {
    /// `FreeRTOS` on `config`, started at time 0; waits for any other
    /// `FreeRTOS` host in the process to end.
    ///
    /// # Panics
    ///
    /// When the library cannot be loaded or the host cannot start on
    /// `config`.
    #[must_use]
    pub fn new(config: &HostConfig) -> Self {
        let one = LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut c = Config {
            mac: config.mac,
            ipv4: [0; 4],
            router4: [0; 4],
            ipv6: [0; 16],
            prefix4: 0,
            prefix6: 0,
            has4: 0,
            has6: 0,
            has_router4: 0,
            mtu: config.mtu as u16,
            seed: config.seed,
        };
        for (ip, prefix) in &config.addresses {
            match ip {
                IpAddr::V4(a) if c.has4 == 0 => {
                    c.ipv4 = a.octets();
                    c.prefix4 = *prefix;
                    c.has4 = 1;
                }
                IpAddr::V6(a) if c.has6 == 0 => {
                    c.ipv6 = a.octets();
                    c.prefix6 = *prefix;
                    c.has6 = 1;
                }
                _ => {}
            }
        }
        if let Some(IpAddr::V4(a)) = config.router4 {
            c.router4 = a.octets();
            c.has_router4 = 1;
        }
        let host = Self {
            library: Library::load(),
            rx: VecDeque::new(),
            failed: Cell::new(false),
            _one: one,
        };
        let mut call = Call::new(Operation::Init);
        call.data = (&raw mut c).cast();
        assert!(
            host.run(&mut call).is_some(),
            "FreeRTOS did not start: {}",
            host.error()
        );
        host
    }

    fn error(&self) -> String {
        // SAFETY: the shim's error text is NUL-terminated and lives in the
        // loaded library.
        unsafe { CStr::from_ptr((self.library.error)()) }
            .to_string_lossy()
            .into_owned()
    }

    /// Runs `call`; its result, or `None` once the host has failed.
    fn run(&self, call: &mut Call) -> Option<i64> {
        if self.failed.get() {
            return None;
        }
        // SAFETY: `call` and every buffer it points to live through the
        // call, with lengths that match them.
        if unsafe { (self.library.entry)(call) } == 0 {
            return Some(call.result);
        }
        self.failed.set(true);
        eprintln!("freertos host failed: {}", self.error());
        None
    }

    fn drain(&self, out: &mut Vec<Vec<u8>>) {
        while let Some(len) = self
            .run(&mut Call::new(Operation::FrameLen))
            .filter(|n| *n >= 0)
        {
            let mut frame = vec![0u8; len as usize];
            let mut call = Call::new(Operation::FramePop);
            call.data = frame.as_mut_ptr();
            call.len = frame.len();
            if self.run(&mut call).is_none() {
                return;
            }
            out.push(frame);
        }
    }

    fn refusal(&self, call: &mut Call) -> Result<(), String> {
        match self.run(call) {
            Some(0) => Ok(()),
            Some(err) => Err(format!("FreeRTOS errno {}", -err)),
            None => Err(self.error()),
        }
    }

    fn index(&self, call: &mut Call) -> usize {
        let index = self.run(call).unwrap_or(0);
        assert!(index >= 0, "FreeRTOS: out of sockets");
        index as usize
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
        let mut call = Call::new(Operation::Poll);
        call.now_us = now_us;
        self.run(&mut call);
        while let Some(mut frame) = self.rx.pop_front() {
            let mut call = Call::new(Operation::Input);
            call.data = frame.as_mut_ptr();
            call.len = frame.len();
            if self.run(&mut call) == Some(-1) {
                // A frame the link delivered that the host never saw.
                eprintln!(
                    "freertos host dropped a frame: no network buffer, or the IP task's queue is full"
                );
            }
        }
        self.drain(out);
    }

    fn poll_at(&mut self, _now_us: i64) -> Option<i64> {
        self.run(&mut Call::new(Operation::Next))
            .filter(|t| *t >= 0)
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        let mut call = Call::new(Operation::TcpSocket);
        call.receive_bytes = options.rx_bytes;
        call.send_bytes = options.tx_bytes;
        self.index(&mut call)
    }

    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        let mut call = Call::on(Operation::Listen, socket);
        call.port = port;
        self.refusal(&mut call)
    }

    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        let mut call = Call::on(Operation::Connect, socket).to(remote);
        call.local_port = local_port;
        self.refusal(&mut call)
    }

    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        let mut call = Call::on(Operation::Send, socket);
        // The shim only reads it.
        call.data = data.as_ptr().cast_mut();
        call.len = data.len();
        self.run(&mut call).map_or(0, |n| n as usize)
    }

    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        let mut call = Call::on(Operation::Recv, socket);
        call.data = buffer.as_mut_ptr();
        call.len = buffer.len();
        match self.run(&mut call) {
            Some(0) => Received::Nothing,
            Some(-1) => Received::Finished,
            Some(n) if n > 0 => Received::Data(n as usize),
            _ => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, socket: usize) {
        self.run(&mut Call::on(Operation::Close, socket));
    }

    fn tcp_abort(&mut self, socket: usize) {
        self.run(&mut Call::on(Operation::Abort, socket));
    }

    fn tcp_state(&self, socket: usize) -> TcpState {
        match self.run(&mut Call::on(Operation::State, socket)) {
            Some(1) => TcpState::Listen,
            Some(2) => TcpState::SynSent,
            Some(3) => TcpState::SynReceived,
            Some(4) => TcpState::Established,
            Some(5) => TcpState::FinWait1,
            Some(6) => TcpState::FinWait2,
            Some(7) => TcpState::CloseWait,
            Some(8) => TcpState::Closing,
            Some(9) => TcpState::LastAck,
            Some(10) => TcpState::TimeWait,
            _ => TcpState::Closed,
        }
    }

    fn tcp_send_queue(&self, socket: usize) -> usize {
        self.run(&mut Call::on(Operation::SendQueue, socket))
            .map_or(0, |n| n as usize)
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        let mut call = Call::new(Operation::UdpSocket);
        call.port = port;
        self.index(&mut call)
    }

    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let mut call = Call::on(Operation::UdpSend, socket).to(to);
        // The shim only reads it.
        call.data = data.as_ptr().cast_mut();
        call.len = data.len();
        self.refusal(&mut call)
    }

    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        let mut data = vec![0u8; 65536];
        let mut call = Call::on(Operation::UdpRecv, socket);
        call.data = data.as_mut_ptr();
        call.len = data.len();
        let len = self.run(&mut call).filter(|n| *n >= 0)?;
        data.truncate(len as usize);
        Some((data, call.sender()))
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
        Err("FreeRTOS-Plus-TCP is built here without its DNS client".into())
    }

    fn dns_answer(&mut self, _socket: usize, _query: usize) -> Answer {
        Answer::Failed
    }
}
