//! What the tests share: devices made of C callbacks, and networks on
//! memory the test owns.

use std::collections::VecDeque;
use std::ffi::c_void;
use std::ops::{Deref, DerefMut};
use std::ptr;

use fictionet_c::types::{
    Allocator, Capacity, Cidr, Config, Device, Endpoint, FAMILY_IPV4, FAMILY_NONE, Ip, Limits,
    MEDIUM_IP, TcpBuffers, TcpGroup, UdpBuffers, UdpGroup,
};
use fictionet_c::*;

/// `FNET_OK`.
pub const OK: i32 = 0;

/// The code of `c`, as C reads it.
pub const fn c(code: Code) -> i32 {
    code as i32
}

/// A value that C callbacks reach by a pointer while the test holds it.
///
/// A `Box` says that nothing else has a pointer to its value, so moving one
/// ends the pointers taken before. This makes no such promise.
pub struct Shared<T>(*mut T);

impl<T> Shared<T> {
    pub fn new(value: T) -> Self {
        Self(Box::into_raw(Box::new(value)))
    }

    /// The pointer for C, valid as long as this lives.
    pub const fn raw(&self) -> *mut T {
        self.0
    }
}

impl<T> Deref for Shared<T> {
    type Target = T;

    fn deref(&self) -> &T {
        // SAFETY: the value lives, and no callback runs while a test reads it.
        unsafe { &*self.0 }
    }
}

impl<T> DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: the value lives, and no callback runs while a test uses it.
        unsafe { &mut *self.0 }
    }
}

impl<T> Drop for Shared<T> {
    fn drop(&mut self) {
        // SAFETY: the pointer is from `Box::into_raw`, and nothing uses it
        // after this.
        drop(unsafe { Box::from_raw(self.0) });
    }
}

/// Frames waiting at one end of a link.
#[derive(Default)]
pub struct Queue {
    pub frames: VecDeque<Vec<u8>>,
}

/// One end of a link: frames arrive in `rx`, frames sent go to `tx` (the
/// same queue for a loopback). A test may set `net` and `reenter` to have
/// each callback call back into the network.
pub struct Wire {
    pub rx: *mut Queue,
    pub tx: *mut Queue,
    /// The device's MTU.
    pub mtu: usize,
    out: Vec<u8>,
    current: Vec<u8>,
    pub net: *mut Net,
    pub reenter: bool,
    pub reentered: Vec<i32>,
}

impl Wire {
    /// An end receiving from `rx` and sending to `tx`.
    pub const fn new(rx: *mut Queue, tx: *mut Queue) -> Self {
        Self {
            rx,
            tx,
            mtu: 1500,
            out: Vec::new(),
            current: Vec::new(),
            net: ptr::null_mut(),
            reenter: false,
            reentered: Vec::new(),
        }
    }

    /// Calls back into the network, if asked, and keeps what it gave.
    unsafe fn call_back(&mut self) {
        if self.reenter {
            let mut delay = 0;
            // SAFETY: `net` is the live network this wire is under.
            let r = unsafe { fnet_poll_delay(self.net, 0, &raw mut delay) };
            self.reentered.push(r);
        }
    }
}

impl Shared<Wire> {
    /// The device of this wire.
    pub fn device(&self) -> Device {
        Device {
            user: self.raw().cast(),
            medium: MEDIUM_IP,
            loopback: u8::from(self.rx == self.tx),
            mtu: self.mtu,
            receive: Some(receive),
            release: Some(release),
            transmit: Some(transmit),
            send: Some(send),
        }
    }
}

unsafe extern "C" fn receive(user: *mut c_void, _: u64, len: *mut usize) -> *const u8 {
    // SAFETY: `user` is the wire `device` was made from, alive for the test.
    let w = unsafe { &mut *user.cast::<Wire>() };
    // SAFETY: as above.
    unsafe { w.call_back() };
    // SAFETY: the queue outlives the wire.
    match unsafe { (*w.rx).frames.pop_front() } {
        Some(f) => {
            w.current = f;
            // SAFETY: the network passes a place for the length.
            unsafe { len.write(w.current.len()) };
            w.current.as_ptr()
        }
        None => ptr::null(),
    }
}

unsafe extern "C" fn release(user: *mut c_void) {
    // SAFETY: `user` is the wire.
    let w = unsafe { &mut *user.cast::<Wire>() };
    w.current.clear();
}

unsafe extern "C" fn transmit(user: *mut c_void, _: u64, len: usize) -> *mut u8 {
    // SAFETY: `user` is the wire.
    let w = unsafe { &mut *user.cast::<Wire>() };
    // SAFETY: as above.
    unsafe { w.call_back() };
    w.out = vec![0; len];
    w.out.as_mut_ptr()
}

unsafe extern "C" fn send(user: *mut c_void) {
    // SAFETY: `user` is the wire.
    let w = unsafe { &mut *user.cast::<Wire>() };
    let frame = std::mem::take(&mut w.out);
    // SAFETY: the queue outlives the wire.
    unsafe { (*w.tx).frames.push_back(frame) };
}

/// A wire that is a loopback, and its queue.
pub fn loopback() -> (Shared<Wire>, Shared<Queue>) {
    let q = Shared::new(Queue::default());
    (Shared::new(Wire::new(q.raw(), q.raw())), q)
}

/// Settings with fixed sources: real programs draw them from randomness.
pub const fn config(seed: u8) -> Config {
    Config {
        tcp_sequence_numbers: [seed; 32],
        tcp_ports: [seed ^ 1; 32],
        udp_ports: [seed ^ 2; 32],
        neighbor_times: [seed ^ 3; 32],
        duplicate_address_nonces: [seed ^ 4; 32],
        ipv4_identifications: [seed ^ 5; 32],
        cookie_key: [0; 32],
        mac: [2, 0, 0, 0, 0, seed],
        has_cookie_key: 0,
    }
}

/// A few small TCP sockets.
pub const TCP: TcpGroup = TcpGroup {
    count: 4,
    buffers: TcpBuffers {
        receive_bytes: 2048,
        send_bytes: 2048,
    },
};

/// A few small UDP sockets.
pub const UDP: UdpGroup = UdpGroup {
    count: 2,
    buffers: UdpBuffers {
        datagrams: 4,
        bytes: 2048,
    },
};

/// Limits for a few sockets of each kind.
pub const fn limits() -> Limits {
    groups(&[TCP], &[UDP])
}

/// Limits for the sockets of these groups.
pub const fn groups(tcp: &'static [TcpGroup], udp: &'static [UdpGroup]) -> Limits {
    Limits {
        tcp: tcp.as_ptr(),
        tcp_len: tcp.len(),
        udp: udp.as_ptr(),
        udp_len: udp.len(),
        tcp_resets: 0,
        neighbors: 0,
        packet_bytes: 0,
        icmp_messages: 0,
    }
}

/// Places for as many sockets as [`limits`] has.
pub const fn capacity() -> Capacity {
    Capacity {
        tcp_sockets: TCP.count,
        udp_sockets: UDP.count,
        tcp_resets: 0,
        neighbors: 0,
        packet_bytes: 0,
        icmp_messages: 0,
    }
}

/// The IPv4 address `a.b.c.d`.
pub const fn ipv4(a: u8, b: u8, c: u8, d: u8) -> Ip {
    let mut bytes = [0; 16];
    bytes[0] = a;
    bytes[1] = b;
    bytes[2] = c;
    bytes[3] = d;
    Ip {
        family: FAMILY_IPV4,
        bytes,
    }
}

/// `addr:port`.
pub const fn endpoint(addr: Ip, port: u16) -> Endpoint {
    Endpoint { addr, port }
}

/// Every address, port `port`.
pub const fn any(port: u16) -> Endpoint {
    Endpoint {
        addr: Ip {
            family: FAMILY_NONE,
            bytes: [0; 16],
        },
        port,
    }
}

/// A network on memory of its own, with its device's wire.
pub struct Host {
    pub net: *mut Net,
    pub wire: Shared<Wire>,
    pub device: Device,
    /// The memory of a network that `fnet_new` made.
    _memory: Vec<u8>,
}

impl Host {
    /// A network at 10.0.0.`host` on `wire`, with `limits`.
    pub fn new(wire: Shared<Wire>, host: u8, limits: &Limits) -> Self {
        let mut size = 0;
        // SAFETY: both pointers are valid.
        assert_eq!(unsafe { fnet_layout(limits, &raw mut size) }, OK);
        let mut memory = vec![0u8; size];
        let first = memory.as_mut_ptr();
        // SAFETY: the memory is `size` octets and outlives the network.
        Self::made(wire, host, memory, |config, device, net| unsafe {
            fnet_new(first, size, config, limits, device, 0, net)
        })
        .expect("a network")
    }

    /// The same network on memory from the functions of `allocator`, or why
    /// there is none.
    pub fn create(
        wire: Shared<Wire>,
        host: u8,
        capacity: *const Capacity,
        allocator: &Allocator,
    ) -> Result<Self, i32> {
        // SAFETY: the test's allocator keeps its contract and outlives the
        // network.
        Self::made(wire, host, Vec::new(), |config, device, net| unsafe {
            fnet_create(allocator, config, capacity, device, 0, net)
        })
    }

    /// The network `make` gives, with its address set.
    fn made(
        mut wire: Shared<Wire>,
        host: u8,
        memory: Vec<u8>,
        make: impl FnOnce(&Config, &Device, *mut *mut Net) -> i32,
    ) -> Result<Self, i32> {
        let device = wire.device();
        let mut net = ptr::null_mut();
        let code = make(&config(host), &device, &raw mut net);
        if code != OK {
            assert!(net.is_null());
            return Err(code);
        }
        wire.net = net;
        let cidr = Cidr {
            addr: ipv4(10, 0, 0, host),
            prefix_len: 24,
        };
        // SAFETY: `net` is live, the address valid.
        assert_eq!(unsafe { fnet_set_addresses(net, &raw const cidr, 1) }, OK);
        Ok(Self {
            net,
            wire,
            device,
            _memory: memory,
        })
    }

    /// A host on a loopback of its own.
    pub fn looped(host: u8, limits: &Limits) -> (Self, Shared<Queue>) {
        let (wire, q) = loopback();
        (Self::new(wire, host, limits), q)
    }

    /// Polls at `ms` milliseconds.
    pub fn poll(&mut self, ms: u64) -> i32 {
        // SAFETY: the network and the device are live.
        unsafe { fnet_poll(self.net, &raw const self.device, ms * 1000, ptr::null_mut()) }
    }
}

impl Drop for Host {
    fn drop(&mut self) {
        // SAFETY: the network is live or already destroyed (null).
        if !self.net.is_null() {
            let _ = unsafe { fnet_destroy(&raw mut self.net) };
        }
    }
}

/// Two hosts, 10.0.0.1 and 10.0.0.2, joined by a link.
pub fn pair(limits: &Limits) -> (Host, Host, Shared<Queue>, Shared<Queue>) {
    let (ab, ba) = (Shared::new(Queue::default()), Shared::new(Queue::default()));
    let a = Host::new(Shared::new(Wire::new(ba.raw(), ab.raw())), 1, limits);
    let b = Host::new(Shared::new(Wire::new(ab.raw(), ba.raw())), 2, limits);
    (a, b, ab, ba)
}
