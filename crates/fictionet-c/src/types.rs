//! The structs and handles of `fictionet.h`, laid out as C lays them out.
//! Each is the header's type of the same name: `Ip` is `fnet_ip_t`,
//! `TcpStream` is `fnet_tcp_stream_t`.

use core::ffi::c_void;

/// `fnet_ip_t.family`: no address (any address, or none).
pub const FAMILY_NONE: u8 = 0;
/// `fnet_ip_t.family`: IPv4, in the first four octets.
pub const FAMILY_IPV4: u8 = 4;
/// `fnet_ip_t.family`: IPv6, all sixteen octets.
pub const FAMILY_IPV6: u8 = 6;

/// `fnet_device_t.medium`: IP packets with no link header (a TUN device).
pub const MEDIUM_IP: u8 = 0;
/// `fnet_device_t.medium`: Ethernet frames.
pub const MEDIUM_ETHERNET: u8 = 1;

/// `fnet_ip_t`: an IP address, its octets in network order; unused
/// octets are zero.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ip {
    /// [`FAMILY_NONE`], [`FAMILY_IPV4`] or [`FAMILY_IPV6`].
    pub family: u8,
    /// The address's octets.
    pub bytes: [u8; 16],
}

/// `fnet_endpoint_t`: an address and a port. To listen or bind, a family
/// of `FAMILY_NONE` is every address of the interface.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Endpoint {
    /// The address.
    pub addr: Ip,
    /// The port, in host order.
    pub port: u16,
}

/// `fnet_cidr_t`: an address of the interface and its prefix length.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cidr {
    /// The address.
    pub addr: Ip,
    /// The prefix length.
    pub prefix_len: u8,
}

/// `fnet_config_t`: a network's secret entropy sources and its
/// hardware address. Draw each source from the platform's secure
/// randomness, separately, and new ones for every network and every start.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// The key of TCP's initial sequence numbers (RFC 6528).
    pub tcp_sequence_numbers: [u8; 32],
    /// The source of TCP's ephemeral ports (RFC 6056).
    pub tcp_ports: [u8; 32],
    /// The source of UDP's ephemeral ports (RFC 6056).
    pub udp_ports: [u8; 32],
    /// Neighbor discovery's source (RFC 4861).
    pub neighbor_times: [u8; 32],
    /// Duplicate address detection's source (RFC 7527).
    pub duplicate_address_nonces: [u8; 32],
    /// The key of the Identifications of IPv4 and IPv6 (RFC 6864, RFC 7739).
    pub ipv4_identifications: [u8; 32],
    /// The SYN cookie key, read when `has_cookie_key`.
    pub cookie_key: [u8; 32],
    /// The Ethernet address, read when the device's medium is Ethernet.
    pub mac: [u8; 6],
    /// 1: SYN cookies on, with `cookie_key`.
    pub has_cookie_key: u8,
}

/// `fnet_tcp_buffers_t`: the sizes of a TCP socket's buffers.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TcpBuffers {
    /// Octets received that wait to be read.
    pub receive_bytes: usize,
    /// Octets that wait to be sent or acknowledged.
    pub send_bytes: usize,
}

/// `fnet_udp_buffers_t`: the sizes of each of a UDP socket's two queues.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UdpBuffers {
    /// Datagrams it holds.
    pub datagrams: usize,
    /// Octets it holds.
    pub bytes: usize,
}

/// `fnet_capacity_t`: how many sockets a network of `fnet_create` has places
/// for from the start, and the sizes of the tables that do not grow.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Capacity {
    /// Places for TCP sockets.
    pub tcp_sockets: usize,
    /// Places for UDP sockets.
    pub udp_sockets: usize,
    /// Clients that can be refused between two polls, 0 for the default.
    pub tcp_resets: usize,
    /// Neighbors of each family the network knows at once, 0 for the
    /// default.
    pub neighbors: usize,
    /// Octets of the largest IP packet the network sends, 0 for the default.
    pub packet_bytes: usize,
    /// ICMP messages the network keeps until they can be sent, 0 for the
    /// default.
    pub icmp_messages: usize,
}

/// `fnet_tcp_group_t`: `count` TCP sockets of one size.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TcpGroup {
    /// How many.
    pub count: usize,
    /// The buffers of each.
    pub buffers: TcpBuffers,
}

/// `fnet_udp_group_t`: `count` UDP sockets of one size.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UdpGroup {
    /// How many.
    pub count: usize,
    /// The queues of each.
    pub buffers: UdpBuffers,
}

/// `fnet_limits_t`: how many sockets of each size a network of `fnet_new`
/// has.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The groups of TCP sockets.
    pub tcp: *const TcpGroup,
    /// How many groups there are.
    pub tcp_len: usize,
    /// The groups of UDP sockets.
    pub udp: *const UdpGroup,
    /// How many groups there are.
    pub udp_len: usize,
    /// As [`Capacity::tcp_resets`].
    pub tcp_resets: usize,
    /// As [`Capacity::neighbors`].
    pub neighbors: usize,
    /// As [`Capacity::packet_bytes`].
    pub packet_bytes: usize,
    /// As [`Capacity::icmp_messages`].
    pub icmp_messages: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            tcp: core::ptr::null(),
            tcp_len: 0,
            udp: core::ptr::null(),
            udp_len: 0,
            tcp_resets: 0,
            neighbors: 0,
            packet_bytes: 0,
            icmp_messages: 0,
        }
    }
}

/// The receive callback: the oldest received frame and its length, or
/// null for none.
pub type ReceiveFn =
    unsafe extern "C" fn(user: *mut c_void, now_us: u64, len: *mut usize) -> *const u8;
/// The release and send callbacks.
pub type DoneFn = unsafe extern "C" fn(user: *mut c_void);
/// The transmit callback: `len` octets to fill, or null when the device
/// cannot take a frame now.
pub type TransmitFn = unsafe extern "C" fn(user: *mut c_void, now_us: u64, len: usize) -> *mut u8;

/// `fnet_allocator_t`: where a network made by `fnet_create` takes its
/// memory from.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Allocator {
    /// The program's own; each function gets it back.
    pub user: *mut c_void,
    /// `alloc(user, size, align)`: a block, or null to refuse.
    pub alloc: Option<unsafe extern "C" fn(*mut c_void, usize, usize) -> *mut c_void>,
    /// `realloc(user, block, old_size, new_size, align)`: the block with its
    /// new size and its octets, or null to refuse, and then `block` stays.
    pub realloc:
        Option<unsafe extern "C" fn(*mut c_void, *mut c_void, usize, usize, usize) -> *mut c_void>,
    /// `free(user, block, size, align)`.
    pub free: Option<unsafe extern "C" fn(*mut c_void, *mut c_void, usize, usize)>,
}

/// `fnet_device_t`: the device under a network, as four callbacks the
/// network calls only inside `fnet_poll`, never stored past it.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Device {
    /// Passed to each callback.
    pub user: *mut c_void,
    /// [`MEDIUM_IP`] or [`MEDIUM_ETHERNET`].
    pub medium: u8,
    /// 1: the device carries this host's own frames back to it.
    pub loopback: u8,
    /// The largest frame, link header included.
    pub mtu: usize,
    /// The oldest received frame, valid until `release`.
    pub receive: Option<ReceiveFn>,
    /// Frees the frame `receive` gave.
    pub release: Option<DoneFn>,
    /// Storage for a frame to send.
    pub transmit: Option<TransmitFn>,
    /// Sends the frame `transmit` gave.
    pub send: Option<DoneFn>,
}

/// `fnet_tcp_status_t`: a TCP connection as its user reads it, a copy.
/// Each flag is 0 or 1; an absent end has family `FAMILY_NONE`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TcpStatus {
    /// The state, one of `FNET_CLOSED` to `FNET_TIME_WAIT`.
    pub state: u8,
    /// Neither CLOSED nor TIME-WAIT.
    pub is_open: u8,
    /// In LISTEN.
    pub is_listening: u8,
    /// Neither CLOSED, LISTEN nor TIME-WAIT.
    pub is_active: u8,
    /// The connection may queue octets to send: the handshake is done.
    pub may_send: u8,
    /// The connection may receive octets, or holds some unread.
    pub may_recv: u8,
    /// It may queue octets and the send buffer has room.
    pub can_send: u8,
    /// Octets are ready to read.
    pub can_recv: u8,
    /// Octets of the receive buffer.
    pub recv_capacity: usize,
    /// Octets of the send buffer.
    pub send_capacity: usize,
    /// Octets ready to read.
    pub recv_queue: usize,
    /// Octets sent and not acknowledged, or not yet sent.
    pub send_queue: usize,
    /// The local end, once it has one.
    pub local: Endpoint,
    /// The remote end, once it has one.
    pub remote: Endpoint,
    /// What the socket listens on, or listened on for this connection.
    pub listen: Endpoint,
}

/// `fnet_tcp_options_t`: a TCP socket's settings. A time below zero is
/// none.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TcpOptions {
    /// The user timeout (RFC 9293 section 3.9.1.1), in microseconds.
    pub timeout_us: i64,
    /// The keep-alive interval, in microseconds.
    pub keep_alive_us: i64,
    /// The delayed-ACK time, at most 200 ms, in microseconds.
    pub ack_delay_us: i64,
    /// 1: Nagle's algorithm on.
    pub nagle: u8,
    /// The hop limit; 0 for the interface's.
    pub hop_limit: u8,
    /// The Diffserv / TOS field.
    pub tos: u8,
    /// `FNET_RENO` or `FNET_CUBIC`.
    pub congestion: u8,
    /// 1: TCP timestamps (RFC 7323) from the next SYN.
    pub timestamps: u8,
}

/// `fnet_udp_options_t.df_mode`: routers may not cut a datagram, and the
/// network learns the size that fits.
pub const DF_WANT: u8 = 0;
/// `fnet_udp_options_t.df_mode`: routers may cut a datagram.
pub const DF_DONT: u8 = 1;
/// `fnet_udp_options_t.df_mode`: routers may never cut a datagram, and one
/// that is too long is refused.
pub const DF_DO: u8 = 2;

/// `fnet_udp_options_t`: a UDP socket's settings. All zero is the defaults.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpOptions {
    /// The hop limit; 0 for the interface's.
    pub hop_limit: u8,
    /// [`DF_WANT`], [`DF_DONT`] or [`DF_DO`].
    pub df_mode: u8,
    /// How many octets of `ip_options` there are, at most 40.
    pub ip_options_len: u8,
    /// The options in the IPv4 header of every datagram (RFC 791 section 3.1). With any, no
    /// datagram goes to an IPv6 address.
    pub ip_options: [u8; 40],
}

/// `fnet_udp_status_t`: a UDP socket as its user reads it, a copy.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UdpStatus {
    /// What it is bound to.
    pub endpoint: Endpoint,
    /// 1: it is bound.
    pub is_open: u8,
    /// 1: the send queue has room for another datagram's entry.
    pub can_send: u8,
    /// 1: a datagram waits to be read.
    pub can_recv: u8,
    /// Datagrams the receive queue holds.
    pub packet_recv_capacity: usize,
    /// Datagrams the send queue holds.
    pub packet_send_capacity: usize,
    /// Octets the receive queue holds.
    pub payload_recv_capacity: usize,
    /// Octets the send queue holds.
    pub payload_send_capacity: usize,
    /// Octets queued to send.
    pub send_queue: usize,
    /// Octets queued to read.
    pub recv_queue: usize,
}

/// `fnet_udp_error_t`: why a datagram did not arrive.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UdpError {
    /// `FNET_UDP_ERROR_NONE` to `FNET_UDP_ERROR_LOCAL_NETWORK`.
    pub kind: u8,
    /// With `FNET_UDP_ERROR_ICMP`: the ICMP type.
    pub icmp_type: u8,
    /// With `FNET_UDP_ERROR_ICMP`: the ICMP code.
    pub icmp_code: u8,
    /// With `FNET_UDP_ERROR_ICMP`: the four octets after the checksum.
    pub icmp_rest: [u8; 4],
    /// With `FNET_UDP_ERROR_TOO_LARGE`: the most octets that go, the 8 of
    /// the UDP header among them.
    pub most: u32,
}

/// A handle's two fields, for the record table.
pub(crate) trait Handle: Copy {
    /// The handle with these fields.
    fn new(index: u32, serial: u64) -> Self;
    /// Its fields: the record and its serial.
    fn fields(self) -> (u32, u64);
}

/// Declares a handle type: one per Rust handle type, all-zero when empty.
macro_rules! handle {
    ($($(#[$doc:meta])* $name:ident;)*) => {$(
        $(#[$doc])*
        ///
        /// All zero is no socket: a close clears the caller's copy to it.
        /// The fields are the binding's; a C program only copies them. It is
        /// a place in its own network's table: using it on another network is
        /// the program's mistake, and nothing checks for it.
        #[repr(C)]
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
        pub struct $name {
            /// The record in the network's table.
            pub index: u32,
            /// The record's serial when the handle was made; never zero.
            pub serial: u64,
        }

        impl Handle for $name {
            fn new(index: u32, serial: u64) -> Self {
                Self { index, serial }
            }

            fn fields(self) -> (u32, u64) {
                (self.index, self.serial)
            }
        }
    )*};
}

handle! {
    /// `fnet_tcp_listener_t`: a TCP listener, Rust's `TcpListener`.
    TcpListener;
    /// `fnet_tcp_stream_t`: a TCP connection, Rust's `TcpStream`.
    TcpStream;
    /// `fnet_udp_t`: a UDP socket, Rust's `UdpSocket`.
    UdpSocket;
    /// `fnet_bootstrap_t`: a UDP socket acquiring an IPv4 address, Rust's
    /// `BootstrapSocket`.
    BootstrapSocket;
}
