//! How a [`Net`] is made: [`Builder`], from [`Net::builder`].

use core::alloc::Allocator;
use core::mem::MaybeUninit;

use fictionet_block::{Borrowed, DEFAULT_ALLOCATOR, Region};
use fictionet_core::{
    CookieKey, DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, Time, UdpPortSource,
};
use fictionet_layer_ip::{Arenas as IpArenas, Memory as IpMemory};
use fictionet_layer_link::{Arenas as LinkArenas, Sources};
use fictionet_stack::sockets::{TcpBuffers, UdpBuffers};

use super::limits::Neighbors;
use super::{Layout, Limits, Net, Secrets};
use crate::address::HardwareAddress;
use crate::error::BuildError;
use crate::phy::Device;
use crate::{
    iface::{
        self, Config, DeviceRefused, Heap, HeapOf, InterfaceOf, NoHeap, SetKeys, SetMemory,
        check_device, owned_on, set_of,
    },
    memory::{DefaultAllocator, LinkMemory, OwnedIp, OwnedLink, OwnedTcp, OwnedUdp},
};

/// The network [`Builder::build`] makes. Its tables grow from the heap `G`.
type Owned<const ACQUIRE: bool, A, G = HeapOf<A>> =
    Net<OwnedTcp<A, G>, OwnedUdp<ACQUIRE, A, G>, OwnedLink<A>, OwnedIp<A, G>>;

/// A network to make, from [`Net::builder`] or [`Net::builder_in`].
///
/// Each method is an optional setting. The first kind of builder makes the network
/// on memory from an allocator ([`build`](Self::build)), the second in memory you
/// declare ([`build_in`](Self::build_in)).
///
/// Either needs up to 70,000 bytes of stack in a release build, so call it on a
/// thread that has them.
///
/// ```
/// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
/// use fictionet_net::Net;
/// use fictionet_net::phy::{Loopback, Medium};
/// use fictionet_core::Time;
/// use fictionet_net::address::HardwareAddress;
///
/// # fn main() -> Result<(), fictionet_net::Error> {
/// # let (secrets, cookie_secret) = (secrets()?, [7; 32]);
/// let mut device = Loopback::new(Medium::Ip);
/// let net = Net::builder(HardwareAddress::Ip, secrets)
///     .tcp_capacity(3)
///     .syn_cookies(cookie_secret)
///     .build(&mut device, Time::ZERO)?;
/// # Ok(())
/// # }
/// ```
///
/// # Type parameters
///
/// You never write them: the methods set them. `ACQUIRE` is set by
/// [`acquiring`](Self::acquiring). `M` is where the memory comes from: a [`Capacity`]
/// of an allocator, or [`Limits`].
#[must_use = "a builder makes nothing until build or build_in"]
#[derive(Debug)]
pub struct Builder<const ACQUIRE: bool = false, M = Capacity> {
    hardware: HardwareAddress,
    secrets: Secrets,
    cookie_key: Option<CookieKey>,
    receive_limit: usize,
    memory: M,
}

/// The memory of a network on an allocator: how many sockets it has places for from
/// the start, and the sizes of the tables that do not grow. The methods of the
/// [`Builder`] set it.
#[derive(Clone, Copy, Debug)]
pub struct Capacity<A = DefaultAllocator> {
    tcp: usize,
    udp: usize,
    resets: usize,
    neighbors: Neighbors,
    packet_bytes: usize,
    icmp_messages: usize,
    allocator: A,
}

impl Capacity {
    /// Places for no socket yet, on the global allocator.
    pub(super) const NEW: Self = Self {
        tcp: 0,
        udp: 0,
        resets: Limits::new().resets,
        neighbors: Limits::new().neighbors,
        packet_bytes: Limits::new().packet_bytes,
        icmp_messages: Limits::new().icmp_messages,
        allocator: DEFAULT_ALLOCATOR,
    };
}

impl<M> Builder<false, M> {
    /// A network with the default of every optional setting.
    pub(super) const fn new(hardware: HardwareAddress, secrets: Secrets, memory: M) -> Self {
        Self {
            hardware,
            secrets,
            cookie_key: None,
            receive_limit: usize::MAX,
            memory,
        }
    }
}

impl<const ACQUIRE: bool, M> Builder<ACQUIRE, M> {
    /// Lets a TCP client wait when no listener is free, instead of refusing
    /// it. By default this is off.
    ///
    /// `key` is one more secret: 32 random bytes of its own, new at each start,
    /// like the fields of [`Secrets`].
    ///
    /// It works only while a connection of the same port is open, and has other
    /// limits: [the guide](crate::guide::tcp#a-port-that-never-refuses) lists
    /// them.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # use fictionet_net::phy::{Loopback, Medium};
    /// # use fictionet_core::Time;
    /// # use fictionet_net::address::HardwareAddress;
    /// # use fictionet_net::Net;
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut device = Loopback::new(Medium::Ip);
    /// let mut key = [0; 32];
    /// getrandom::fill(&mut key)?;
    /// let net = Net::builder(HardwareAddress::Ip, secrets()?)
    ///     .syn_cookies(key)
    ///     .build(&mut device, Time::ZERO)?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # In TCP's terms
    ///
    /// A SYN that finds no socket in LISTEN, on a port and address where an
    /// accepted connection is still open (TIME-WAIT included), gets a SYN,ACK
    /// with a cookie (RFC 4987), window 0 and only an MSS option, and takes no
    /// socket. The client's segments are dropped without a reply until a socket
    /// listens; the next one is then seated in it. A cookie is good for 60 to
    /// 120 seconds. A SYN for a pair in TIME-WAIT gets no cookie.
    pub const fn syn_cookies(mut self, key: [u8; 32]) -> Self {
        self.cookie_key = Some(CookieKey::new(key));
        self
    }

    /// Drops received frames longer than `bytes`. By default there is no limit
    /// beyond the protocols' own.
    ///
    /// On Ethernet the 14 bytes of its header count, and the checksum at the end
    /// does not.
    pub const fn receive_limit(mut self, bytes: usize) -> Self {
        self.receive_limit = bytes;
        self
    }

    /// Lets a UDP socket ask for the network's own IPv4 address, as a DHCP
    /// client does: see [`Net::start_bootstrap`]. By default none may.
    ///
    /// The network then has the type
    /// [`AcquiringOwnedNet`](crate::AcquiringOwnedNet) from [`build`](Self::build),
    /// or [`AcquiringBorrowedNet`](crate::AcquiringBorrowedNet) from
    /// [`build_in`](Self::build_in).
    pub fn acquiring(self) -> Builder<true, M> {
        Builder {
            hardware: self.hardware,
            secrets: self.secrets,
            cookie_key: self.cookie_key,
            receive_limit: self.receive_limit,
            memory: self.memory,
        }
    }

    /// The interface on `device`, and the sockets' secrets.
    fn interface<LM: LinkMemory, IM: IpMemory, D: Device + ?Sized>(
        self,
        packet_bytes: usize,
        (link, ip): (LinkArenas<LM>, IpArenas<IM>),
        device: &mut D,
        now: Time,
    ) -> Result<(InterfaceOf<LM, IM>, SetKeys), BuildError> {
        let keys = SetKeys {
            isn: IsnKey::new(self.secrets.tcp_sequence_numbers),
            cookie: self.cookie_key,
            udp_ports: UdpPortSource::new(self.secrets.udp_ports),
        };
        let config = Config {
            hardware_addr: self.hardware,
            receive_limit: self.receive_limit,
            packet_bytes,
            ports: PortSource::new(self.secrets.tcp_ports),
            link_sources: Sources {
                nd: NdSource::new(self.secrets.neighbor_times),
                dad: DadSource::new(self.secrets.duplicate_address_nonces),
            },
            ipv4_ids: Ipv4IdKey::new(self.secrets.ipv4_identifications),
        };
        match InterfaceOf::new(link, ip, config, device, now) {
            Ok(on) => Ok((on, keys)),
            Err(_) => Err(BuildError::Device),
        }
    }

    /// The lengths of the arenas; a device the stack refuses is refused first.
    fn layout<D: Device + ?Sized>(
        &self,
        limits: &Limits<'_>,
        device: &D,
    ) -> Result<Layout, BuildError> {
        if let Err(DeviceRefused) = check_device(self.hardware, device) {
            return Err(BuildError::Device);
        }
        match limits.layout() {
            Ok(layout) => Ok(layout),
            Err(e) => Err(BuildError::Layout(e)),
        }
    }

    /// The network on `link` and `sockets`, the memory for `limits` with the lengths
    /// `need`.
    fn on<B: Allocator, G: Heap<B>, D: Device + ?Sized>(
        self,
        (limits, need): (&Limits<'_>, &Layout),
        (link, ip): (LinkArenas<OwnedLink<B>>, IpArenas<OwnedIp<B, G>>),
        sockets: SetMemory<OwnedTcp<B, G>, OwnedUdp<ACQUIRE, B, G>>,
        device: &mut D,
        now: Time,
    ) -> Result<Owned<ACQUIRE, B, G>, BuildError> {
        let (interface, keys) = self.interface(limits.packet_bytes, (link, ip), device, now)?;
        match set_of(&limits.config(), &need.sockets, sockets, keys) {
            Some(sockets) => Ok(Net {
                iface: interface,
                sockets,
            }),
            None => Err(BuildError::ArenasRefused),
        }
    }

    /// The network for `limits`, with its memory from `heap`, which has `octets` to give, or
    /// tells at each request whether it has them. What a table takes to grow comes
    /// from `later`, one heap for IP's messages, one for TCP and one for UDP.
    pub(crate) fn build_on<D: Device + ?Sized, B: Allocator, H: Heap<B>, G: Heap<B>>(
        self,
        limits: &Limits<'_>,
        octets: Option<usize>,
        heap: &mut H,
        later: (G, (G, G)),
        device: &mut D,
        now: Time,
    ) -> Result<Owned<ACQUIRE, B, G>, BuildError> {
        let need = self.layout(limits, device)?;
        let config = limits.config();
        if let Some(octets) = octets {
            let needed = iface::octets::<B>(&config, &need)?;
            if octets < needed {
                return Err(BuildError::TooSmall { needed });
            }
        }
        let Some((below, sockets)) = owned_on(heap, later, &config, &need) else {
            return Err(BuildError::Allocation);
        };
        self.on((limits, &need), below, sockets, device, now)
    }
}

impl<const ACQUIRE: bool, A> Builder<ACQUIRE, Capacity<A>> {
    /// How many TCP sockets there is a place for from the start. The default is 0, and
    /// more places are made when they are needed.
    ///
    /// A place is not a buffer: a call that opens a socket still asks the allocator
    /// for its buffers, and can answer `Full`. With enough places it asks for nothing
    /// else.
    ///
    /// A listener takes as many places as its backlog, and each connection takes one
    /// until it has ended, also after [`Net::close`]. That can be four minutes later,
    /// if your side closed first.
    pub const fn tcp_capacity(mut self, sockets: usize) -> Self {
        self.memory.tcp = sockets;
        self
    }

    /// How many UDP sockets there is a place for from the start. The default is 0, and
    /// more places are made when they are needed.
    ///
    /// A place is not a queue: [`bind_udp`](Net::bind_udp) still asks the allocator for
    /// the queues, and can answer `Full`. A closed socket keeps its place until the
    /// datagrams it still had to send have gone.
    pub const fn udp_capacity(mut self, sockets: usize) -> Self {
        self.memory.udp = sockets;
        self
    }

    /// How many clients can be refused between two polls, for all TCP sockets
    /// together. The default is 4, each 96 bytes of memory. It must be at least 1.
    /// The number does not grow.
    ///
    /// A client is refused when it asks for a port that is not open, or for one whose
    /// listener is busy. Those beyond the limit get no answer and ask again a little
    /// later. [`Net::abort`] does not count.
    pub const fn tcp_resets(mut self, count: usize) -> Self {
        self.memory.resets = count;
        self
    }

    /// How many neighbors on the link the network knows at once, `count` of IPv4 and
    /// `count` of IPv6, together 240 octets of memory for each. The default is the
    /// larger of 64 and the capacity for sockets. The number does not grow, and the
    /// least `count` is 3.
    ///
    /// [`Limits::neighbors`] tells what happens when the network talks to more.
    pub const fn neighbors(mut self, count: usize) -> Self {
        self.memory.neighbors = Neighbors::Set(count);
        self
    }

    /// The largest IP packet that the network sends, in bytes, where its device takes as
    /// much. The default is 1500, and it must be at least 68.
    ///
    /// [`Limits::packet_bytes`] tells what memory it takes, that of the
    /// [`icmp_messages`](Self::icmp_messages) only when they need it.
    pub const fn packet_bytes(mut self, bytes: usize) -> Self {
        self.memory.packet_bytes = bytes;
        self
    }

    /// How many ICMP messages, such as answers to pings, the network keeps until they can
    /// be sent. The default is 16, or 4 with the feature `small`, and it must be at least 4.
    /// The number does not grow.
    ///
    /// The network takes about 8,500 bytes for them at first, and more from the allocator
    /// when they do not fit, up to what [`Limits::icmp_messages`] tells. It keeps that
    /// memory after they are sent. A message for which the allocator has no more is not
    /// sent.
    pub const fn icmp_messages(mut self, count: usize) -> Self {
        self.memory.icmp_messages = count;
        self
    }

    /// Takes the network's memory from an allocator of yours, and gives it back when
    /// the network is dropped. Without this it is the global allocator.
    ///
    /// A clone of `allocator` should be equivalent to it, as that of a reference is:
    /// a clone of the network goes on with it.
    ///
    /// Each block of memory holds a clone of `allocator`. If yours is large or has
    /// state of its own, pass a reference to it.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// use fictionet_net::{Net, OwnedNet};
    /// # use fictionet_net::phy::{Loopback, Medium};
    /// # use fictionet_core::Time;
    /// # use fictionet_net::address::HardwareAddress;
    /// use std::alloc::System;
    ///
    /// # fn main() -> Result<(), fictionet_net::Error> {
    /// # let mut device = Loopback::new(Medium::Ip);
    /// let net: OwnedNet<System> = Net::builder(HardwareAddress::Ip, secrets()?)
    ///     .allocator(System)
    ///     .build(&mut device, Time::ZERO)?;
    /// # Ok(())
    /// # }
    /// ```
    pub fn allocator<A2: Allocator + Clone>(self, allocator: A2) -> Builder<ACQUIRE, Capacity<A2>> {
        Builder {
            hardware: self.hardware,
            secrets: self.secrets,
            cookie_key: self.cookie_key,
            receive_limit: self.receive_limit,
            memory: Capacity {
                tcp: self.memory.tcp,
                udp: self.memory.udp,
                resets: self.memory.resets,
                neighbors: self.memory.neighbors,
                packet_bytes: self.memory.packet_bytes,
                icmp_messages: self.memory.icmp_messages,
                allocator,
            },
        }
    }

    /// Makes the network, with places for as many sockets as its capacities say.
    ///
    /// Later it asks the allocator in a call that opens a socket —
    /// [`listen`](Net::listen), [`accept`](Net::accept), [`connect`](Net::connect)
    /// and [`bind_udp`](Net::bind_udp) — for the buffers of the socket and for more
    /// places when all are taken, and during [`poll`](Net::poll) only for a TCP
    /// connection with many small packets on their way (up to twice as many octets as
    /// its send buffer has) and for [`icmp_messages`](Self::icmp_messages) that wait and
    /// do not fit; it goes on without if the allocator refuses. The buffers
    /// of a TCP socket go back once its connection is over and you have closed it,
    /// those of a UDP socket once you have closed it and its last datagrams have gone:
    /// in that call, or in a later [`poll`](Net::poll).
    ///
    /// With some allocators, glibc's among them, opening and closing a socket with
    /// large buffers can take tens of microseconds more, since their memory comes from
    /// the operating system and goes back to it each time. Smaller buffers or another
    /// [`allocator`](Self::allocator) avoid that.
    ///
    /// Pass every later [`poll`](Net::poll) the same `device`, or another value that leads to
    /// the same network card. `now` is the present time of the clock you will poll with.
    ///
    /// # Errors
    ///
    /// - [`BuildError::Device`]: the hardware address is not one for this device, or
    ///   the device takes less than 68 bytes.
    /// - [`BuildError::Layout`]: a number is too large, or one of
    ///   [`tcp_resets`](Self::tcp_resets), [`neighbors`](Self::neighbors),
    ///   [`packet_bytes`](Self::packet_bytes) and
    ///   [`icmp_messages`](Self::icmp_messages) is too small. The error in it says which;
    ///   when both are so, either may come.
    /// - [`BuildError::Allocation`]: there is not enough memory. What the allocator
    ///   had granted has gone back to it.
    /// - [`BuildError::ArenasRefused`]: there are more sockets than a network can
    ///   number.
    pub fn build<D: Device + ?Sized>(
        self,
        device: &mut D,
        now: Time,
    ) -> Result<Owned<ACQUIRE, A>, BuildError>
    where
        A: Allocator + Clone,
    {
        let mut heap = HeapOf(self.memory.allocator.clone());
        let later = (
            HeapOf(self.memory.allocator.clone()),
            (
                HeapOf(self.memory.allocator.clone()),
                HeapOf(self.memory.allocator.clone()),
            ),
        );
        self.build_from(&mut heap, later, device, now)
    }

    /// [`build`](Self::build), with `heap` for the memory of the new network and `later` for what
    /// its tables of sockets ask for after that.
    fn build_from<D: Device + ?Sized, B: Allocator, H: Heap<B>, G: Heap<B>>(
        self,
        heap: &mut H,
        later: (G, (G, G)),
        device: &mut D,
        now: Time,
    ) -> Result<Owned<ACQUIRE, B, G>, BuildError> {
        let tcp = [(self.memory.tcp, TcpBuffers::new())];
        let udp = [(self.memory.udp, UdpBuffers::new())];
        let limits = Limits {
            tcp: &tcp,
            udp: &udp,
            resets: self.memory.resets,
            neighbors: self.memory.neighbors,
            packet_bytes: self.memory.packet_bytes,
            icmp_messages: self.memory.icmp_messages,
        };
        self.build_on(&limits, None, heap, later, device, now)
    }
}

impl<const ACQUIRE: bool> Builder<ACQUIRE, Limits<'_>> {
    /// Makes the network in `memory`, of which it uses
    /// [`Limits::memory_bytes`] octets at most. It allocates nothing.
    ///
    /// Pass every later [`poll`](Net::poll) the same `device`, or another value that leads to
    /// the same network card. `now` is the present time of the clock you will poll with.
    ///
    /// # Errors
    ///
    /// - [`BuildError::Device`]: the hardware address is not one for this device, or
    ///   the device takes less than 68 bytes.
    /// - [`BuildError::Layout`]: one of the [`Limits`] is too small or too large, or no
    ///   memory is as large as they need. The error in it says which; when both are so,
    ///   either may come.
    /// - [`BuildError::TooSmall`]: `memory` is too small for them.
    /// - [`BuildError::ArenasRefused`]: there are more sockets than a network can
    ///   number.
    pub fn build_in<'a, D: Device + ?Sized>(
        self,
        memory: &'a mut [MaybeUninit<u8>],
        device: &mut D,
        now: Time,
    ) -> Result<Owned<ACQUIRE, Borrowed<'a>, NoHeap>, BuildError> {
        let limits = self.memory;
        self.build_on(
            &limits,
            Some(memory.len()),
            &mut Region::new(memory),
            (NoHeap, (NoHeap, NoHeap)),
            device,
            now,
        )
    }
}

#[cfg(all(test, feature = "std"))]
mod tests;
