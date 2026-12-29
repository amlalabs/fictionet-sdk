//! How a [`Net`] is made: [`Builder`], from [`Net::builder`].

use core::alloc::Allocator;
use core::mem::MaybeUninit;

use fictionet_block::{Borrowed, DEFAULT_ALLOCATOR, Region};
use fictionet_core::{
    CookieKey, DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource,
};
use fictionet_layer_link::{Arenas as LinkArenas, Sources};

use super::{Layout, Limits, Net, Secrets};
use crate::address::HardwareAddress;
use crate::error::BuildError;
use crate::phy::Device;
use crate::time::Instant;
use crate::{
    iface::{
        Config, DeviceRefused, Heap, HeapOf, InterfaceOf, NoHeap, SetKeys, SetMemory, borrowed,
        check_device, owned_on, set_of,
    },
    memory::{
        DefaultAllocator, LinkMemory, OwnedLink, OwnedTcp, OwnedUdp, STANDARD_MESSAGES,
        STANDARD_REASSEMBLY,
    },
};

/// The network [`Builder::build`] makes. Its tables grow from the heap `G`.
type Owned<const ACQUIRE: bool, const R: usize, const MB: usize, A, G = HeapOf<A>> =
    Net<OwnedTcp<A>, OwnedUdp<ACQUIRE, A, G>, OwnedLink<A>, R, MB>;

/// A network to make, from [`Net::builder`].
///
/// Each method is an optional setting. [`build`](Self::build) then makes the
/// network on memory from an allocator, [`build_in`](Self::build_in) in memory
/// you declare.
///
/// Either needs 290,000 to 460,000 bytes of stack in a release build, and
/// 170,000 to 270,000 with room for 4 ICMP messages
/// ([`ip_arenas`](Self::ip_arenas)), so call it on a thread that has them.
///
/// ```
/// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
/// use fictionet_net::phy::{Loopback, Medium};
/// use fictionet_net::time::Instant;
/// use fictionet_net::address::HardwareAddress;
/// use fictionet_net::{Limits, Net};
///
/// # fn main() -> Result<(), fictionet_net::Error> {
/// # let (secrets, cookie_secret) = (secrets()?, [7; 32]);
/// let mut device = Loopback::new(Medium::Ip);
/// let limits = Limits::new().tcp_sockets(3).udp_sockets(2);
/// let net = Net::builder(HardwareAddress::Ip, secrets, limits)
///     .syn_cookies(cookie_secret)
///     .build(&mut device, Instant::ZERO)?;
/// # Ok(())
/// # }
/// ```
///
/// # Type parameters
///
/// You never write them: the methods set them. `ACQUIRE` is set by
/// [`acquiring`](Self::acquiring), `R` and `MB`, two sizes in bytes, by
/// [`ip_arenas`](Self::ip_arenas), and `A` by [`allocator`](Self::allocator).
#[must_use = "a builder makes nothing until build or build_in"]
#[derive(Debug)]
pub struct Builder<
    const ACQUIRE: bool = false,
    const R: usize = STANDARD_REASSEMBLY,
    const MB: usize = STANDARD_MESSAGES,
    A = DefaultAllocator,
> {
    hardware: HardwareAddress,
    secrets: Secrets,
    limits: Limits,
    cookie_key: Option<CookieKey>,
    receive_limit: usize,
    allocator: A,
}

impl Builder {
    /// A network with the default of every optional setting.
    pub(super) const fn new(hardware: HardwareAddress, secrets: Secrets, limits: Limits) -> Self {
        Self {
            hardware,
            secrets,
            limits,
            cookie_key: None,
            receive_limit: usize::MAX,
            allocator: DEFAULT_ALLOCATOR,
        }
    }
}

impl<const ACQUIRE: bool, const R: usize, const MB: usize, A> Builder<ACQUIRE, R, MB, A> {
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
    /// # use fictionet_net::time::Instant;
    /// # use fictionet_net::address::HardwareAddress;
    /// # use fictionet_net::{Limits, Net};
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut device = Loopback::new(Medium::Ip);
    /// let mut key = [0; 32];
    /// getrandom::fill(&mut key)?;
    /// let net = Net::builder(HardwareAddress::Ip, secrets()?, Limits::new().tcp_sockets(8))
    ///     .syn_cookies(key)
    ///     .build(&mut device, Instant::ZERO)?;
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

    /// Drops received packets longer than `bytes`. By default there is no limit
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
    /// [`AcquiringOwnedNet`](crate::AcquiringOwnedNet).
    pub fn acquiring(self) -> Builder<true, R, MB, A> {
        self.with_types()
    }

    /// Makes room for IP packets above 1500 bytes, or for fewer ICMP messages.
    /// By default a network uses at most 1500 of what its device takes, and
    /// keeps up to 16 ICMP messages, such as answers to pings, until they can
    /// be sent. More are dropped.
    ///
    /// Compute the two sizes with
    /// [`reassembly_arena`](crate::memory::reassembly_arena) and
    /// [`message_arena`](crate::memory::message_arena), which takes the number
    /// of messages too, 4 to 16:
    /// `ip_arenas::<{ reassembly_arena(9000) }, { message_arena(9000, 4) }>()`.
    /// [The guide](crate::guide::devices#large-packets) has the whole program.
    ///
    /// Each message takes as much memory as the largest packet: 1520 bytes for
    /// packets of up to 1500 bytes.
    ///
    /// Sizes too small for the device make the network send and take shorter
    /// packets. If they are too small for any network, [`build`](Self::build)
    /// answers [`BuildError::Device`].
    ///
    /// The memory is part of the network itself, so the two sizes are part of
    /// its type.
    pub fn ip_arenas<const R2: usize, const MB2: usize>(self) -> Builder<ACQUIRE, R2, MB2, A> {
        self.with_types()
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
    /// use fictionet_net::{Limits, Net, OwnedNet};
    /// # use fictionet_net::phy::{Loopback, Medium};
    /// # use fictionet_net::time::Instant;
    /// # use fictionet_net::address::HardwareAddress;
    /// use std::alloc::System;
    ///
    /// # fn main() -> Result<(), fictionet_net::Error> {
    /// # let mut device = Loopback::new(Medium::Ip);
    /// let net: OwnedNet<System> = Net::builder(HardwareAddress::Ip, secrets()?, Limits::new())
    ///     .allocator(System)
    ///     .build(&mut device, Instant::ZERO)?;
    /// # Ok(())
    /// # }
    /// ```
    pub fn allocator<A2: Allocator + Clone>(self, allocator: A2) -> Builder<ACQUIRE, R, MB, A2> {
        Builder {
            hardware: self.hardware,
            secrets: self.secrets,
            limits: self.limits,
            cookie_key: self.cookie_key,
            receive_limit: self.receive_limit,
            allocator,
        }
    }

    /// The same settings for a network of another type.
    fn with_types<const A2: bool, const R2: usize, const MB2: usize>(
        self,
    ) -> Builder<A2, R2, MB2, A> {
        Builder {
            hardware: self.hardware,
            secrets: self.secrets,
            limits: self.limits,
            cookie_key: self.cookie_key,
            receive_limit: self.receive_limit,
            allocator: self.allocator,
        }
    }

    /// The interface on `device`, and the sockets' secrets.
    fn interface<LM: LinkMemory, D: Device + ?Sized>(
        self,
        link: LinkArenas<LM>,
        device: &mut D,
        now: Instant,
    ) -> Result<(InterfaceOf<LM, R, MB>, SetKeys), BuildError> {
        let keys = SetKeys {
            isn: IsnKey::new(self.secrets.tcp_sequence_numbers),
            cookie: self.cookie_key,
            udp_ports: UdpPortSource::new(self.secrets.udp_ports),
        };
        let config = Config {
            hardware_addr: self.hardware,
            receive_limit: self.receive_limit,
            ports: PortSource::new(self.secrets.tcp_ports),
            link_sources: Sources {
                nd: NdSource::new(self.secrets.neighbor_times),
                dad: DadSource::new(self.secrets.duplicate_address_nonces),
            },
            ipv4_ids: Ipv4IdKey::new(self.secrets.ipv4_identifications),
        };
        match InterfaceOf::new(link, config, device, now) {
            Ok(on) => Ok((on, keys)),
            Err(_) => Err(BuildError::Device),
        }
    }

    /// The lengths of the arenas; a device the stack refuses is refused first.
    fn layout<D: Device + ?Sized>(&self, device: &D) -> Result<Layout, BuildError> {
        if let Err(DeviceRefused) = check_device::<R, MB, D>(self.hardware, device) {
            return Err(BuildError::Device);
        }
        match self.limits.layout() {
            Ok(layout) => Ok(layout),
            Err(e) => Err(BuildError::Layout(e)),
        }
    }

    /// The network on `link` and `sockets`.
    fn on<B: Allocator, G: Heap<B>, D: Device + ?Sized>(
        self,
        link: LinkArenas<OwnedLink<B>>,
        sockets: SetMemory<OwnedTcp<B>, OwnedUdp<ACQUIRE, B, G>>,
        device: &mut D,
        now: Instant,
    ) -> Result<Owned<ACQUIRE, R, MB, B, G>, BuildError> {
        let limits = self.limits.config();
        let (interface, keys) = self.interface(link, device, now)?;
        match set_of(&limits, sockets, keys) {
            Some(sockets) => Ok(Net {
                iface: interface,
                sockets,
            }),
            None => Err(BuildError::ArenasRefused),
        }
    }

    /// Makes the network, with memory for the sockets of its [`Limits`].
    ///
    /// Later it asks the allocator only when [`bind_udp`](Net::bind_udp) opens one
    /// more UDP socket than there was memory for. A [`poll`](Net::poll) asks for none.
    ///
    /// Pass every later [`poll`](Net::poll) the same `device`, or another value that leads to
    /// the same network card. `now` is the present time of the clock you will poll with.
    ///
    /// # Errors
    ///
    /// - [`BuildError::Device`]: the hardware address is not one for this device, or
    ///   the device takes less than 68 bytes.
    /// - [`BuildError::Layout`]: one of the [`Limits`] is too small or too large.
    /// - [`BuildError::Allocation`]: there is not enough memory. What the allocator
    ///   had granted has gone back to it.
    /// - [`BuildError::ArenasRefused`]: there are more sockets than a network can
    ///   number.
    pub fn build<D: Device + ?Sized>(
        self,
        device: &mut D,
        now: Instant,
    ) -> Result<Owned<ACQUIRE, R, MB, A>, BuildError>
    where
        A: Allocator + Clone,
    {
        let mut heap = HeapOf(self.allocator.clone());
        let later = HeapOf(self.allocator.clone());
        self.build_on(None, &mut heap, later, device, now)
    }

    /// The network with its memory from `heap`, which has `octets` to give, or
    /// tells at each request whether it has them. What a table takes to grow comes
    /// from `later`.
    pub(crate) fn build_on<D: Device + ?Sized, B: Allocator, H: Heap<B>, G: Heap<B>>(
        self,
        octets: Option<usize>,
        heap: &mut H,
        later: G,
        device: &mut D,
        now: Instant,
    ) -> Result<Owned<ACQUIRE, R, MB, B, G>, BuildError> {
        let need = self.layout(device)?;
        let limits = self.limits.config();
        if let Some(octets) = octets {
            let needed = borrowed::octets::<B>(&limits, &need)?;
            if octets < needed {
                return Err(BuildError::TooSmall { needed });
            }
        }
        let Some((link, sockets)) = owned_on(heap, later, &limits, &need) else {
            return Err(BuildError::Allocation);
        };
        self.on(link, sockets, device, now)
    }

    /// Makes the network in `memory`, of which it uses
    /// [`Limits::memory_bytes`] octets at most. It allocates nothing.
    ///
    /// # Errors
    ///
    /// As [`build`](Self::build), but [`BuildError::TooSmall`] in place of
    /// [`Allocation`](BuildError::Allocation), and [`BuildError::Layout`] also when no
    /// memory is as large as the limits need.
    pub fn build_in<'a, D: Device + ?Sized>(
        self,
        memory: &'a mut [MaybeUninit<u8>],
        device: &mut D,
        now: Instant,
    ) -> Result<Owned<ACQUIRE, R, MB, Borrowed<'a>, NoHeap>, BuildError> {
        let octets = Some(memory.len());
        self.build_on(octets, &mut Region::new(memory), NoHeap, device, now)
    }
}

#[cfg(all(test, feature = "std"))]
mod tests;
