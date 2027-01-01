//! Devices: joining a real network.
//!
//! A [`Device`](crate::phy::Device) carries packets between the network and
//! whatever is outside it: a network card, a TUN interface of the operating
//! system, or a queue to another part of your program. You write one for your
//! hardware; its page has a whole example.
//!
//! # Ethernet or IP
//!
//! A device says which of two kinds of packets it carries, and the network is
//! made with the hardware address that goes with it:
//!
//! | Your device | [`Medium`](crate::phy::Medium) | [`HardwareAddress`](crate::address::HardwareAddress) |
//! |---|---|---|
//! | A network card, a TAP interface | `Ethernet` | `Ethernet(..)`, the card's address |
//! | A TUN interface, a tunnel | `Ip` | `Ip` |
//! | A queue in your program | either one | the one that goes with it |
//!
//! For a cable between two networks in one program, copy the type `Cable` from the
//! documentation that opens `fictionet-router`, in
//! [its `lib.rs`](https://github.com/amlalabs/fictionet-sdk/blob/main/crates/router/src/lib.rs).
//! Without a heap, write `FixedLoopback<4, 1500>` in it for `Loopback`.
//!
//! TUN and TAP are interfaces that an operating system hands to a program as a
//! file. TUN carries bare IP packets, TAP Ethernet ones.
//!
//! An Ethernet packet has 14 bytes in front that say which machine on the cable
//! it is for. The network finds the addresses of the other machines itself.
//!
//! # Addresses and routes
//!
//! [`set_ip_addrs`](crate::Net::set_ip_addrs) gives the network its addresses,
//! each with the length of its prefix. `10.0.0.5/24` means "I am 10.0.0.5, and
//! every address that starts with 10.0.0 is on my own cable". To reach any
//! other address, name a router on that cable:
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::Route;
//! use std::net::Ipv4Addr;
//!
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let (mut net, _) = network()?;
//! net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 5]), 24)?])?;
//! net.set_routes(&[Route::new_ipv4_gateway(Ipv4Addr::new(10, 0, 0, 1))])?;
//! # Ok(())
//! # }
//! ```
//!
//! Without a route, `connect` and `send_to` to an address outside your own networks answer
//! `Unaddressable`. If the route goes away while a datagram waits, the datagram is dropped
//! when its turn comes: in the next poll in which the device has room for it, after the
//! packets in front. From then on [`Udp::take_error`](crate::Udp::take_error) tells.
//!
//! A network drops packets for addresses that it does not have, and says nothing. So
//! an address on your own cable that no machine has gives no such answer: the connection
//! times out, and on Ethernet `Udp::take_error` tells of the datagram after about
//! three seconds.
//!
//! IPv6 works with the same calls. On Ethernet, the network first asks for
//! about a second whether another machine has the address. Until that is done
//! you can't send from it: `connect` answers `Unaddressable`, and
//! [`source_address`](crate::Net::source_address) is `None`. The example
//! [`ipv6_ethernet`](https://github.com/amlalabs/fictionet-sdk/blob/main/crates/net/examples/ipv6_ethernet.rs)
//! waits for that.
//!
//! # Large packets
//!
//! A network sends IP packets of up to 1500 bytes, whatever the device
//! says. For a device that takes more, say so in the limits:
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::address::HardwareAddress;
//! # use fictionet_net::Net;
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let mut device = Loopback::new(Medium::Ip);
//! # let hardware = HardwareAddress::Ip;
//! let net = Net::builder(hardware, secrets()?)
//!     .packet_bytes(9000)
//!     .build(&mut device, Instant::ZERO)?;
//! # Ok(())
//! # }
//! ```
//!
//! The size leaves out the 14 bytes of Ethernet. [`Limits::packet_bytes`](crate::Limits::packet_bytes)
//! says what memory it takes.
