//! The transports `fictionet-net` drives the stack with, as one translated
//! [`Upper`]: a TCP host and a UDP layer, joined by protocol number.

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, PairRefusal, Routed, Takes};
use fictionet_interface_datagrams::{TooBig, too_big_of};
use fictionet_interface_datagrams_with_ports::FromUdp;
use fictionet_layer_tcp::{Memory as TcpMemory, Tcp};
use fictionet_layer_udp::{Memory as UdpMemory, Udp};

use crate::{IpAbove, IpRefusal, Upper};

/// The TCP host and the UDP layer above the stack's IP.
///
/// IP hands each record to the one its protocol number names (RFC 791
/// 3.1, RFC 8200 3) and the other answers it with Protocol Unreachable
/// (RFC 1122 3.2.2.1). TCP reads segments at the device's IP MTU, the
/// largest datagram it may send on the link (RFC 9293 3.7.1).
pub struct Transports<TM: TcpMemory, UM: UdpMemory> {
    /// The TCP host.
    pub tcp: Tcp<TM>,
    /// The UDP layer.
    pub udp: Udp<UM>,
    /// The device's IP MTU, which TCP reads segments at.
    pub device_ip_mtu: u32,
    /// The path the ICMP error UDP last took reports too small (a
    /// Fragmentation Needed or Packet Too Big about a datagram one of its
    /// sockets sent), until IP asks for it.
    too_big: Option<TooBig>,
}

impl<TM: TcpMemory, UM: UdpMemory> Transports<TM, UM> {
    /// TCP and UDP above a device whose IP MTU is `device_ip_mtu`.
    #[must_use]
    pub const fn new(tcp: Tcp<TM>, udp: Udp<UM>, device_ip_mtu: u32) -> Self {
        Self {
            tcp,
            udp,
            device_ip_mtu,
            too_big: None,
        }
    }
}

impl<TM: TcpMemory, UM: UdpMemory> Upper for Transports<TM, UM> {
    #[allow(
        clippy::inline_always,
        reason = "keeps IP and transport arrival fused into one pass per frame"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive<'a>(&mut self, now: u64, above: IpAbove<'a>) -> Option<IpRefusal<'a>> {
        let number = above.protocol();
        if number == fictionet_layer_tcp::PROTOCOL {
            return match self.tcp.arrive_with_mtu(now, above, self.device_ip_mtu) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        if number == fictionet_layer_udp::PROTOCOL {
            return match Takes::arrive(&mut self.udp, now, above) {
                Arrival::Up(FromUdp::Icmp { e, .. }) => {
                    let v6 = matches!(e.control.source, Address::V6(_));
                    self.too_big = too_big_of(e.message, v6, e.original_header);
                    None
                }
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        Some(PairRefusal::Neither(above))
    }

    fn link_resolved(&mut self) {
        Layer::unblocked(&mut self.tcp);
        Layer::unblocked(&mut self.udp);
    }

    fn too_big_taken(&mut self) -> Option<TooBig> {
        let tcp = self.tcp.take_too_big();
        let udp = self.too_big.take();
        match tcp {
            Some(t) => Some(t),
            None => udp,
        }
    }
}
