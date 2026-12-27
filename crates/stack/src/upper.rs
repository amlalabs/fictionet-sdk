//! The transports `fictionet-net` drives the stack with, as one translated
//! [`Upper`]: a TCP host and a UDP layer, joined by protocol number.

use fictionet_core::layer::{Arrival, Layer, Learns, PairRefusal, Pulled, Routed, Takes};
use fictionet_interface_datagrams::TooBig;
use fictionet_layer_tcp::{Memory as TcpMemory, Tcp};
use fictionet_layer_udp::{Memory as UdpMemory, Udp};

use crate::{IpAbove, IpRefusal, Upper};

/// The TCP host and the UDP layer above the stack's IP.
///
/// IP hands each record to the one its protocol number names (RFC 791
/// 3.1, RFC 8200 3) and the other answers it with Protocol Unreachable
/// (RFC 1122 3.2.2.1), as core's `Pair` does. TCP reads segments at the
/// device's IP MTU, the largest datagram it may send on the link (RFC 9293
/// 3.7.1), which it keeps as configuration.
pub struct Transports<TM: TcpMemory, UM: UdpMemory> {
    /// The TCP host.
    pub tcp: Tcp<TM>,
    /// The UDP layer.
    pub udp: Udp<UM>,
}

impl<TM: TcpMemory, UM: UdpMemory> Transports<TM, UM> {
    /// TCP and UDP above a device whose IP MTU is `device_ip_mtu`.
    #[must_use]
    pub const fn new(mut tcp: Tcp<TM>, udp: Udp<UM>, device_ip_mtu: u32) -> Self {
        tcp.set_device_mtu(device_ip_mtu);
        Self { tcp, udp }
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
            return match Takes::arrive(&mut self.tcp, now, above) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        if number == fictionet_layer_udp::PROTOCOL {
            return match Takes::arrive(&mut self.udp, now, above) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        Some(PairRefusal::Neither(above))
    }

    fn unblocked(&mut self) {
        Layer::unblocked(&mut self.tcp);
        Layer::unblocked(&mut self.udp);
    }

    fn failed_v6(&mut self, now: u64, hop: u128) {
        self.tcp.failed_v6(now, hop);
        self.udp.failed_v6(now, hop);
    }

    /// TCP's lesson, else UDP's, as core's `Pair` asks them.
    fn too_big_taken(&mut self) -> Option<TooBig> {
        match self.tcp.learned() {
            Some(t) => Some(t),
            None => self.udp.learned(),
        }
    }

    /// TCP's reports, then UDP's send errors, each until none is owed. The
    /// user here keeps none of them.
    fn pull(&mut self, now: u64) {
        let mut more = true;
        while more {
            more = !matches!(Takes::pull(&mut self.tcp, now), Pulled::Nothing);
        }
        more = true;
        while more {
            more = pull_udp_once(&mut self.udp, now);
        }
    }
}

/// Takes the next UDP report and says whether another pull is needed.
#[inline]
fn pull_udp_once<M: UdpMemory>(udp: &mut Udp<M>, now: u64) -> bool {
    match Takes::pull(udp, now) {
        Pulled::Nothing => false,
        Pulled::Taken => true,
        Pulled::Up(_report) => true,
    }
}
