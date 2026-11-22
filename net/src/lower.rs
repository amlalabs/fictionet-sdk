//! What an interface runs under the transports, by its device's medium: IP
//! alone on an IP device (`Medium::Ip`), or IP over Fictionet's Ethernet
//! link (`fictionet_engine_link::Link`: RFC 894 framing and RFC 826 address
//! resolution) on an Ethernet device, the link joined under IP by core's
//! stack.
//!
//! Either way the transports meet IP the same way ([`crate::stack::Below`]),
//! and the device meets the lowest machine: IP's datagrams, or the link's
//! frames, encoded straight into the device's buffer.

use fictionet_core::{Convert, Down, Holds, SM, Source, Stack, Time, Up, Wake};
use fictionet_engine_link::{Config as LinkConfig, Link};
use fictionet_interface_packets::{FromIp as ToLink, IpInput, LinkCast, ToIp};

use crate::phy::{Device, TxToken};
use crate::pool::{Packet, Packets};
use crate::stack::{Below, Ip, IpOutput, Moving, Requests, busy};

/// The link's memory: on the heap, over the thread's packet pools.
type LinkMemory = fictionet_heap::Link<Packets>;

/// A frame on the wire, as the link takes and gives it.
type Frame = fictionet_engine_link::Frame<LinkMemory>;

/// The Ethernet link under IP, joined by core's stack: what the link
/// receives for IP goes up to it, and what IP sends goes down to the link.
pub type Ethernet = Stack<
    Link<LinkMemory>,
    Ip,
    Convert<ToIp<Packet>, ToIp<Packet>, ToLink<Packet>, ToLink<Packet>>,
>;

/// The machines under the transports.
pub enum Wire {
    /// IP alone, its datagrams the device's packets.
    Ip(Box<Ip>),
    /// IP over the Ethernet link.
    Ethernet(Box<Ethernet>),
}

/// The link on `mac` for an interface whose IPv4 addresses are `v4`, its
/// secrets drawn from `seed`: 64 rows, places for 64 frames down and 64
/// items up.
///
/// # Panics
///
/// Never: the settings are ones the link takes.
pub fn link(mac: [u8; 6], v4: &[u32], seed: [u8; 32]) -> Link<LinkMemory> {
    let config = LinkConfig {
        mac,
        interface_id: fictionet_engine_link::interface_identifier(mac),
        seed,
        ..LinkConfig::default()
    };
    let pools = LinkMemory::pools(64, 64, 64, Packets::thread());
    let mut link = Link::new(config, pools).expect("the link settings are valid");
    for address in v4 {
        // A link of 64 rows has one for each of an interface's addresses.
        let _ = link.add_ipv4(*address);
    }
    link
}

/// The lowest machines as a poll drives them.
pub trait Lower: Below + Wake {
    /// Steps on no input when the machines' own work is due. Whether they
    /// did something.
    fn tick(&mut self, now: Time) -> bool;
    /// Hands the machines one packet the device received.
    fn receive(&mut self, now: Time, packet: Packet);
    /// Writes what the machines send into the device's buffers, while the
    /// device takes it. Whether anything was written.
    fn transmit<D: Device + ?Sized>(
        &mut self,
        now: Time,
        timestamp: crate::time::Instant,
        device: &mut D,
    ) -> bool;
    /// Whether the machines hold something for the device.
    fn sends(&self) -> bool;
}

impl Lower for Ip {
    fn tick(&mut self, now: Time) -> bool {
        if !Time::due(Wake::wake(self), now) {
            return false;
        }
        let mut none = Moving::<Up<ToIp<Packet>>>(None);
        busy(SM::<Up<ToIp<Packet>>>::step(self, now, &mut none), now)
    }

    fn receive(&mut self, now: Time, packet: Packet) {
        let mut one = Moving(Some(Up(ToIp::Packet(IpInput::Ipv4 {
            bytes: packet,
            link: LinkCast::Unicast,
        }))));
        let _ = SM::<Up<ToIp<Packet>>>::step(self, now, &mut one);
    }

    /// What is not a datagram (an address to install on a link, a group to
    /// join) has no link here to take it.
    fn transmit<D: Device + ?Sized>(
        &mut self,
        _now: Time,
        timestamp: crate::time::Instant,
        device: &mut D,
    ) -> bool {
        let mut sent = false;
        while Holds::<Down<IpOutput>>::holds(self) {
            if !self.sends_next() {
                let _ = Source::<Down<IpOutput>>::next(self);
                continue;
            }
            let Some(token) = device.transmit(timestamp) else {
                break;
            };
            let Some(Down(ToLink::Send(frame))) = Source::<Down<IpOutput>>::next(self) else {
                break;
            };
            let bytes = frame.bytes.as_ref();
            token.consume(bytes.len(), |out| out.copy_from_slice(bytes));
            sent = true;
        }
        sent
    }

    fn sends(&self) -> bool {
        Holds::<Down<IpOutput>>::holds(self)
    }
}

impl Lower for Ethernet {
    fn tick(&mut self, now: Time) -> bool {
        if !Time::due(Wake::wake(self), now) {
            return false;
        }
        let mut none = Moving::<Up<Frame>>(None);
        busy(SM::<Up<Frame>>::step(self, now, &mut none), now)
    }

    /// Octets that are no Ethernet frame are dropped.
    fn receive(&mut self, now: Time, packet: Packet) {
        let Some(frame) = fictionet_engine_link::decode(packet) else {
            return;
        };
        let mut one = Moving(Some(Up(frame)));
        let _ = SM::<Up<Frame>>::step(self, now, &mut one);
    }

    /// What IP sends reaches the link only when the stack is stepped from
    /// above, so it is stepped on nothing first; each frame is then
    /// encoded into the device's buffer.
    fn transmit<D: Device + ?Sized>(
        &mut self,
        now: Time,
        timestamp: crate::time::Instant,
        device: &mut D,
    ) -> bool {
        if Holds::<Down<IpOutput>>::holds(self.upper()) {
            let mut none = Moving::<Down<Requests>>(None);
            let _ = SM::<Down<Requests>>::step(self, now, &mut none);
        }
        let mut sent = false;
        while Holds::<Down<Frame>>::holds(self) {
            let Some(token) = device.transmit(timestamp) else {
                break;
            };
            let Some(Down(frame)) = Source::<Down<Frame>>::next(self) else {
                break;
            };
            let len = frame_len(&frame);
            token.consume(len, |out| {
                let written = fictionet_engine_link::encode(&frame, out);
                debug_assert_eq!(written, Some(len), "the link encodes the frames it makes");
            });
            sent = true;
        }
        sent
    }

    fn sends(&self) -> bool {
        Holds::<Down<Frame>>::holds(self) || Holds::<Down<IpOutput>>::holds(self.upper())
    }
}

/// The octets of `frame` on the wire: its header, its 802.1Q tag when it
/// has one, its client data, and the zero pad up to 60 octets (IEEE 802.3
/// clause 3.2.8), as the link's encoder writes them.
fn frame_len(frame: &Frame) -> usize {
    let data = match &frame.payload {
        fictionet_interface_frames::Payload::Typed { data, .. }
        | fictionet_interface_frames::Payload::Llc { data } => data.as_ref().len(),
    };
    let tag = if frame.tag.is_some() { 4 } else { 0 };
    (14 + tag + data).max(60)
}
