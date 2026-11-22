//! What an interface runs under the transports, by its device's medium: IP
//! alone on an IP device (`Medium::Ip`), or IP over Fictionet's Ethernet
//! link (`fictionet_engine_link::Link`: RFC 894 framing and RFC 826 address
//! resolution) on an Ethernet device, IP pulling what the link receives for
//! it and the link pulling what IP sends.
//!
//! Either way the transports meet IP the same way ([`crate::stack::Below`]),
//! and the device meets the lowest machine: IP's datagrams, or the link's
//! frames, encoded straight into the device's buffer.

use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up, Wake};
use fictionet_engine_link::{Config as LinkConfig, Link};
use fictionet_interface_packets::{FromIp as ToLink, IpInput, LinkCast, ToIp};

use crate::phy::{Device, TxToken};
use crate::pool::{Packet, Packets};
use crate::stack::{Below, Ip, IpOutput, IpUp, Moving, Requests, busy};

/// The link's memory: on the heap, over the thread's packet pools.
type LinkMemory = fictionet_heap::Link<Packets>;

/// A frame on the wire, as the link takes and gives it.
type Frame = fictionet_engine_link::Frame<LinkMemory>;

/// The Ethernet link under IP. IP pulls what the link receives for it, and
/// the link pulls what IP sends.
pub struct Ethernet {
    link: Link<LinkMemory>,
    ip: Ip,
}

/// The wakes of the link and of IP, each as read after it last stepped.
struct Wakes {
    link: Option<Time>,
    ip: Option<Time>,
}

/// The machine that took the inputs of a step.
#[derive(Clone, Copy)]
enum Entry {
    /// The link, from the device.
    Link,
    /// IP, from the transports.
    Ip,
}

// The join's methods are `inline`: each is compiled with the per-packet
// path that calls it. Out of line, every row of `benches/against.rs` took
// more instructions per call.
impl Ethernet {
    /// IP over `link`.
    #[inline]
    pub const fn new(link: Link<LinkMemory>, ip: Ip) -> Self {
        Self { link, ip }
    }

    /// From the device: the link takes `inputs`, then the two settle.
    #[inline]
    fn step_below<S: Source<Up<Frame>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let answer = SM::<Up<Frame>>::step(&mut self.link, now, inputs);
        self.settle(now, Entry::Link, answer)
    }

    /// Whether the link holds an item for IP that IP has room for.
    #[inline]
    fn link_offers(&self) -> bool {
        if !Holds::<Up<ToIp<Packet>>>::holds(&self.link) {
            return false;
        }
        match Source::<Up<ToIp<Packet>>>::front(&self.link) {
            Some(item) => Room::<Up<ToIp<Packet>>>::room_for(&self.ip, item),
            None => Room::<Up<ToIp<Packet>>>::room(&self.ip),
        }
    }

    /// Whether IP holds an item for the link that the link has room for.
    #[inline]
    fn ip_offers(&self) -> bool {
        if !Holds::<Down<ToLink<Packet>>>::holds(&self.ip) {
            return false;
        }
        match Source::<Down<ToLink<Packet>>>::front(&self.ip) {
            Some(item) => Room::<Down<ToLink<Packet>>>::room_for(&self.link, item),
            None => Room::<Down<ToLink<Packet>>>::room(&self.link),
        }
    }

    /// Reads both wakes after a step.
    #[inline]
    fn read_wakes(&self, wakes: &mut Wakes) {
        wakes.link = self.link.wake();
        wakes.ip = self.ip.wake();
    }

    /// IP pulls from the link, when IP's own work is due or the link holds
    /// an item IP has room for. Whether IP did something.
    #[inline]
    fn up_to_ip(&mut self, now: Time, wakes: &mut Wakes) -> bool {
        if !Time::due(wakes.ip, now) && !self.link_offers() {
            return false;
        }
        let answer = SM::<Up<ToIp<Packet>>>::step(&mut self.ip, now, &mut self.link);
        self.read_wakes(wakes);
        busy(answer, now)
    }

    /// The link pulls from IP, when the link's own work is due or IP holds
    /// an item the link has room for. Whether the link did something.
    #[inline]
    fn down_to_link(&mut self, now: Time, wakes: &mut Wakes) -> bool {
        if !Time::due(wakes.link, now) && !self.ip_offers() {
            return false;
        }
        let answer = SM::<Down<ToLink<Packet>>>::step(&mut self.link, now, &mut self.ip);
        self.read_wakes(wakes);
        busy(answer, now)
    }

    /// After `entry` stepped on its inputs and answered `answer`: IP and the
    /// link pull from each other, each only when it has a reason, until
    /// neither has one, the pull away from `entry` first. `Some(now)` if any
    /// step did something, else the earlier wake.
    #[inline]
    fn settle(&mut self, now: Time, entry: Entry, answer: Option<Time>) -> Option<Time> {
        let mut did = busy(answer, now);
        // A step that did nothing answered its machine's wake, so that wake
        // is not read again.
        let mut wakes = match entry {
            Entry::Link => Wakes {
                link: if did { self.link.wake() } else { answer },
                ip: self.ip.wake(),
            },
            Entry::Ip => Wakes {
                link: self.link.wake(),
                ip: if did { self.ip.wake() } else { answer },
            },
        };
        loop {
            let moved = match entry {
                Entry::Link => {
                    let up = self.up_to_ip(now, &mut wakes);
                    up | self.down_to_link(now, &mut wakes)
                }
                Entry::Ip => {
                    let down = self.down_to_link(now, &mut wakes);
                    down | self.up_to_ip(now, &mut wakes)
                }
            };
            if !moved {
                break;
            }
            did = true;
        }
        if did {
            return Some(now);
        }
        Time::earliest(wakes.link, wakes.ip)
    }
}

/// From the transports: IP takes their requests, then the two settle.
impl SM<Down<Requests>> for Ethernet {
    #[inline]
    fn step<S: Source<Down<Requests>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let answer = SM::<Down<Requests>>::step(&mut self.ip, now, inputs);
        self.settle(now, Entry::Ip, answer)
    }
}

/// Upward: what IP hands the transports.
impl Source<Up<IpUp>> for Ethernet {
    #[inline]
    fn next(&mut self) -> Option<Up<IpUp>> {
        Source::<Up<IpUp>>::next(&mut self.ip)
    }

    #[inline]
    fn ready(&self) -> &[Up<IpUp>] {
        Source::<Up<IpUp>>::ready(&self.ip)
    }

    #[inline]
    fn skip(&mut self, n: usize) {
        Source::<Up<IpUp>>::skip(&mut self.ip, n);
    }

    #[inline]
    fn front(&self) -> Option<&Up<IpUp>> {
        Source::<Up<IpUp>>::front(&self.ip)
    }

    #[inline]
    fn discard(&mut self) {
        Source::<Up<IpUp>>::discard(&mut self.ip);
    }

    #[inline]
    fn octets(&self) -> (&[u8], &[u8]) {
        Source::<Up<IpUp>>::octets(&self.ip)
    }
}

impl Holds<Up<IpUp>> for Ethernet {
    #[inline]
    fn holds(&self) -> bool {
        Holds::<Up<IpUp>>::holds(&self.ip)
    }
}

/// An item that can pass between the link and IP is work that waits for
/// no moment, so the wake is then the first moment there is.
impl Wake for Ethernet {
    #[inline]
    fn wake(&self) -> Option<Time> {
        if self.link_offers() || self.ip_offers() {
            return Some(Time(0));
        }
        Time::earliest(self.link.wake(), self.ip.wake())
    }
}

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
        busy(self.step_below(now, &mut none), now)
    }

    /// Octets that are no Ethernet frame are dropped.
    fn receive(&mut self, now: Time, packet: Packet) {
        let Some(frame) = fictionet_engine_link::decode(packet) else {
            return;
        };
        let mut one = Moving(Some(Up(frame)));
        let _ = self.step_below(now, &mut one);
    }

    /// What IP sends reaches the link only when IP is stepped from above,
    /// so it is stepped on nothing first; each frame is then encoded into
    /// the device's buffer.
    fn transmit<D: Device + ?Sized>(
        &mut self,
        now: Time,
        timestamp: crate::time::Instant,
        device: &mut D,
    ) -> bool {
        if Holds::<Down<IpOutput>>::holds(&self.ip) {
            let mut none = Moving::<Down<Requests>>(None);
            let _ = SM::<Down<Requests>>::step(self, now, &mut none);
        }
        let mut sent = false;
        while Holds::<Down<Frame>>::holds(&self.link) {
            let Some(token) = device.transmit(timestamp) else {
                break;
            };
            let Some(Down(frame)) = Source::<Down<Frame>>::next(&mut self.link) else {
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
        Holds::<Down<Frame>>::holds(&self.link) || Holds::<Down<IpOutput>>::holds(&self.ip)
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

#[cfg(test)]
mod tests {
    use super::*;

    const OWN: [u8; 6] = [2, 0, 0, 0, 0, 1];
    const PEER: [u8; 6] = [2, 0, 0, 0, 0, 7];
    const OWN_IP: [u8; 4] = [192, 0, 2, 1];
    const PEER_IP: [u8; 4] = [192, 0, 2, 7];

    /// An ARP request from the peer for the station's address, broadcast
    /// (RFC 826 Packet format), its frame padded to 60 octets.
    fn request_frame() -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend([0xff; 6]);
        bytes.extend(PEER);
        bytes.extend([0x08, 0x06, 0, 1, 0x08, 0, 6, 4, 0, 1]);
        bytes.extend(PEER);
        bytes.extend(PEER_IP);
        bytes.extend([0; 6]);
        bytes.extend(OWN_IP);
        bytes.resize(60, 0);
        bytes
    }

    #[test]
    fn an_arp_request_for_the_station_is_answered_to_the_requester() {
        let mut link = link(OWN, &[u32::from_be_bytes(OWN_IP)], [7; 32]);
        let packet = Packets::thread()
            .copy_of(&request_frame())
            .expect("a free slot");
        let frame = fictionet_engine_link::decode(packet).expect("an Ethernet frame");
        let mut one = Moving(Some(Up(frame)));
        let _ = SM::<Up<Frame>>::step(&mut link, Time(0), &mut one);
        let Some(Down(reply)) = Source::<Down<Frame>>::next(&mut link) else {
            panic!("the station answers the request");
        };
        let mut out = [0u8; 60];
        let written = fictionet_engine_link::encode(&reply, &mut out);
        assert_eq!(written, Some(60));
        // RFC 826 Packet format: to the requester, from the station's own
        // address, of type ether_type$ADDRESS_RESOLUTION.
        assert_eq!(out[..6], PEER);
        assert_eq!(out[6..12], OWN);
        assert_eq!(out[12..14], [0x08, 0x06]);
        // A reply (ares_op$REPLY) from the station's pair to the requester's.
        assert_eq!(out[20..22], [0, 2]);
        assert_eq!(out[22..28], OWN);
        assert_eq!(out[28..32], OWN_IP);
        assert_eq!(out[32..38], PEER);
        assert_eq!(out[38..42], PEER_IP);
    }
}
