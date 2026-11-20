//! RFC 826 address resolution and RFC 1122 cache aging and flood control.

use crate::ArpAging;
use crate::engine::Link;
use crate::ordered::Rows;
use crate::types::*;

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Link<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    /// `LinkEngineSpec.arpAllowed`: one request per interval, RFC 1122 section 2.3.2.1.
    pub(crate) fn arp_allowed(&self, address: Ip4) -> bool {
        let mut at = 0;
        while at < self.last_arp.len() {
            let (key, sent) = *self.last_arp.get(at).expect("live ARP timestamp");
            if key == address {
                // A u64 clock plus a u64 interval is less than 2^65.
                return sent + u128::from(self.config.arp_request_interval) <= u128::from(self.now);
            }
            at += 1;
        }
        true
    }

    /// `LinkEngineSpec.markArp`: history survives cache removal, RFC 1122 section 2.3.2.1.
    pub(crate) fn mark_arp(&mut self, address: Ip4) {
        let stamp = (address, u128::from(self.now));
        let mut at = 0;
        while at < self.last_arp.len() {
            if self.last_arp.get(at).expect("live ARP timestamp").0 == address {
                self.last_arp.set(at, stamp);
                self.last_arp.move_to_end(at);
                return;
            }
            at += 1;
        }
        assert!(self.last_arp.push(stamp).is_ok());
    }

    /// `LinkEngineSpec.arpEntryUsable`: configured cache aging, RFC 1122 section 2.3.2.1.
    pub(crate) fn arp_entry_usable(&self, entry: &ArpEntry) -> bool {
        let aging = self.config.arp_aging;
        match aging {
            ArpAging::Timeout => u128::from(self.now) < entry.expires,
            ArpAging::Poll(_) | ArpAging::Advice => true,
        }
    }

    /// Cache-key lookup used by `receiveArp` and `validateArpEntry`, RFC 826 Packet Reception.
    fn arp_index(&self, address: Ip4) -> Option<usize> {
        let mut at = 0;
        while at < self.arp.len() {
            if self.arp.get(at).expect("live ARP entry").spa == address {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// `LinkEngineSpec.validateArpEntry`: timeout or unanswered validation, RFC 1122 section 2.3.2.1.
    pub(crate) fn validate_arp_entry(&mut self, address: Ip4, ipv4: &[Ip4]) {
        let Some(at) = self.arp_index(address) else {
            return;
        };
        let entry = self.arp.get(at).expect("live ARP entry").clone();
        if entry.expires > u128::from(self.now) {
            return;
        }
        let aging = self.config.arp_aging;
        match aging {
            ArpAging::Timeout => {
                let _ = self.arp.remove(at);
            }
            ArpAging::Advice => {}
            ArpAging::Poll(attempts) => self.validate_arp_poll(at, entry, attempts, ipv4),
        }
    }

    /// The poll branch of `validateArpEntry`, RFC 1122 section 2.3.2.1.
    fn validate_arp_poll(&mut self, at: usize, mut entry: ArpEntry, attempts: u64, ipv4: &[Ip4]) {
        if entry.polls >= attempts {
            let _ = self.arp.remove(at);
            return;
        }
        if !self.arp_allowed(entry.spa) {
            return;
        }
        if ipv4.is_empty() {
            let _ = self.arp.remove(at);
            return;
        }
        let source = ipv4[0];
        let request = self.arp_request(source, entry.spa);
        // polls < attempts <= u64::MAX, so the next count fits u64.
        entry.polls += 1;
        // A u64 clock plus a u64 interval is less than 2^65.
        entry.expires = u128::from(self.now) + u128::from(self.config.arp_poll_interval);
        let destination = entry.sha;
        let address = entry.spa;
        self.arp.set(at, entry);
        self.mark_arp(address);
        self.emit(Output::Arp(destination, request), false);
    }

    /// Request fields in `serviceArp` and `validateArpEntry`, RFC 826 Packet Generation.
    fn arp_request(&self, source: Ip4, destination: Ip4) -> ArpPacket {
        ArpPacket {
            hrd: 1,
            pro: 0x0800,
            op: 1,
            sha: self.config.mac,
            spa: source,
            tha: self.config.arp_request_hardware,
            tpa: destination,
        }
    }

    /// `LinkEngineSpec.serviceArp`: throttled broadcast resolution, RFC 826 Packet Generation.
    pub(crate) fn service_arp(&mut self, packet: &Packet4<B>) {
        if !self.arp_allowed(packet.destination) {
            return;
        }
        let request = self.arp_request(packet.source, packet.destination);
        self.mark_arp(packet.destination);
        self.emit(Output::Arp([255; 6], request), false);
    }

    /// Configured source membership in `send4` and `receiveArp`, RFC 826 Packet Reception.
    fn owns4(address: Ip4, ipv4: &[Ip4]) -> bool {
        let mut at = 0;
        while at < ipv4.len() {
            if ipv4[at] == address {
                return true;
            }
            at += 1;
        }
        false
    }

    /// `LinkEngineSpec.send4`: resolve IP's on-link next hop, RFC 1122 section 2.3.2.2.
    pub(crate) fn send4(&mut self, packet: Packet4<B>, ipv4: &[Ip4]) {
        // RFC 894: an IP datagram on an Ethernet is at most 1500 octets.
        if packet.datagram.len() > ETHERNET_MTU {
            self.emit(
                Output::PacketTooLarge(false, packet.datagram.len(), ETHERNET_MTU),
                false,
            );
            return;
        }
        if packet.destination == [255; 4]
            && (Self::owns4(packet.source, ipv4) || packet.source == [0; 4])
        {
            self.emit(Output::Ipv4([255; 6], packet), false);
            return;
        }
        if !Self::owns4(packet.source, ipv4) {
            return;
        }
        if let Some(at) = self.arp_index(packet.destination) {
            let entry = self.arp.get(at).expect("live ARP entry");
            let usable = self.arp_entry_usable(entry);
            let mac = entry.sha;
            if usable {
                self.emit(Output::Ipv4(mac, packet), false);
                return;
            }
        }
        self.retain_arp_packet(packet);
    }

    /// The per-destination grouping and keep-recent branch of `send4`, RFC 1122 section 2.3.2.2.
    fn retain_arp_packet(&mut self, packet: Packet4<B>) {
        let mut waiting: Rows<Packet4<B>, P> = Rows::new();
        let mut at = 0;
        while at < self.arp_pending.len() {
            if self
                .arp_pending
                .get(at)
                .expect("live waiting packet")
                .destination
                == packet.destination
            {
                let old = self.arp_pending.remove(at).expect("live waiting packet");
                assert!(waiting.push(old).is_ok());
            } else {
                at += 1;
            }
        }
        while waiting.len() as u64 >= self.config.arp_queue_capacity {
            let _ = waiting.remove(0);
        }
        self.service_arp(&packet);
        assert!(waiting.push(packet).is_ok());
        while !waiting.is_empty() {
            let old = waiting.remove(0).expect("live waiting packet");
            assert!(self.arp_pending.push(old).is_ok());
        }
    }

    /// The sender merge in `receiveArp`, RFC 826 Packet Reception.
    fn learn_arp(&mut self, packet: &ArpPacket) {
        // A u64 clock plus a u64 timeout is less than 2^65.
        let entry = ArpEntry {
            spa: packet.spa,
            sha: packet.sha,
            expires: u128::from(self.now) + u128::from(self.config.arp_timeout),
            polls: 0,
        };
        if let Some(at) = self.arp_index(packet.spa) {
            self.arp.set(at, entry);
            self.arp.move_to_end(at);
        } else {
            assert!(self.arp.push(entry).is_ok());
        }
    }

    /// `LinkEngineSpec.receiveArp`: merge before target/opcode tests, RFC 826 Packet Reception.
    pub(crate) fn receive_arp(&mut self, packet: &ArpPacket, ipv4: &[Ip4]) {
        if ipv4.is_empty() || packet.hrd != 1 || packet.pro != 0x0800 {
            return;
        }
        let merge = self.arp_index(packet.spa).is_some();
        let targeted = Self::owns4(packet.tpa, ipv4);
        if merge || targeted {
            self.learn_arp(packet);
            self.release_arp_waiting(packet.spa, packet.sha);
        }
        if !targeted || packet.op != 1 {
            return;
        }
        let reply = ArpPacket {
            op: 2,
            sha: self.config.mac,
            spa: packet.tpa,
            tha: packet.sha,
            tpa: packet.spa,
            ..*packet
        };
        self.emit(Output::Arp(packet.sha, reply), false);
    }

    /// Waiting-packet release before the `receiveArp` reply, RFC 1122 section 2.3.2.2.
    fn release_arp_waiting(&mut self, address: Ip4, mac: Mac) {
        let mut at = 0;
        while at < self.arp_pending.len() {
            if self
                .arp_pending
                .get(at)
                .expect("live waiting packet")
                .destination
                == address
            {
                let packet = self.arp_pending.remove(at).expect("live waiting packet");
                self.emit(Output::Ipv4(mac, packet), false);
            } else {
                at += 1;
            }
        }
    }

    /// `LinkEngineSpec.failArp`: advice invalidates and returns pending packets, RFC 1122 section 2.3.2.1.
    pub(crate) fn fail_arp(&mut self, address: Ip4) {
        if let Some(at) = self.arp_index(address) {
            let _ = self.arp.remove(at);
        }
        let mut at = 0;
        while at < self.arp_pending.len() {
            if self
                .arp_pending
                .get(at)
                .expect("live waiting packet")
                .destination
                == address
            {
                let packet = self.arp_pending.remove(at).expect("live waiting packet");
                self.emit(Output::Unresolved4(packet), false);
            } else {
                at += 1;
            }
        }
    }
}
