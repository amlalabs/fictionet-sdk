//! Fused right-associated transmit planning and emission for [`Stack`].
//!
//! All transmit methods read the stack's single clamped millisecond clock
//! (`self.last_now`), updated exclusively by [`Stack::advance_clock`]. Each
//! `prepare_*` call resolves IP headers, MTU checks, and Ethernet MAC
//! addresses once per frame, returning a compact `Copy` plan without closures
//! so Aeneas translates the entire transmit path cleanly and LLVM inlines it
//! into the facade's device-token loop with zero overhead.

use fictionet_core::Address;
use fictionet_core::layer::{Header, Layer, Rows, Sending, Takes};
use fictionet_interface_datagrams::{IpSend, SendRefusal};
use fictionet_interface_packets::Frame;
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::{Memory as TcpMemory, Prepared, Tcp, ToIp};
use fictionet_layer_udp::{Memory as UdpMemory, Udp};
use fictionet_proto_udp::datagram::{
    self as udp_datagram, Addresses as UdpAddresses, Checksum as UdpChecksum,
};

use crate::Stack;

/// A prepared link-layer frame (ARP or Neighbor Discovery).
#[derive(Clone, Copy, Debug)]
pub struct LinkPlan {
    /// Octets written by the link layer.
    pub len: usize,
    /// Total frame buffer length (zero-padded if `len < frame_len`).
    pub frame_len: usize,
}

/// A prepared IP-layer packet (ICMP echo / error) wrapped by the link layer.
#[derive(Clone, Copy, Debug)]
pub struct IpOnlyPlan {
    /// Link header length (`0` on IP medium, `14` on Ethernet).
    pub link_len: usize,
    /// End offset of the IP packet (`link_len + ip_len`).
    pub total: usize,
    /// Total frame buffer length (`max(total, min_frame)`).
    pub frame_len: usize,
    /// Link request used when wrapping the IP packet.
    pub request: Frame<u32>,
}

/// Next step when draining IP-owed packets.
#[derive(Clone, Copy, Debug)]
pub enum IpStep {
    /// Emit this IP packet wrapped by link.
    Emit(IpOnlyPlan),
    /// Link resolution queued a link frame; drain link first.
    DrainLink,
}

/// A prepared transport frame over a bare IP link (no Ethernet header).
#[derive(Clone, Copy, Debug)]
pub struct IpPlan {
    /// IP header length.
    pub hdr_len: usize,
    /// Total frame length (`hdr_len + payload_len`).
    pub total: usize,
    /// IP send request for wrapping.
    pub request: ToIp,
}

/// A prepared transport frame over Ethernet with the destination MAC resolved.
#[derive(Clone, Copy, Debug)]
pub struct EthPlan {
    /// Combined Ethernet + IP header length (`HEADER + ip_hdr.len`).
    pub hdr_len: usize,
    /// Total unpadded frame length (`hdr_len + payload_len`).
    pub total: usize,
    /// Total frame buffer length (`max(total, MIN_FRAME)`).
    pub frame_len: usize,
    /// Resolved destination MAC address.
    pub mac: [u8; 6],
    /// IP send request for wrapping.
    pub ip_request: ToIp,
    /// Link request for wrapping (`EtherType` and IPv6 NUD update).
    pub link_request: Frame<u32>,
}

/// Next bare-IP transmit step for TCP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum TcpIpStep {
    /// No TCP segment ready to transmit now.
    None,
    /// A refusal (`Sending::Never`) was handled; retry for the next segment.
    Retry,
    /// Emit a TCP segment on a bare IP medium.
    Emit(IpPlan),
}

/// Next Ethernet transmit step for TCP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum TcpEthStep {
    /// No TCP segment ready to transmit now.
    None,
    /// A refusal or oversized segment was handled; retry for the next segment.
    Retry,
    /// Link resolution queued an ARP/ND frame (or deferred a row); drain link and retry.
    DrainLink,
    /// Emit a TCP segment on Ethernet with MAC resolved.
    Emit(EthPlan),
}

/// Next bare-IP transmit step for UDP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum UdpIpStep {
    /// No UDP datagram ready to transmit now.
    None,
    /// A refusal (`Sending::Never`) was handled; retry for the next datagram.
    Retry,
    /// Emit a UDP datagram on a bare IP medium.
    Emit(IpPlan),
}

/// Next Ethernet transmit step for UDP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum UdpEthStep {
    /// No UDP datagram ready to transmit now.
    None,
    /// A refusal or oversized datagram was handled; retry for the next datagram.
    Retry,
    /// Link resolution queued an ARP/ND frame; drain link and retry.
    DrainLink,
    /// Emit a UDP datagram on Ethernet with MAC resolved.
    Emit(EthPlan),
}

/// A prepared raw UDP datagram (used for auxiliary DNS queries).
#[derive(Clone, Copy, Debug)]
pub struct RawUdpPlan {
    /// Link header length (`0` on IP medium, `14` on Ethernet).
    pub link_len: usize,
    /// Combined link + IP header length.
    pub hdr_len: usize,
    /// Total unpadded frame length (`hdr_len + udp_len`).
    pub total: usize,
    /// Total frame buffer length (`max(total, min_frame)`).
    pub frame_len: usize,
    /// Resolved destination MAC (ignored when `link_len == 0`).
    pub mac: [u8; 6],
    /// IP send request for wrapping.
    pub to_ip: IpSend<u32, ()>,
    /// Link request for wrapping (ignored when `link_len == 0`).
    pub link_request: Frame<u32>,
}

/// Outcome of preparing a raw UDP datagram over IP and link.
#[derive(Clone, Copy, Debug)]
pub enum RawUdpStep {
    /// Emit the datagram using the returned plan.
    Emit(RawUdpPlan),
    /// Drop the datagram (unsendable or oversized).
    Drop,
    /// Wait for later resolution (no link frame queued).
    Wait,
    /// Drain queued ARP/ND link frames and retry.
    DrainLink,
}

/// Drains any pending UDP send errors produced by `udp.unsent`.
fn drain_udp_pulls<M: UdpMemory>(udp: &mut Udp<M>, now: u64) {
    let mut active = true;
    while active {
        let pending = udp.send_error;
        match pending {
            Some(_) => {
                let _ = udp.pull(now);
            }
            None => active = false,
        }
    }
}

impl Stack {
    /// Whether the link layer currently owes one or more ready frames.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn has_link_owed(&self) -> bool {
        (self.link.owed_len > 0) && (self.link.ready_owed_offset() < self.link.owed_len)
    }

    /// Whether Ethernet link frames or link timers need draining at
    /// `self.last_now` (assuming the link clock has been advanced to
    /// `self.last_now` via [`Stack::advance_link_now`]).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "hot-path link timer check in egress_loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn needs_link_drain(&self) -> bool {
        (self.link.owed_len > 0) | (self.last_now >= self.link_due)
    }

    /// Advances the Ethernet link clock to `self.last_now` and returns whether
    /// link frames or link timers need draining.
    #[allow(
        clippy::inline_always,
        reason = "hot-path link timer check in egress_loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn advance_link_needs_drain(&mut self) -> bool {
        let now = self.last_now;
        self.link.advance(now);
        (self.link.owed_len > 0) | (now >= self.link_due)
    }

    /// Whether the IP layer has queued ICMP messages, expired reassembly slots,
    /// or an expired `want_wake` timer at `self.last_now`.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "hot-path ICMP and reassembly check in egress_loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn needs_ip_drain(&self) -> bool {
        let now = self.last_now;
        (self.ip.host.icmp.len > 0)
            | (self.ip.reasm.wake() <= now)
            | (self.ip.host.want_wake <= now)
    }

    /// Whether the IP layer currently has queued ICMP messages to send.
    #[must_use]
    #[inline]
    pub const fn has_ip_owed(&self) -> bool {
        self.ip.host.icmp.len > 0
    }

    /// Prepares the next link-layer frame (ARP / Neighbor Discovery) to send
    /// and drains any upward link notices produced by link timers.
    pub fn prepare_link(&mut self) -> Option<LinkPlan> {
        let now = self.last_now;
        let next = self.link.prepare(now);
        if self.link.owed_up_len > 0 {
            self.drain_link_up();
        }
        self.sync_link_due();
        let Some(next) = next else {
            return None;
        };
        let frame_len = if next.len < next.least {
            next.least
        } else {
            next.len
        };
        Some(LinkPlan {
            len: next.len,
            frame_len,
        })
    }

    /// Emits a prepared link-layer frame into `out`, zero-padding any tail up
    /// to `plan.frame_len`.
    pub fn emit_link(&mut self, plan: &LinkPlan, out: &mut [u8]) {
        let now = self.last_now;
        if (plan.len <= plan.frame_len) & (plan.frame_len <= out.len()) {
            self.link.emit(now, &mut out[..plan.len]);
            if plan.len < plan.frame_len {
                out[plan.len..plan.frame_len].fill(0);
            }
            self.sync_link_due();
        }
    }

    /// Prepares the next IP-layer packet (ICMP echo / error) wrapped by link.
    pub fn prepare_ip(&mut self) -> Option<IpStep> {
        let now = self.last_now;
        let link = &mut self.link;
        let ip = &mut self.ip;
        let mut result = None;
        let mut done = false;
        while !done {
            match ip.prepare(now) {
                None => done = true,
                Some(unit) => match link.header(&unit.requested) {
                    Sending::Now(link_hdr) => {
                        let total = link_hdr.len + unit.len;
                        let frame_len = if total < link_hdr.least {
                            link_hdr.least
                        } else {
                            total
                        };
                        result = Some(IpStep::Emit(IpOnlyPlan {
                            link_len: link_hdr.len,
                            total,
                            frame_len,
                            request: unit.requested,
                        }));
                        done = true;
                    }
                    Sending::Later => {
                        link.want(now, &unit.requested);
                        result = Some(IpStep::DrainLink);
                        done = true;
                    }
                    Sending::Never(why) => {
                        ip.unsent(now, why);
                    }
                },
            }
        }
        self.sync_link_due();
        result
    }

    /// Emits a prepared IP-layer packet and wraps it with the link header.
    pub fn emit_ip(&mut self, plan: &IpOnlyPlan, out: &mut [u8]) {
        let now = self.last_now;
        if (plan.link_len <= plan.total)
            & (plan.total <= plan.frame_len)
            & (plan.frame_len <= out.len())
        {
            self.ip.emit(now, &mut out[plan.link_len..plan.total]);
            self.link.wrap(now, &plan.request, &mut out[..plan.total]);
            if plan.total < plan.frame_len {
                out[plan.total..plan.frame_len].fill(0);
            }
            self.sync_link_due();
        }
    }

    /// Drains any pending negative delivery-problem advice (`ADVISE_DELIVPROB`,
    /// RFC 9293 §3.8.3 (b)) queued by TCP into the stack's IP/link layer hook.
    #[cold]
    #[inline(never)]
    pub fn drain_tcp_advice<M: TcpMemory>(&mut self, tcp: &mut Tcp<M>) {
        let mut limit = tcp.rows.count().saturating_add(1);
        while limit > 0 {
            if tcp.take_negative_advice().is_some() {
                self.negative_advice_count = self.negative_advice_count.saturating_add(1);
                limit -= 1;
            } else {
                limit = 0;
            }
        }
    }

    /// Prepares one TCP segment on a bare IP medium (single straight-line step).
    #[allow(
        clippy::inline_always,
        reason = "inlining into egress_loop keeps IP-medium TCP TX fused with zero spills"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn prepare_tcp_ip<M: TcpMemory>(&mut self, tcp: &mut Tcp<M>) -> TcpIpStep {
        let now = self.last_now;
        let Some(unit) = tcp.prepare(now) else {
            return TcpIpStep::None;
        };
        match self.ip.header(&unit.requested) {
            Sending::Now(ip_hdr) => {
                let hdr_len = ip_hdr.len;
                TcpIpStep::Emit(IpPlan {
                    hdr_len,
                    total: hdr_len + unit.len,
                    request: unit.requested,
                })
            }
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                tcp.deferred(now);
                TcpIpStep::None
            }
            Sending::Never(why) => {
                tcp.unsent(now, why);
                TcpIpStep::Retry
            }
        }
    }

    /// Emits a prepared TCP segment over a bare IP medium into `out`.
    #[allow(
        clippy::inline_always,
        reason = "inlining into tx.consume keeps IP-medium TCP emission fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn emit_tcp_ip<M: TcpMemory>(&mut self, tcp: &mut Tcp<M>, plan: &IpPlan, out: &mut [u8]) {
        let now = self.last_now;
        if plan.hdr_len <= plan.total && plan.total <= out.len() {
            tcp.emit(now, &mut out[plan.hdr_len..plan.total]);
            self.ip.wrap(now, &plan.request, &mut out[..plan.total]);
            if tcp.advice_owed {
                self.drain_tcp_advice(tcp);
            }
        }
    }

    /// Prepares one TCP segment over Ethernet (single straight-line step).
    #[allow(
        clippy::inline_always,
        reason = "inlining into egress_loop keeps Ethernet TCP TX fused with zero spills"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn prepare_tcp_eth<M: TcpMemory>(&mut self, tcp: &mut Tcp<M>) -> TcpEthStep {
        let now = self.last_now;
        let Some(unit) = tcp.prepare(now) else {
            return TcpEthStep::None;
        };
        let ip_hdr = match self.ip.header(&unit.requested) {
            Sending::Now(hdr) => hdr,
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                tcp.deferred(now);
                return TcpEthStep::None;
            }
            Sending::Never(why) => {
                tcp.unsent(now, why);
                return TcpEthStep::Retry;
            }
        };
        if ip_hdr.requested.bytes > fictionet_layer_link::MTU {
            tcp.unsent(now, SendRefusal::TooLarge);
            return TcpEthStep::Retry;
        }
        if let Some(mac) = self.link.destination(&ip_hdr.requested.next_hop) {
            let hdr_len = fictionet_layer_link::HEADER + ip_hdr.len;
            let total = hdr_len + unit.len;
            let min_frame = fictionet_layer_link::MIN_FRAME;
            let frame_len = if total < min_frame { min_frame } else { total };
            return TcpEthStep::Emit(EthPlan {
                hdr_len,
                total,
                frame_len,
                mac,
                ip_request: unit.requested,
                link_request: ip_hdr.requested,
            });
        }
        let hop = ip_hdr.requested.next_hop;
        if matches!(hop, Address::V4(_)) & (self.link.addresses_len == 0) {
            tcp.unsent(now, SendRefusal::LocalNetwork);
            return TcpEthStep::Retry;
        }
        self.link.want(now, &ip_hdr.requested);
        if self.defer_tcp_eth(tcp, now) {
            TcpEthStep::DrainLink
        } else {
            TcpEthStep::None
        }
    }

    /// Cold tail of [`Self::prepare_tcp_eth`] after `link.want`: marks the
    /// prepared TCP segment deferred and returns whether to drain link / retry.
    #[cold]
    #[inline(never)]
    fn defer_tcp_eth<M: TcpMemory>(&mut self, tcp: &mut Tcp<M>, now: u64) -> bool {
        self.sync_link_due();
        let was_row = matches!(tcp.prepared, Prepared::Row(_));
        tcp.deferred(now);
        was_row | (self.link.owed_len > 0)
    }

    /// Emits a prepared TCP segment over Ethernet into `out`, zero-padding any
    /// tail shorter than `MIN_FRAME`.
    #[allow(
        clippy::inline_always,
        reason = "inlining into tx.consume keeps Ethernet TCP emission fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn emit_tcp_eth<M: TcpMemory>(&mut self, tcp: &mut Tcp<M>, plan: &EthPlan, out: &mut [u8]) {
        let now = self.last_now;
        let link_len = fictionet_layer_link::HEADER;
        let hdr_len = plan.hdr_len;
        let total = plan.total;
        let frame_len = plan.frame_len;
        if (link_len <= hdr_len)
            & (hdr_len <= total)
            & (total <= frame_len)
            & (frame_len <= out.len())
        {
            let out = &mut out[..frame_len];
            tcp.emit(now, &mut out[hdr_len..total]);
            self.ip
                .wrap(now, &plan.ip_request, &mut out[link_len..total]);
            let hop = plan.link_request.next_hop;
            match hop {
                Address::V4(_) => {
                    out[0..6].copy_from_slice(&plan.mac);
                    out[6..12].copy_from_slice(&self.link.address);
                    out[12..14].copy_from_slice(&[0x08, 0x00]);
                }
                Address::V6(_) => {
                    self.link
                        .wrap_resolved(now, &plan.link_request, plan.mac, &mut out[..total]);
                    self.sync_link_due();
                }
            }
            if total < out.len() {
                out[total..].fill(0);
            }
            if tcp.advice_owed {
                self.drain_tcp_advice(tcp);
            }
        }
    }

    /// Prepares one UDP datagram on a bare IP medium (single straight-line step).
    #[allow(
        clippy::inline_always,
        reason = "inlining into drain_udp_tx keeps IP-medium UDP TX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn prepare_udp_ip<M: UdpMemory>(&mut self, udp: &mut Udp<M>) -> UdpIpStep {
        let now = self.last_now;
        let Some(unit) = udp.prepare(now) else {
            return UdpIpStep::None;
        };
        match self.ip.header(&unit.requested) {
            Sending::Now(ip_hdr) => {
                let hdr_len = ip_hdr.len;
                UdpIpStep::Emit(IpPlan {
                    hdr_len,
                    total: hdr_len + unit.len,
                    request: unit.requested,
                })
            }
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                udp.deferred(now);
                UdpIpStep::None
            }
            Sending::Never(why) => {
                udp.unsent(now, why);
                drain_udp_pulls(udp, now);
                UdpIpStep::Retry
            }
        }
    }

    /// Emits a prepared UDP datagram over a bare IP medium into `out`.
    #[allow(
        clippy::inline_always,
        reason = "inlining into tx.consume keeps IP-medium UDP emission fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn emit_udp_ip<M: UdpMemory>(&mut self, udp: &mut Udp<M>, plan: &IpPlan, out: &mut [u8]) {
        let now = self.last_now;
        if plan.hdr_len <= plan.total && plan.total <= out.len() {
            udp.emit(now, &mut out[plan.hdr_len..plan.total]);
            self.ip.wrap(now, &plan.request, &mut out[..plan.total]);
        }
    }

    /// Prepares one UDP datagram over Ethernet (single straight-line step).
    #[allow(
        clippy::inline_always,
        reason = "inlining into drain_udp_tx keeps Ethernet UDP TX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn prepare_udp_eth<M: UdpMemory>(&mut self, udp: &mut Udp<M>) -> UdpEthStep {
        let now = self.last_now;
        let prepared = match udp.prepare(now) {
            Some(unit) => Some(unit),
            None => self.prepare_udp_after_link_failure(udp, now),
        };
        let Some(unit) = prepared else {
            return UdpEthStep::None;
        };
        let ip_hdr = match self.ip.header(&unit.requested) {
            Sending::Now(hdr) => hdr,
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                udp.deferred(now);
                return UdpEthStep::None;
            }
            Sending::Never(why) => {
                udp.unsent(now, why);
                drain_udp_pulls(udp, now);
                return UdpEthStep::Retry;
            }
        };
        if ip_hdr.requested.bytes > fictionet_layer_link::MTU {
            udp.unsent(now, SendRefusal::TooLarge);
            drain_udp_pulls(udp, now);
            return UdpEthStep::Retry;
        }
        if let Some(mac) = self.link.destination(&ip_hdr.requested.next_hop) {
            let hdr_len = fictionet_layer_link::HEADER + ip_hdr.len;
            let total = hdr_len + unit.len;
            let min_frame = fictionet_layer_link::MIN_FRAME;
            let frame_len = if total < min_frame { min_frame } else { total };
            return UdpEthStep::Emit(EthPlan {
                hdr_len,
                total,
                frame_len,
                mac,
                ip_request: unit.requested,
                link_request: ip_hdr.requested,
            });
        }
        self.prepare_udp_unresolved_eth(udp, now, &ip_hdr.requested)
    }

    /// Consumes the notice after ordinary sender selection found no work.
    #[cold]
    #[inline(never)]
    fn prepare_udp_after_link_failure<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
    ) -> Option<Header<fictionet_layer_udp::ToIp>> {
        if !self.link_failed {
            return None;
        }
        self.link_failed = false;
        if udp.deferred_at == u64::MAX {
            return None;
        }
        udp.unblocked();
        udp.prepare(now)
    }

    /// Refuses a datagram whose next hop failed resolution. Otherwise asks
    /// the link to resolve the hop and defers the chosen socket.
    #[cold]
    #[inline(never)]
    fn prepare_udp_unresolved_eth<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
        request: &Frame<u32>,
    ) -> UdpEthStep {
        let hop = request.next_hop;
        if self.link.resolution_failed(hop)
            || (matches!(hop, Address::V4(_)) && self.link.addresses_len == 0)
        {
            udp.unsent(now, SendRefusal::LocalNetwork);
            drain_udp_pulls(udp, now);
            return UdpEthStep::Retry;
        }
        self.link.want(now, request);
        self.sync_link_due();
        let was_chosen = udp.chosen != usize::MAX;
        udp.deferred(now);
        if was_chosen | (self.link.owed_len > 0) {
            UdpEthStep::DrainLink
        } else {
            UdpEthStep::None
        }
    }

    /// Emits a prepared UDP datagram over Ethernet into `out`, zero-padding
    /// any tail shorter than `MIN_FRAME`.
    #[allow(
        clippy::inline_always,
        reason = "inlining into tx.consume keeps Ethernet UDP emission fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn emit_udp_eth<M: UdpMemory>(&mut self, udp: &mut Udp<M>, plan: &EthPlan, out: &mut [u8]) {
        let now = self.last_now;
        let link_len = fictionet_layer_link::HEADER;
        let hdr_len = plan.hdr_len;
        let total = plan.total;
        let frame_len = plan.frame_len;
        if (link_len <= hdr_len)
            & (hdr_len <= total)
            & (total <= frame_len)
            & (frame_len <= out.len())
        {
            udp.emit(now, &mut out[hdr_len..total]);
            self.ip
                .wrap(now, &plan.ip_request, &mut out[link_len..total]);
            self.link
                .wrap_resolved(now, &plan.link_request, plan.mac, &mut out[..total]);
            if matches!(plan.link_request.next_hop, Address::V6(_)) {
                self.sync_link_due();
            }
            if total < frame_len {
                out[total..frame_len].fill(0);
            }
        }
    }

    /// Prepares a raw UDP datagram (e.g. an auxiliary DNS query) for IP and
    /// link framing.
    pub fn prepare_raw_udp(&mut self, to_ip: IpSend<u32, ()>, udp_len: usize) -> RawUdpStep {
        let now = self.last_now;
        let link = &mut self.link;
        let ip = &mut self.ip;
        let ip_hdr = match ip.header(&to_ip) {
            Sending::Now(hdr) => hdr,
            Sending::Later => {
                ip.want(now, &to_ip);
                return RawUdpStep::Wait;
            }
            Sending::Never(_) => return RawUdpStep::Drop,
        };
        let medium = link.medium;
        if matches!(medium, LinkMedium::Ip) {
            let hdr_len = ip_hdr.len;
            let total = hdr_len + udp_len;
            return RawUdpStep::Emit(RawUdpPlan {
                link_len: 0,
                hdr_len,
                total,
                frame_len: total,
                mac: [0; 6],
                to_ip,
                link_request: ip_hdr.requested,
            });
        }
        if ip_hdr.requested.bytes > fictionet_layer_link::MTU {
            return RawUdpStep::Drop;
        }
        let Some(mac) = link.destination(&ip_hdr.requested.next_hop) else {
            let hop = ip_hdr.requested.next_hop;
            if matches!(hop, Address::V4(_)) & (link.addresses_len == 0) {
                return RawUdpStep::Drop;
            }
            link.want(now, &ip_hdr.requested);
            let owed = link.owed_len > 0;
            self.sync_link_due();
            if owed {
                return RawUdpStep::DrainLink;
            }
            return RawUdpStep::Wait;
        };
        let link_len = fictionet_layer_link::HEADER;
        let hdr_len = link_len + ip_hdr.len;
        let total = hdr_len + udp_len;
        let min_frame = fictionet_layer_link::MIN_FRAME;
        let frame_len = if total < min_frame { min_frame } else { total };
        RawUdpStep::Emit(RawUdpPlan {
            link_len,
            hdr_len,
            total,
            frame_len,
            mac,
            to_ip,
            link_request: ip_hdr.requested,
        })
    }

    /// Writes a prepared raw UDP datagram (payload + UDP header + IP header +
    /// optional Ethernet header and zero-padding) into `out`.
    pub fn emit_raw_udp(
        &mut self,
        plan: &RawUdpPlan,
        local_port: u16,
        remote_port: u16,
        payload: &[u8],
        out: &mut [u8],
    ) {
        let now = self.last_now;
        let udp_addrs = match (plan.to_ip.source, plan.to_ip.destination) {
            (Address::V4(source), Address::V4(destination)) => UdpAddresses::V4 {
                source,
                destination,
            },
            (Address::V6(source), Address::V6(destination)) => UdpAddresses::V6 {
                source,
                destination,
            },
            _ => return,
        };
        let payload_start = plan.hdr_len + fictionet_layer_udp::HEADER;
        if (plan.link_len <= plan.hdr_len)
            & (payload_start <= plan.total)
            & (plan.total <= plan.frame_len)
            & (plan.frame_len <= out.len())
            & (plan.total - payload_start == payload.len())
        {
            out[payload_start..plan.total].copy_from_slice(payload);
            let _ = udp_datagram::write(
                &udp_addrs,
                local_port,
                remote_port,
                UdpChecksum::Computed,
                &mut out[plan.hdr_len..plan.total],
            );
            self.ip
                .wrap(now, &plan.to_ip, &mut out[plan.link_len..plan.total]);
            if plan.link_len > 0 {
                self.link
                    .wrap_resolved(now, &plan.link_request, plan.mac, &mut out[..plan.total]);
                if plan.total < plan.frame_len {
                    out[plan.total..plan.frame_len].fill(0);
                }
                self.sync_link_due();
            }
        }
    }
}
