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
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_packets::Frame;
use fictionet_layer_ip::{
    FRAGMENT_OFFSET_UNIT, FRAGMENT6_LEN, HEADER4, HEADER6, Memory as IpMemory, SourceFragment,
};
use fictionet_layer_tcp::{Memory as TcpMemory, Prepared, Tcp, ToIp};
use fictionet_layer_udp::{Memory as UdpMemory, SendProgress, Udp};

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
    /// A row was deferred or a refusal handled. Try the next segment.
    Retry,
    /// Emit a TCP segment on a bare IP medium.
    Emit(IpPlan),
}

/// Next Ethernet transmit step for TCP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum TcpEthStep {
    /// No TCP segment ready to transmit now.
    None,
    /// A row was deferred or a refusal handled. Try the next segment.
    Retry,
    /// Link resolution queued an ARP/ND frame (or deferred a row); drain link and retry.
    DrainLink,
    /// Emit a TCP segment on Ethernet with MAC resolved.
    Emit(EthPlan),
}

/// A prepared UDP packet or fragment on a bare IP link.
#[derive(Clone, Copy, Debug)]
pub struct UdpIpPlan {
    /// IP header length, including any Fragment header.
    hdr_len: usize,
    /// Total IP packet length.
    pub total: usize,
    request: ToIp,
    part: Part,
}

/// Which part of its datagram a planned UDP packet carries. A fragment's
/// identification and offset are the queue's ([`Udp::send_progress`]), or
/// for the first fragment IP's next identification and offset zero; emit
/// reads them there, so the plan stays small.
#[derive(Clone, Copy, Debug)]
enum Part {
    /// The whole datagram.
    Whole,
    /// A fragment that another follows.
    Fragment,
    /// The datagram's last fragment.
    LastFragment,
}

/// A prepared UDP packet or fragment over Ethernet.
#[derive(Clone, Copy, Debug)]
pub struct UdpEthPlan {
    ip: UdpIpPlan,
    /// Total frame buffer length, including Ethernet padding.
    pub frame_len: usize,
    mac: [u8; 6],
    link_request: Frame<u32>,
}

/// Next bare-IP transmit step for UDP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum UdpIpStep {
    /// No UDP datagram ready to transmit now.
    None,
    /// A refusal (`Sending::Never`) was handled; retry for the next datagram.
    Retry,
    /// Emit a UDP datagram on a bare IP medium.
    Emit(UdpIpPlan),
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
    Emit(UdpEthPlan),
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

impl<A: IpMemory, L: fictionet_layer_link::Memory> Stack<A, L> {
    /// Whether the link layer currently owes one or more frames.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub const fn has_link_owed(&self) -> bool {
        self.link.owed_len > 0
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

    /// Whether the IP layer currently has queued ICMP messages to send that
    /// are not waiting for the link to resolve the first one's next hop.
    #[must_use]
    #[inline]
    pub fn has_ip_owed(&self) -> bool {
        (self.ip.host.icmp.len > 0) && !self.ip_head_waits_on_link()
    }

    /// Whether the first ICMP message IP owes waits on the link: the link
    /// answers [`Sending::Later`] for it, address resolution for its next
    /// hop is under way (the link asked for it when it answered `Later`
    /// before), and a link timer is set to answer it. Until that timer, a
    /// reply or a failure, nothing about the message can change, so it
    /// asks for no poll at once and holds back no other sending.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn ip_head_waits_on_link(&self) -> bool {
        let Some(head) = self.ip.host.icmp.front() else {
            return false;
        };
        if self.link.wake() == u64::MAX {
            return false;
        }
        match self.link.header(&head.requested) {
            Sending::Later => self.link.resolving(head.requested.next_hop),
            Sending::Now(_) | Sending::Never(_) => false,
        }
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

    /// IP refused the TCP segment to `destination` with `why`. A segment
    /// larger than the path to its destination goes to TCP with the path's
    /// MTU, so TCP cuts the segment to it (RFC 1191 section 6.4, RFC 8201
    /// section 5.4); any other refusal is TCP's `unsent`.
    #[cold]
    #[inline(never)]
    fn tcp_unsent<M: TcpMemory>(
        &self,
        tcp: &mut Tcp<M>,
        now: u64,
        why: SendRefusal,
        destination: Address,
    ) {
        if matches!(why, SendRefusal::TooLarge) {
            tcp.too_large_chosen(now, self.path_mtu(&destination));
        } else {
            tcp.unsent(now, why);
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
                let was_row = matches!(tcp.prepared, Prepared::Row(_));
                tcp.deferred(now);
                if was_row {
                    TcpIpStep::Retry
                } else {
                    TcpIpStep::None
                }
            }
            Sending::Never(why) => {
                self.tcp_unsent(tcp, now, why, unit.requested.destination);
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
                let was_row = matches!(tcp.prepared, Prepared::Row(_));
                tcp.deferred(now);
                return if was_row {
                    TcpEthStep::Retry
                } else {
                    TcpEthStep::None
                };
            }
            Sending::Never(why) => {
                self.tcp_unsent(tcp, now, why, unit.requested.destination);
                return TcpEthStep::Retry;
            }
        };
        if ip_hdr.requested.bytes > self.link.mtu_for(&ip_hdr.requested.next_hop) {
            tcp.unsent(now, SendRefusal::TooLarge);
            return TcpEthStep::Retry;
        }
        if let Some(mac) = self.link.destination_for_send(&ip_hdr.requested.next_hop) {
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

    #[cold]
    fn udp_fragment(
        &self,
        unit: &Header<ToIp>,
        progress: Option<SendProgress>,
        link_mtu: u32,
    ) -> Sending<(UdpIpPlan, Frame<u32>), SendRefusal> {
        let request = unit.requested;
        let (base_len, extension_len) = match request.destination {
            Address::V4(_) if request.dont_fragment => {
                return Sending::Never(SendRefusal::TooLarge);
            }
            Address::V4(_) => (HEADER4, 0),
            Address::V6(_) => (HEADER6, FRAGMENT6_LEN),
        };
        let fragment = match progress {
            Some(part) if part.source == request.source => part,
            Some(_) => return Sending::Never(SendRefusal::Arguments),
            None => SendProgress {
                identification: self.ip.host.identification,
                offset: 0,
                source: request.source,
            },
        };
        let hdr_len = base_len + extension_len;
        let mtu = self.path_mtu(&request.destination).min(link_mtu) as usize;
        let room = mtu.saturating_sub(hdr_len);
        let remaining = unit.len - fragment.offset;
        let more = remaining > room;
        let count = if more {
            room & !(FRAGMENT_OFFSET_UNIT - 1)
        } else {
            remaining
        };
        if count == 0 || (fragment.offset == 0 && count < fictionet_layer_udp::HEADER) {
            return Sending::Never(SendRefusal::TooLarge);
        }
        let sized_request = ToIp {
            payload: (extension_len + count) as u32,
            ..request
        };
        match self.ip.header(&sized_request) {
            Sending::Now(hdr) => Sending::Now(Header {
                len: hdr_len,
                requested: (
                    UdpIpPlan {
                        hdr_len,
                        total: hdr_len + count,
                        request,
                        part: if more {
                            Part::Fragment
                        } else {
                            Part::LastFragment
                        },
                    },
                    hdr.requested,
                ),
                least: 0,
            }),
            Sending::Later => Sending::Later,
            Sending::Never(why) => Sending::Never(why),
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
        if udp.send_progress().is_some() {
            return self.prepare_udp_ip_fragment(udp, now, unit);
        }
        // A bare IP link sets no MTU of its own: a datagram IP takes goes
        // whole, and only one IP refuses as too large is fragmented.
        match self.ip.header(&unit.requested) {
            Sending::Now(hdr) => UdpIpStep::Emit(UdpIpPlan {
                hdr_len: hdr.len,
                total: hdr.len + unit.len,
                request: unit.requested,
                part: Part::Whole,
            }),
            Sending::Never(SendRefusal::TooLarge) => self.prepare_udp_ip_fragment(udp, now, unit),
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

    /// Plans the next fragment of the datagram `unit` on a bare IP link.
    #[cold]
    #[inline(never)]
    fn prepare_udp_ip_fragment<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
        unit: Header<ToIp>,
    ) -> UdpIpStep {
        match self.udp_fragment(&unit, udp.send_progress(), u32::MAX) {
            Sending::Now(hdr) => UdpIpStep::Emit(hdr.requested.0),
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
    pub fn emit_udp_ip<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        plan: &UdpIpPlan,
        out: &mut [u8],
    ) {
        if plan.hdr_len > plan.total || plan.total > out.len() {
            return;
        }
        let now = self.last_now;
        match plan.part {
            Part::Whole => {
                udp.emit(now, &mut out[plan.hdr_len..plan.total]);
                self.ip.wrap(now, &plan.request, &mut out[..plan.total]);
            }
            Part::Fragment | Part::LastFragment => self.emit_udp_fragment(udp, *plan, out),
        }
    }

    /// Emits a prepared UDP fragment: its progress is the queue's, or for
    /// the first fragment IP's next identification at offset zero, as
    /// `udp_fragment` planned it.
    #[cold]
    #[inline(never)]
    fn emit_udp_fragment<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        plan: UdpIpPlan,
        out: &mut [u8],
    ) {
        let now = self.last_now;
        let part = match udp.send_progress() {
            Some(part) => part,
            None => SendProgress {
                identification: self.ip.host.identification,
                offset: 0,
                source: plan.request.source,
            },
        };
        udp.emit_fragment(part, &mut out[plan.hdr_len..plan.total]);
        self.ip.wrap_fragment(
            now,
            &plan.request,
            SourceFragment {
                identification: part.identification,
                offset: (part.offset / FRAGMENT_OFFSET_UNIT) as u16,
                more: matches!(plan.part, Part::Fragment),
            },
            &mut out[..plan.total],
        );
        if part.offset == 0 {
            self.ip.host.identification = self.ip.host.identification.wrapping_add(1);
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
        match udp.prepare(now) {
            Some(unit) => self.prepare_udp_eth_unit(udp, now, &unit),
            None => self.prepare_udp_after_link_failure(udp, now),
        }
    }

    /// Plans the Ethernet frame of the datagram `unit` the UDP layer chose.
    #[allow(
        clippy::inline_always,
        reason = "inlining into prepare_udp_eth keeps Ethernet UDP TX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn prepare_udp_eth_unit<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
        unit: &Header<fictionet_layer_udp::ToIp>,
    ) -> UdpEthStep {
        let mtu = self.link.mtu_for(&unit.requested.destination);
        if udp.send_progress().is_some() {
            return self.prepare_udp_eth_fragment(udp, now, *unit, mtu);
        }
        match self.ip.header(&unit.requested) {
            Sending::Now(hdr) if hdr.requested.bytes <= mtu => self.udp_eth_step(
                udp,
                now,
                UdpIpPlan {
                    hdr_len: hdr.len,
                    total: hdr.len + unit.len,
                    request: unit.requested,
                    part: Part::Whole,
                },
                hdr.requested,
            ),
            Sending::Now(_) | Sending::Never(SendRefusal::TooLarge) => {
                self.prepare_udp_eth_fragment(udp, now, *unit, mtu)
            }
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                udp.deferred(now);
                UdpEthStep::None
            }
            Sending::Never(why) => {
                udp.unsent(now, why);
                drain_udp_pulls(udp, now);
                UdpEthStep::Retry
            }
        }
    }

    /// Plans the next fragment of the datagram `unit` over Ethernet, whose
    /// MTU to its destination is `mtu`.
    #[cold]
    #[inline(never)]
    fn prepare_udp_eth_fragment<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
        unit: Header<ToIp>,
        mtu: u32,
    ) -> UdpEthStep {
        match self.udp_fragment(&unit, udp.send_progress(), mtu) {
            Sending::Now(hdr) => {
                let (ip, link_request) = hdr.requested;
                self.udp_eth_step(udp, now, ip, link_request)
            }
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                udp.deferred(now);
                UdpEthStep::None
            }
            Sending::Never(why) => {
                udp.unsent(now, why);
                drain_udp_pulls(udp, now);
                UdpEthStep::Retry
            }
        }
    }

    /// The Ethernet step for the planned packet `ip`, whose link request is
    /// `link_request`: its frame when the next hop's address is known,
    /// else resolution.
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[allow(
        clippy::inline_always,
        reason = "the whole UDP datagram stays on the fused path"
    )]
    fn udp_eth_step<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
        ip: UdpIpPlan,
        link_request: Frame<u32>,
    ) -> UdpEthStep {
        if let Some(mac) = self.link.destination_for_send(&link_request.next_hop) {
            let total = fictionet_layer_link::HEADER + ip.total;
            return UdpEthStep::Emit(UdpEthPlan {
                ip,
                frame_len: total.max(fictionet_layer_link::MIN_FRAME),
                mac,
                link_request,
            });
        }
        self.prepare_udp_unresolved_eth(udp, now, &link_request)
    }

    /// Consumes the notice after ordinary sender selection found no work,
    /// then plans the datagram of the socket it unblocks.
    #[cold]
    #[inline(never)]
    fn prepare_udp_after_link_failure<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
    ) -> UdpEthStep {
        if !self.link_failed {
            return UdpEthStep::None;
        }
        self.link_failed = false;
        if udp.deferred_at == u64::MAX {
            return UdpEthStep::None;
        }
        udp.unblocked();
        match udp.prepare(now) {
            Some(unit) => self.prepare_udp_eth_unit(udp, now, &unit),
            None => UdpEthStep::None,
        }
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
    pub fn emit_udp_eth<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        plan: &UdpEthPlan,
        out: &mut [u8],
    ) {
        let now = self.last_now;
        let link_len = fictionet_layer_link::HEADER;
        let total = link_len + plan.ip.total;
        let frame_len = plan.frame_len;
        if total > frame_len || frame_len > out.len() {
            return;
        }
        self.emit_udp_ip(udp, &plan.ip, &mut out[link_len..total]);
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
