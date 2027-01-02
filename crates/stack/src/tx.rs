//! Fused right-associated transmit planning and emission for [`Stack`].
//!
//! All transmit methods read the stack's single clamped millisecond clock
//! (`self.last_now`), updated exclusively by [`Stack::advance_clock`]. Each
//! `prepare_*` call resolves IP headers, MTU checks, and Ethernet MAC
//! addresses once per frame, returning a compact `Copy` plan without closures
//! so Aeneas translates the entire transmit path cleanly and LLVM inlines it
//! into the facade's device-token loop with zero overhead.
//!
//! The steps go in the order core's `Chain<Chain<Link, Ip>, Pair<Tcp, Udp>>`
//! prepares a frame: the link's own output, then IP's own, then the
//! transports in turn ([`Stack::tcp_first`]). The turn passes when a unit went
//! or never can; one the layers below cannot send yet leaves it as it was.
//! After either only the link's and IP's own output goes before the egress
//! ends, as `prepare_through` answers after `deferred` and `unsent`.

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Header, Layer, Retry, Sending, Turn};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_packets::Frame;
use fictionet_layer_ip::Memory as IpMemory;
use fictionet_layer_link::SendTo;
use fictionet_layer_tcp::{Memory as TcpMemory, Tcp, ToIp};
use fictionet_layer_udp::{Memory as UdpMemory, Udp};

use crate::{LinkMemory, Lookups, Stack, Upper};

/// How long after one lookup took a known IPv6 neighbour's place in a poll that
/// the device ended the next one may. Each of six neighbours then keeps its
/// place for a minute, as an ARP entry its link address.
const TURN_MS: u64 = 10_000;

/// Converts the link's packet capacity to the transport capacity of this packet.
const fn transport_refusal(why: SendRefusal, ip_header_len: usize) -> SendRefusal {
    match why {
        SendRefusal::TooLarge(packet) => {
            SendRefusal::TooLarge(packet.saturating_sub(ip_header_len as u32))
        }
        other => other,
    }
}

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

/// The next output of the link and IP joined: the link's own, else IP's
/// own.
#[derive(Clone, Copy, Debug)]
pub enum LowerStep {
    /// A link-layer frame (ARP / Neighbor Discovery).
    Link(LinkPlan),
    /// An IP packet (ICMP echo / error) wrapped by the link.
    Ip(IpOnlyPlan),
}

impl LowerStep {
    /// The octets of the frame the step writes, padding included.
    #[must_use]
    pub const fn frame_len(&self) -> usize {
        match self {
            Self::Link(plan) => plan.frame_len,
            Self::Ip(plan) => plan.frame_len,
        }
    }
}

/// IP's own next output.
#[derive(Clone, Copy, Debug)]
pub enum IpStep {
    /// Emit this IP packet wrapped by link.
    Emit(IpOnlyPlan),
    /// IP's message waits on resolution or was refused. The link's own
    /// output goes next, if it has one, else the transports'.
    DrainLink {
        /// The resolution schedule if the link asked IP to wait.
        retry: Option<Retry>,
    },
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
    /// The segment cannot go yet (TCP was told it waits) or never can (TCP
    /// took the refusal, and the turn passed to UDP): only the link's and
    /// IP's own output goes before this egress ends.
    Retry,
    /// Emit a TCP segment on a bare IP medium.
    Emit(IpPlan),
    /// The segment is for the host itself: deliver it there.
    Local(IpPlan),
}

/// Next Ethernet transmit step for TCP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum TcpEthStep {
    /// No TCP segment ready to transmit now.
    None,
    /// The segment cannot go yet (the link resolves its next hop, and TCP
    /// was told it waits) or never can (TCP took the refusal, and the turn
    /// passed to UDP): only the link's and IP's own output goes before this
    /// egress ends.
    Retry,
    /// Emit a TCP segment on Ethernet with MAC resolved.
    Emit(EthPlan),
    /// The segment is for the host itself: deliver it there.
    Local(IpPlan),
}

/// Next bare-IP transmit step for UDP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum UdpIpStep {
    /// No UDP datagram ready to transmit now.
    None,
    /// The datagram cannot go yet (UDP was told it waits) or never can (UDP
    /// keeps the refusal for its `pull`, and the turn passed to TCP): only
    /// the link's and IP's own output goes before this egress ends.
    Retry,
    /// Emit a UDP datagram on a bare IP medium.
    Emit(IpPlan),
    /// The datagram is for the host itself: deliver it there.
    Local(IpPlan),
}

/// Next Ethernet transmit step for UDP (single straight-line step).
#[derive(Clone, Copy, Debug)]
pub enum UdpEthStep {
    /// No UDP datagram ready to transmit now.
    None,
    /// The datagram cannot go yet (the link resolves its next hop, and UDP
    /// was told it waits) or never can (UDP keeps the refusal for its
    /// `pull`, and the turn passed to TCP): only the link's and IP's own
    /// output goes before this egress ends.
    Retry,
    /// Emit a UDP datagram on Ethernet with MAC resolved.
    Emit(EthPlan),
    /// The datagram is for the host itself: deliver it there.
    Local(IpPlan),
}

/// Answers a transport refusal of a locally turned-back packet.
#[cold]
#[inline(never)]
fn answer_local_refusal<IM: IpMemory>(
    host: &mut fictionet_layer_ip::Host<IM>,
    now: u64,
    refusal: Option<crate::IpRefusal<'_>>,
) {
    if let Some(why) = refusal {
        host.refused_local(now, why);
    }
}

/// Applies any Path MTU update learned from a locally turned-back ICMP error.
#[cold]
#[inline(never)]
fn error_taken_local<U: Upper, IM: IpMemory>(
    host: &mut fictionet_layer_ip::Host<IM>,
    upper: &mut U,
    now: u64,
) {
    if let Some(t) = upper.too_big_taken() {
        host.path_too_big_local(now, t);
    }
}

/// Extracts the IP destination address from a serialized IPv4 or IPv6 packet.
#[cold]
#[inline(never)]
const fn ip_packet_destination(packet: &[u8]) -> Option<Address> {
    if packet.is_empty() {
        return None;
    }
    let version = packet[0] >> 4;
    if version == 4 {
        if packet.len() < 20 {
            return None;
        }
        Some(Address::V4([
            packet[16], packet[17], packet[18], packet[19],
        ]))
    } else if version == 6 {
        if packet.len() < 40 {
            return None;
        }
        Some(Address::V6([
            packet[24], packet[25], packet[26], packet[27], packet[28], packet[29], packet[30],
            packet[31], packet[32], packet[33], packet[34], packet[35], packet[36], packet[37],
            packet[38], packet[39],
        ]))
    } else {
        None
    }
}

/// Whether `total` octets can hold an IP header of `request`'s address family.
#[inline]
const fn can_wrap_local_len(request: &fictionet_layer_ip::Send, total: usize) -> bool {
    match (request.source, request.destination) {
        (Address::V4(_), Address::V4(_)) => total >= 20 && total <= u16::MAX as usize,
        (Address::V6(_), Address::V6(_)) => total >= 40 && total - 40 <= u16::MAX as usize,
        _ => false,
    }
}

/// Delivers one locally turned-back IP packet through `host` and `upper`.
///
/// One that IP keeps or drops itself, such as an ICMP message or a datagram
/// with a source route, lets nothing go that `upper` was told to wait for:
/// that waits for the link, or for the test of an address on it.
#[cold]
#[inline(never)]
fn deliver_local_packet<U: Upper, IM: IpMemory>(
    host: &mut fictionet_layer_ip::Host<IM>,
    upper: &mut U,
    now: u64,
    packet: &[u8],
) {
    let Arrival::Up(handed) = host.arrive_local(now, packet) else {
        return;
    };
    let error = crate::is_error(&handed);
    answer_local_refusal(host, now, upper.arrive(now, handed));
    if error {
        error_taken_local(host, upper, now);
    }
}

/// The packet of the transport's `unit` behind an IP header of `hdr_len`
/// octets.
const fn plan_ip(unit: &Header<ToIp>, hdr_len: usize) -> IpPlan {
    IpPlan {
        hdr_len,
        total: hdr_len + unit.len,
        request: unit.requested,
    }
}

impl<LM: LinkMemory, IM: IpMemory> Stack<LM, IM> {
    /// Whether a packet addressed to `address` turns back inside the host
    /// instead of leaving on the link: any assigned address of the host or
    /// any address taken in under `any_ip`, except on a bare-IP loopback
    /// device where the device itself brings every sent packet back.
    #[inline]
    pub(crate) fn turns_back(&self, address: &Address) -> bool {
        self.turns_back_at(address, self.ip.host.now)
    }

    /// `turns_back` by the routes unexpired at `now`. Between two polls IP's
    /// own clock may be behind the stack's.
    #[inline]
    pub(crate) fn turns_back_at(&self, address: &Address, now: u64) -> bool {
        if self.ip.loopback() & self.is_ip_medium() {
            return false;
        }
        self.ip.host.takes_local_at(address, now)
    }

    /// Whether the `i`-th message IP owes is addressed to this host. One
    /// that has begun to leave on the link goes on there, as in Linux, which
    /// chooses the route before it cuts a datagram into fragments.
    #[inline]
    fn owed_inside(&self, i: usize) -> bool {
        if self.ip.host.icmp.begun(i) {
            return false;
        }
        match ip_packet_destination(self.ip.host.icmp.bytes_at(i)) {
            Some(destination) => self.turns_back(&destination),
            None => false,
        }
    }

    /// The place of the first message IP owes that is addressed to this host,
    /// or how many it owes when there is none.
    fn first_owed_inside(&self) -> usize {
        let mut i = 0;
        while i < self.ip.host.icmp.len && !self.owed_inside(i) {
            i += 1;
        }
        i
    }

    /// Whether IP owes a message that is addressed to this host.
    #[inline]
    pub(crate) fn owes_inside(&self) -> bool {
        self.first_owed_inside() < self.ip.host.icmp.len
    }

    /// Delivers the ICMP messages IP owes this host itself straight to
    /// `upper`, in order. They wait for no neighbor, so they pass the
    /// messages that do, as in Linux, where the loopback device takes them at
    /// once.
    #[cold]
    #[inline(never)]
    fn drain_local_icmp<U: Upper>(&mut self, upper: &mut U) {
        let now = self.last_now;
        let places = self.ip.host.icmp.count;
        let mut steps = 0;
        while steps < places {
            let i = self.first_owed_inside();
            if i == self.ip.host.icmp.len {
                break;
            }
            let len = self.ip.host.icmp.bytes_at(i).len();
            let Some(from) = self.ip.reasm.local_scratch(len) else {
                break;
            };
            let out = &mut self.ip.reasm.memory.as_mut()[from..from + len];
            self.ip.host.emit_icmp_at(now, i, out);
            let packet = &self.ip.reasm.memory.as_ref()[from..from + len];
            deliver_local_packet(&mut self.ip.host, upper, now, packet);
            steps += 1;
        }
    }

    /// Whether [`Self::settle_inside`] may have a message to deliver: IP owes
    /// one, or a reassembly ends.
    #[inline]
    pub(crate) const fn inside_due(&self) -> bool {
        (self.ip.host.icmp.len != 0) | (self.ip.reasm.wake() <= self.last_now)
    }

    /// Delivers what IP owes this host itself at `self.last_now`, the Time
    /// Exceeded of a reassembly that ends now among it. Routes that have ended
    /// give the host no address, so its clock moves first. IP owes the host
    /// nothing after it, and what an arrival makes it owe is delivered with
    /// that arrival: no message for the host is ever offered to the link.
    #[cold]
    #[inline(never)]
    pub(crate) fn settle_inside<U: Upper>(&mut self, upper: &mut U) {
        self.ip.host.set_now(self.last_now);
        self.ip.expire(self.last_now);
        self.drain_local_icmp(upper);
    }

    /// Delivers a whole IP packet in `self.ip.reasm.memory[from..from + total]`
    /// directly to `self.ip.host` and `upper`, then drains any own-address
    /// ICMP error that delivery queued.
    #[cold]
    #[inline(never)]
    pub(crate) fn deliver_local_scratch<U: Upper>(
        &mut self,
        upper: &mut U,
        from: usize,
        total: usize,
    ) {
        let now = self.last_now;
        let packet = &self.ip.reasm.memory.as_ref()[from..from + total];
        deliver_local_packet(&mut self.ip.host, upper, now, packet);
        self.drain_local_icmp(upper);
    }

    /// Emits a locally turned-back TCP segment into the place for a packet that
    /// stays inside and returns its start offset, or `None` (leaving TCP
    /// untouched) when it is longer than IP carries.
    #[cold]
    #[inline(never)]
    pub(crate) fn emit_local_tcp_into<M: TcpMemory>(
        &mut self,
        tcp: &mut Tcp<M>,
        plan: &IpPlan,
    ) -> Option<usize> {
        let now = self.last_now;
        if plan.hdr_len > plan.total || !can_wrap_local_len(&plan.request, plan.total) {
            return None;
        }
        let Some(from) = self.ip.reasm.local_scratch(plan.total) else {
            return None;
        };
        let out = &mut self.ip.reasm.memory.as_mut()[from..from + plan.total];
        tcp.emit(now, &mut out[plan.hdr_len..plan.total]);
        self.ip.host.wrap_inside(now, &plan.request, out);
        self.turn = Turn::Second;
        Some(from)
    }

    /// Emits a locally turned-back UDP datagram into the place for a packet that
    /// stays inside and returns its start offset, or `None` (leaving UDP
    /// untouched) when it is longer than IP carries.
    #[cold]
    #[inline(never)]
    pub(crate) fn emit_local_udp_into<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        plan: &IpPlan,
    ) -> Option<usize> {
        let now = self.last_now;
        if plan.hdr_len > plan.total || !can_wrap_local_len(&plan.request, plan.total) {
            return None;
        }
        let Some(from) = self.ip.reasm.local_scratch(plan.total) else {
            return None;
        };
        let out = &mut self.ip.reasm.memory.as_mut()[from..from + plan.total];
        udp.emit(now, &mut out[plan.hdr_len..plan.total]);
        self.ip.host.wrap_inside(now, &plan.request, out);
        self.turn = Turn::First;
        Some(from)
    }

    /// Whether the link's `prepare` at `self.last_now` has anything to do:
    /// frames it owes or a timer due. Otherwise it offers nothing and
    /// changes nothing but its clock.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "hot-path link timer check in egress_loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn needs_link_drain(&self) -> bool {
        (self.link.owed_len > 0) | (self.last_now >= self.link_due)
    }

    /// Whether IP's `prepare` at `self.last_now` has anything to do: a report
    /// of a group or an ICMP message owed, a due reassembly or retry, or static routes, whose expiry it
    /// reads at the clock. Otherwise it offers nothing and changes nothing
    /// beyond the path MTU clock, which [`Stack::advance_clock`] moves.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "hot-path IP drain check in egress_loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn needs_ip_drain(&self) -> bool {
        let now = self.last_now;
        let host = &self.ip.host;
        ((host.reports.len | host.icmp.len | host.routes4_len | host.routes6_len) != 0)
            | (self.ip.reasm.wake() <= now)
            | (host.want_wake <= now)
    }

    /// Whether UDP's output goes before TCP's at the next egress step (core's
    /// `Pair` takes its two layers in turn). The caller asks that transport
    /// first and the other only when it has nothing.
    #[must_use]
    #[inline]
    pub const fn tcp_first(&self) -> bool {
        matches!(self.turn, Turn::First)
    }

    /// The next output of the link and IP joined, as core's chain of the
    /// two prepares it: the link's own (the link's clock moves first), else
    /// IP's own (IP's path MTU clock moves first). When IP's message waits
    /// on the link or is dropped, the link's own output goes instead, if it
    /// has one. `None` when neither has output.
    #[allow(
        clippy::inline_always,
        reason = "a few compares when the link and IP owe nothing, before every frame"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn prepare_lower(&mut self) -> Option<LowerStep> {
        let now = self.last_now;
        if self.needs_link_drain() {
            return self.prepare_lower_link();
        }
        self.link.advance(now);
        if self.needs_ip_drain() {
            return self.prepare_lower_ip();
        }
        self.ip.host.path_mtu_clock(now);
        None
    }

    /// [`Self::prepare_lower`] when the link may have output.
    #[cold]
    #[inline(never)]
    fn prepare_lower_link(&mut self) -> Option<LowerStep> {
        if let Some(plan) = self.prepare_link() {
            return Some(LowerStep::Link(plan));
        }
        if self.needs_ip_drain() {
            return self.prepare_lower_ip();
        }
        self.ip.host.path_mtu_clock(self.last_now);
        None
    }

    /// [`Self::prepare_lower`] when IP may have output.
    #[cold]
    #[inline(never)]
    fn prepare_lower_ip(&mut self) -> Option<LowerStep> {
        match self.prepare_ip() {
            Some(IpStep::Emit(plan)) => Some(LowerStep::Ip(plan)),
            Some(IpStep::DrainLink { retry }) => {
                let next = self.prepare_link();
                if let Some(mut retry) = retry {
                    if next.is_none() && matches!(retry, Retry::OnLowerProgress) {
                        let wake = self.link.wake();
                        if wake > self.last_now && wake != u64::MAX {
                            retry = Retry::At(wake);
                        }
                    }
                    self.ip.deferred_for(self.last_now, retry);
                }
                match next {
                    Some(plan) => Some(LowerStep::Link(plan)),
                    None => None,
                }
            }
            None => None,
        }
    }

    /// Whether IP has a message ready. Out of line, as it is asked only while
    /// every place for a reply is taken.
    #[cold]
    #[inline(never)]
    fn ip_ready(&self) -> bool {
        self.ip.ready(self.last_now)
    }

    /// Whether every place for a reply is taken and IP has a message to send
    /// now. An error about a packet that stays inside the host has no place
    /// until that message is gone.
    #[inline]
    pub(crate) fn pressed(&self) -> bool {
        self.ip.host.icmp.is_full() && self.ip_ready()
    }

    /// Writes the output [`Self::prepare_lower`] chose into `out`.
    pub fn emit_lower(&mut self, step: &LowerStep, out: &mut [u8]) {
        match step {
            LowerStep::Link(plan) => self.emit_link(plan, out),
            LowerStep::Ip(plan) => self.emit_ip(plan, out),
        }
    }

    /// Prepares the next link-layer frame (ARP / Neighbor Discovery) to send.
    /// Records its timers owe IP wait for the next pull.
    pub(crate) fn prepare_link(&mut self) -> Option<LinkPlan> {
        let now = self.last_now;
        let next = self.link.prepare(now);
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
    pub(crate) fn emit_link(&mut self, plan: &LinkPlan, out: &mut [u8]) {
        let now = self.last_now;
        if (plan.len <= plan.frame_len) & (plan.frame_len <= out.len()) {
            self.link.emit(now, &mut out[..plan.len]);
            self.ip.lower_progress();
            if plan.len < plan.frame_len {
                out[plan.len..plan.frame_len].fill(0);
            }
            self.sync_link_due();
        }
    }

    /// Prepares IP's own next packet (ICMP echo / error) wrapped by link, as
    /// core's chain of the link and IP does: a packet the link cannot send
    /// yet is wanted and IP told it waits; one it never can IP drops.
    pub(crate) fn prepare_ip(&mut self) -> Option<IpStep> {
        let now = self.last_now;
        let Some(unit) = self.ip.prepare(now) else {
            return None;
        };
        let result = match self.link.header(&unit.requested) {
            Sending::Now(link_hdr) => {
                let total = link_hdr.len + unit.len;
                let frame_len = if total < link_hdr.least {
                    link_hdr.least
                } else {
                    total
                };
                IpStep::Emit(IpOnlyPlan {
                    link_len: link_hdr.len,
                    total,
                    frame_len,
                    request: unit.requested,
                })
            }
            Sending::Later => IpStep::DrainLink {
                retry: if self.puts_off(&unit.requested) {
                    Some(Retry::OnLowerProgress)
                } else {
                    self.link.want_retry(now, &unit.requested)
                },
            },
            Sending::Never(why) => {
                self.ip.unsent(now, why);
                IpStep::DrainLink { retry: None }
            }
        };
        self.sync_link_due();
        Some(result)
    }

    /// Whether the lookup of `request`'s next hop is put off, since it would
    /// take a known neighbour's place while other output may go.
    #[cold]
    #[inline(never)]
    fn puts_off(&mut self, request: &Frame<u32>) -> bool {
        if matches!(self.lookups, Lookups::Now) || !self.link.takes_known(&request.next_hop) {
            return false;
        }
        if !matches!(self.lookups, Lookups::PutOff(Address::V6(_))) {
            self.lookups = Lookups::PutOff(request.next_hop);
        }
        true
    }

    /// Whether the egress goes on for the lookups put off, now that nothing else
    /// can go. Once they have had their turn, other output goes first again.
    pub(crate) const fn lookups_next(&mut self) -> bool {
        let next = matches!(self.lookups, Lookups::PutOff(_));
        self.lookups = if next { Lookups::Now } else { Lookups::Last };
        next
    }

    /// The device took no frame, which ends the poll: other output goes first in
    /// the next one. Whether lookups were put off, in their turn or not. Every
    /// poll may end so, and then none of them would have its turn. An ARP entry
    /// runs out after a minute, and its place is free (RFC 1122 section 2.3.2.1).
    /// An IPv6 neighbour in use keeps its place, so the first IPv6 lookup takes
    /// one here, once in [`TURN_MS`], unless the device takes nothing at all.
    pub(crate) fn lookups_stop(&mut self) -> bool {
        let lookups = self.lookups;
        self.lookups = Lookups::Last;
        let now = self.last_now;
        if let Lookups::PutOff(next_hop @ Address::V6(_)) = lookups
            && self.sent
            && now >= self.lookup_at
        {
            self.lookup_at = now.saturating_add(TURN_MS);
            let request = Frame {
                next_hop,
                bytes: 0,
                tos: 0,
            };
            self.link.want(now, &request);
            self.sync_link_due();
        }
        !matches!(lookups, Lookups::Last)
    }

    /// Emits a prepared IP-layer packet and wraps it with the link header.
    pub(crate) fn emit_ip(&mut self, plan: &IpOnlyPlan, out: &mut [u8]) {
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

    /// The header of a transport's datagram as the layers answer it: IP's
    /// header first; a header IP answers `Now` to a family the link cannot
    /// carry is the link's refusal (`Link::header`, RFC 8200 5; IP's next
    /// hop is of the destination's family).
    #[allow(
        clippy::inline_always,
        reason = "asked once per transport unit on every egress path"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn tx_ip_header(&self, request: &fictionet_layer_ip::Send) -> Sending<Frame<u32>, SendRefusal> {
        let carried = self.link.supports_family(&request.destination);
        let answer = self.ip.host.header_for(request);
        if !carried && matches!(answer, Sending::Now(_)) {
            Sending::Never(SendRefusal::LocalNetwork)
        } else {
            answer
        }
    }

    /// Plans the packet of TCP's `unit` for the host itself, or tells TCP why it
    /// does not go now.
    #[cold]
    #[inline(never)]
    fn prepare_inside_tcp<M: TcpMemory>(
        &mut self,
        tcp: &mut Tcp<M>,
        now: u64,
        unit: &Header<ToIp>,
    ) -> Option<IpPlan> {
        match self.ip.header_inside(&unit.requested) {
            Sending::Now(ip_hdr) => return Some(plan_ip(unit, ip_hdr.len)),
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                tcp.deferred(now);
            }
            Sending::Never(why) => {
                tcp.unsent(now, why);
                self.turn = Turn::Second;
            }
        }
        None
    }

    /// Plans the packet of UDP's `unit` for the host itself, or tells UDP why it
    /// does not go now.
    #[cold]
    #[inline(never)]
    fn prepare_inside_udp<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
        unit: &Header<ToIp>,
    ) -> Option<IpPlan> {
        match self.ip.header_inside(&unit.requested) {
            Sending::Now(ip_hdr) => return Some(plan_ip(unit, ip_hdr.len)),
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                udp.deferred(now);
            }
            Sending::Never(why) => {
                udp.unsent(now, why);
                self.turn = Turn::First;
            }
        }
        None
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
        if self.turns_back(&unit.requested.destination) {
            return match self.prepare_inside_tcp(tcp, now, &unit) {
                Some(plan) => TcpIpStep::Local(plan),
                None => TcpIpStep::Retry,
            };
        }
        match self.tx_ip_header(&unit.requested) {
            Sending::Now(ip_hdr) => TcpIpStep::Emit(plan_ip(&unit, ip_hdr.len)),
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                tcp.deferred(now);
                TcpIpStep::Retry
            }
            Sending::Never(why) => {
                tcp.unsent(now, why);
                self.turn = Turn::Second;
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
        if plan.total <= out.len() {
            let packet = &mut out[..plan.total];
            if plan.hdr_len <= packet.len() {
                tcp.emit(now, &mut packet[plan.hdr_len..plan.total]);
                self.ip
                    .host
                    .wrap_bare(now, &plan.request, &mut out[..plan.total]);
            }
        }
        self.turn = Turn::Second;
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
        if self.turns_back(&unit.requested.destination) {
            return match self.prepare_inside_tcp(tcp, now, &unit) {
                Some(plan) => TcpEthStep::Local(plan),
                None => TcpEthStep::Retry,
            };
        }
        let ip_hdr = match self.tx_ip_header(&unit.requested) {
            Sending::Now(hdr) => hdr,
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                tcp.deferred(now);
                return TcpEthStep::Retry;
            }
            Sending::Never(why) => {
                tcp.unsent(now, why);
                self.turn = Turn::Second;
                return TcpEthStep::Retry;
            }
        };
        match self.link.send_to(&ip_hdr.requested) {
            // An Ethernet frame: the link's `HEADER` octets, padded to
            // `MIN_FRAME`, as the emit step writes it.
            SendTo::Now(mac) => {
                let hdr_len = fictionet_layer_link::HEADER + ip_hdr.len;
                let total = hdr_len + unit.len;
                let min_frame = fictionet_layer_link::MIN_FRAME;
                let frame_len = if total < min_frame { min_frame } else { total };
                TcpEthStep::Emit(EthPlan {
                    hdr_len,
                    total,
                    frame_len,
                    mac,
                    ip_request: unit.requested,
                    link_request: ip_hdr.requested,
                })
            }
            SendTo::Later => {
                self.defer_tcp_eth(tcp, now, &ip_hdr.requested);
                TcpEthStep::Retry
            }
            SendTo::Never(why) => {
                tcp.unsent(now, transport_refusal(why, ip_hdr.len));
                self.turn = Turn::Second;
                TcpEthStep::Retry
            }
        }
    }

    /// Cold tail of [`Self::prepare_tcp_eth`] when the link answers `Later`:
    /// asks the link to resolve the next hop of `request` and tells TCP the
    /// segment waits.
    #[cold]
    #[inline(never)]
    fn defer_tcp_eth<M: TcpMemory>(&mut self, tcp: &mut Tcp<M>, now: u64, request: &Frame<u32>) {
        if !self.puts_off(request) {
            self.link.want(now, request);
        }
        if let Some(hop) = self.link.resolving_v6(request) {
            tcp.waiting_for_v6(hop);
        }
        self.sync_link_due();
        tcp.deferred(now);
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
                .host
                .wrap_bare(now, &plan.ip_request, &mut out[link_len..total]);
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
        }
        self.turn = Turn::Second;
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
        if self.turns_back(&unit.requested.destination) {
            return match self.prepare_inside_udp(udp, now, &unit) {
                Some(plan) => UdpIpStep::Local(plan),
                None => UdpIpStep::Retry,
            };
        }
        match self.tx_ip_header(&unit.requested) {
            Sending::Now(ip_hdr) => UdpIpStep::Emit(plan_ip(&unit, ip_hdr.len)),
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                udp.deferred(now);
                UdpIpStep::Retry
            }
            Sending::Never(why) => {
                udp.unsent(now, why);
                self.turn = Turn::First;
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
        if (plan.hdr_len <= plan.total) & (plan.total <= out.len()) {
            udp.emit(now, &mut out[plan.hdr_len..plan.total]);
            self.ip.wrap(now, &plan.request, &mut out[..plan.total]);
        }
        self.turn = Turn::First;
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
            None => UdpEthStep::None,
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
        // IP's header, then the link's decision (`send_to`, which refuses a
        // family the link cannot carry).
        if self.turns_back(&unit.requested.destination) {
            return match self.prepare_inside_udp(udp, now, unit) {
                Some(plan) => UdpEthStep::Local(plan),
                None => UdpEthStep::Retry,
            };
        }
        let ip_hdr = match self.ip.header(&unit.requested) {
            Sending::Now(hdr) => hdr,
            Sending::Later => {
                self.ip.want(now, &unit.requested);
                udp.deferred(now);
                return UdpEthStep::Retry;
            }
            Sending::Never(why) => {
                udp.unsent(now, why);
                self.turn = Turn::First;
                return UdpEthStep::Retry;
            }
        };
        match self.link.send_to(&ip_hdr.requested) {
            // An Ethernet frame: the link's `HEADER` octets, padded to
            // `MIN_FRAME`, as the emit step writes it.
            SendTo::Now(mac) => {
                let hdr_len = fictionet_layer_link::HEADER + ip_hdr.len;
                let total = hdr_len + unit.len;
                let min_frame = fictionet_layer_link::MIN_FRAME;
                let frame_len = if total < min_frame { min_frame } else { total };
                UdpEthStep::Emit(EthPlan {
                    hdr_len,
                    total,
                    frame_len,
                    mac,
                    ip_request: unit.requested,
                    link_request: ip_hdr.requested,
                })
            }
            SendTo::Later => {
                self.prepare_udp_unresolved_eth(udp, now, &ip_hdr.requested);
                UdpEthStep::Retry
            }
            SendTo::Never(why) => {
                udp.unsent(now, transport_refusal(why, ip_hdr.len));
                self.turn = Turn::First;
                UdpEthStep::Retry
            }
        }
    }

    /// The link answered `Later` for the datagram to `request`'s next hop:
    /// asks the link to resolve the hop and tells UDP the datagram waits.
    #[cold]
    #[inline(never)]
    fn prepare_udp_unresolved_eth<M: UdpMemory>(
        &mut self,
        udp: &mut Udp<M>,
        now: u64,
        request: &Frame<u32>,
    ) {
        if !self.puts_off(request) {
            self.link.want(now, request);
        }
        if let Some(hop) = self.link.resolving_v6(request) {
            udp.waiting_for_v6(hop);
        }
        self.sync_link_due();
        udp.deferred(now);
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
        self.turn = Turn::First;
    }
}
