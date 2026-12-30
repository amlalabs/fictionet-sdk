//! The poll's egress: the link's and IP's own frames, then the
//! transports', each straight into the storage the device lends.

use fictionet_core::layer::Layer;
use fictionet_layer_ip::Memory as IpMemory;

use super::{InterfaceOf, PollResult, Went, poll_result_of};
use crate::device::Device;
use crate::sockets::{SocketSet, TcpMemory, UdpMemory};
use crate::time::Instant;
use crate::{
    EthPlan, IpPlan, LinkMemory, LowerStep, Stack, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep,
};

/// Maximum local transport packets turned back in one egress cycle.
const LOCAL_TURN_LIMIT: u8 = 64;

/// The `len` octets the device lends for a frame, or `None` when it lends
/// none or fewer: a frame not sent.
#[inline]
fn lent<D: Device + ?Sized>(device: &mut D, timestamp: Instant, len: usize) -> Option<&mut [u8]> {
    match device.transmit(timestamp, len) {
        Some(buf) if buf.len() >= len => Some(buf),
        _ => None,
    }
}

impl<LM: LinkMemory, IM: IpMemory> InterfaceOf<LM, IM> {
    /// The link's own output, else IP's own (`Stack::prepare_lower`), sent.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn lower_step<D: Device + ?Sized>(
        stack: &mut Stack<LM, IM>,
        timestamp: Instant,
        device: &mut D,
    ) -> Went {
        let Some(step) = stack.prepare_lower() else {
            return Went::Nothing;
        };
        Self::lower_send(stack, timestamp, device, &step)
    }

    /// Sends the link's or IP's own frame `step`.
    #[cold]
    #[inline(never)]
    fn lower_send<D: Device + ?Sized>(
        stack: &mut Stack<LM, IM>,
        timestamp: Instant,
        device: &mut D,
        step: &LowerStep,
    ) -> Went {
        let Some(buf) = lent(device, timestamp, step.frame_len()) else {
            return Went::Full;
        };
        stack.emit_lower(step, buf);
        device.send();
        Went::Sent
    }

    /// Sends TCP's segment `plan` on a bare-IP medium; `false` when the
    /// device takes no frame.
    #[allow(
        clippy::inline_always,
        reason = "keeps the bare IP send fused in the poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn send_tcp_ip<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        stack: &mut Stack<LM, IM>,
        socket_set: &mut SocketSet<TM, UM>,
        plan: &IpPlan,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let Some(buf) = lent(device, timestamp, plan.total) else {
            return false;
        };
        stack.emit_tcp_ip(&mut socket_set.tcp.host, plan, buf);
        device.send();
        true
    }

    /// Sends TCP's segment `plan` on Ethernet; `false` when the device
    /// takes no frame.
    #[allow(
        clippy::inline_always,
        reason = "keeps the Ethernet send fused in the poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn send_tcp_eth<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        stack: &mut Stack<LM, IM>,
        socket_set: &mut SocketSet<TM, UM>,
        plan: &EthPlan,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let Some(buf) = lent(device, timestamp, plan.frame_len) else {
            return false;
        };
        stack.emit_tcp_eth(&mut socket_set.tcp.host, plan, buf);
        device.send();
        true
    }

    /// Sends UDP's datagram `plan` on a bare-IP medium; `false` when the
    /// device takes no frame.
    #[allow(clippy::inline_always, reason = "keeps the send fused in UDP's turn")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn send_udp_ip<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        stack: &mut Stack<LM, IM>,
        socket_set: &mut SocketSet<TM, UM>,
        plan: &IpPlan,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let Some(buf) = lent(device, timestamp, plan.total) else {
            return false;
        };
        stack.emit_udp_ip(&mut socket_set.udp.udp, plan, buf);
        device.send();
        true
    }

    /// Sends UDP's datagram `plan` on Ethernet; `false` when the device
    /// takes no frame.
    #[allow(clippy::inline_always, reason = "keeps the send fused in UDP's turn")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn send_udp_eth<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        stack: &mut Stack<LM, IM>,
        socket_set: &mut SocketSet<TM, UM>,
        plan: &EthPlan,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let Some(buf) = lent(device, timestamp, plan.frame_len) else {
            return false;
        };
        stack.emit_udp_eth(&mut socket_set.udp.udp, plan, buf);
        device.send();
        true
    }

    /// One TCP segment prepared and sent.
    ///
    /// On a 64-bit processor it is part of each send loop: called, it cost
    /// more instructions there. On a 32-bit one (measured on a Cortex-M4)
    /// the call costs none, and fewer copies save flash.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(
        not(any(feature = "small", target_pointer_width = "32")),
        inline(always)
    )]
    #[cfg_attr(
        all(not(feature = "small"), target_pointer_width = "32"),
        inline(never)
    )]
    fn tcp_step<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> Went {
        if IS_IP {
            match self.stack.prepare_tcp_ip(&mut socket_set.tcp.host) {
                TcpIpStep::None => Went::Nothing,
                TcpIpStep::Retry => Went::Retry,
                TcpIpStep::Emit(plan) => {
                    if Self::send_tcp_ip(&mut self.stack, socket_set, &plan, timestamp, device) {
                        Went::Sent
                    } else {
                        Went::Full
                    }
                }
                TcpIpStep::Local(plan) => self.turn_back_tcp(socket_set, &plan),
            }
        } else {
            match self.stack.prepare_tcp_eth(&mut socket_set.tcp.host) {
                TcpEthStep::None => Went::Nothing,
                TcpEthStep::Retry => Went::Retry,
                TcpEthStep::Emit(plan) => {
                    if Self::send_tcp_eth(&mut self.stack, socket_set, &plan, timestamp, device) {
                        Went::Sent
                    } else {
                        Went::Full
                    }
                }
                TcpEthStep::Local(plan) => self.turn_back_tcp(socket_set, &plan),
            }
        }
    }

    /// TCP's turn: its segments until it has none (`Nothing`, which an
    /// idle table tells without another prepare), one passes its turn
    /// (`Retry`), the device takes no frame, or UDP may have output, whose
    /// turn follows TCP's (`Sent`). A segment sent sets `changed`.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn tcp_turn<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
        udp_may: bool,
        changed: &mut bool,
    ) -> Went {
        let mut sent = false;
        let went = loop {
            match self.tcp_step::<D, TM, UM, IS_IP>(timestamp, device, socket_set) {
                Went::Sent => {}
                other => break other,
            }
            sent = true;
            socket_set.tcp.due_at = socket_set.tcp.host.idle_wake();
            if socket_set.tcp.due_at > socket_set.tcp.now {
                break Went::Nothing;
            }
            if udp_may {
                break Went::Sent;
            }
        };
        *changed |= sent;
        socket_set
            .tcp
            .egress_done(sent | !matches!(went, Went::Nothing));
        went
    }

    /// One UDP datagram prepared and sent.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn udp_step<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> Went {
        if IS_IP {
            match self.stack.prepare_udp_ip(&mut socket_set.udp.udp) {
                UdpIpStep::None => Went::Nothing,
                UdpIpStep::Retry => Went::Retry,
                UdpIpStep::Emit(plan) => {
                    if Self::send_udp_ip(&mut self.stack, socket_set, &plan, timestamp, device) {
                        Went::Sent
                    } else {
                        Went::Full
                    }
                }
                UdpIpStep::Local(plan) => self.turn_back_udp(socket_set, &plan),
            }
        } else {
            match self.stack.prepare_udp_eth(&mut socket_set.udp.udp) {
                UdpEthStep::None => Went::Nothing,
                UdpEthStep::Retry => Went::Retry,
                UdpEthStep::Emit(plan) => {
                    if Self::send_udp_eth(&mut self.stack, socket_set, &plan, timestamp, device) {
                        Went::Sent
                    } else {
                        Went::Full
                    }
                }
                UdpEthStep::Local(plan) => self.turn_back_udp(socket_set, &plan),
            }
        }
    }

    /// UDP's turn: its datagrams until it has none (`Nothing`), one
    /// passes its turn (`Retry`), the device takes no frame, or TCP's
    /// egress is due, whose turn follows UDP's (`Sent`). A datagram sent
    /// sets `changed`. Out of line, with its sends in it, so the poll
    /// stays small.
    #[inline(never)]
    pub(crate) fn udp_turn<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
        tcp_due: bool,
        changed: &mut bool,
    ) -> Went {
        let mut sent = false;
        let went = loop {
            match self.udp_step::<D, TM, UM, IS_IP>(timestamp, device, socket_set) {
                Went::Sent => {}
                other => break other,
            }
            sent = true;
            if tcp_due {
                break Went::Sent;
            }
        };
        *changed |= sent;
        went
    }

    /// The link's and IP's own output until they have none; `false` when
    /// the device took no frame. Where IP gave up a message that can never go
    /// and no reply has a place yet, the message behind it goes first: an error
    /// about a datagram that a transport now sends to the host itself needs a place.
    ///
    /// Inlined on 64-bit processors only, as `tcp_step` is.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(
        not(any(feature = "small", target_pointer_width = "32")),
        inline(always)
    )]
    #[cfg_attr(
        all(not(feature = "small"), target_pointer_width = "32"),
        inline(never)
    )]
    pub(crate) fn lower_drain<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        changed: &mut bool,
    ) -> bool {
        loop {
            match Self::lower_step(&mut self.stack, timestamp, device) {
                Went::Sent => *changed = true,
                Went::Full => return false,
                Went::Nothing => {
                    if !self.stack.ip.host.icmp.is_full() || !self.stack.ip_ready() {
                        return true;
                    }
                }
                Went::Retry => return true,
            }
        }
    }

    /// Delivers the TCP segment of `plan` to the host itself, while this egress has
    /// turns left.
    #[cold]
    #[inline(never)]
    fn turn_back_tcp<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        socket_set: &mut SocketSet<TM, UM>,
        plan: &IpPlan,
    ) -> Went {
        if self.local_turns >= LOCAL_TURN_LIMIT {
            return Went::Full;
        }
        let Some(from) = self
            .stack
            .emit_local_tcp_into(&mut socket_set.tcp.host, plan)
        else {
            return Went::Full;
        };
        self.local_turns += 1;
        self.stack
            .deliver_local_scratch(socket_set, from, plan.total);
        Went::Sent
    }

    /// Delivers the UDP datagram of `plan` to the host itself, while this egress has
    /// turns left.
    #[cold]
    #[inline(never)]
    fn turn_back_udp<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        socket_set: &mut SocketSet<TM, UM>,
        plan: &IpPlan,
    ) -> Went {
        if self.local_turns >= LOCAL_TURN_LIMIT {
            return Went::Full;
        }
        let Some(from) = self
            .stack
            .emit_local_udp_into(&mut socket_set.udp.udp, plan)
        else {
            return Went::Full;
        };
        self.local_turns += 1;
        self.stack
            .deliver_local_scratch(socket_set, from, plan.total);
        Went::Sent
    }

    /// The egress of one poll, in the order core's
    /// `Chain<Chain<Link, Ip>, Pair<Tcp, Udp>>` prepares its frames: the
    /// link's and IP's own output first, then the transport whose turn it
    /// is (`Stack::tcp_first`), the other when it has none. A unit the
    /// layers below cannot send yet, or ever (`Retry`), passes the turn.
    /// A transport is asked only when it may have output: TCP when its
    /// egress is due, UDP when a socket has a datagram queued and no send
    /// error waits for its pull.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn egress_loop<
        D: Device + ?Sized,
        TM: TcpMemory,
        UM: UdpMemory,
        const IS_IP: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
        already_changed: bool,
        udp_tx_empty: bool,
    ) -> bool {
        self.local_turns = 0;
        // Ingress and maintenance are complete. Egress cannot enqueue a UDP
        // datagram. A quiet TCP layer can hear only an ICMP error of the
        // host's own in it; the poll's end takes up what TCP reports of it.
        if udp_tx_empty {
            self.egress_for_queues::<D, TM, UM, IS_IP, true, false>(
                timestamp,
                device,
                socket_set,
                already_changed,
            )
        } else if !socket_set.tcp.egress_due(self.stack.last_now()) {
            self.egress_for_queues::<D, TM, UM, IS_IP, false, true>(
                timestamp,
                device,
                socket_set,
                already_changed,
            )
        } else {
            self.egress_with_udp::<D, TM, UM, IS_IP>(timestamp, device, socket_set, already_changed)
        }
    }

    /// Keeps arbitration between the two transports out of either
    /// single-transport poll path.
    #[inline(never)]
    fn egress_with_udp<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
        already_changed: bool,
    ) -> bool {
        self.egress_for_queues::<D, TM, UM, IS_IP, false, false>(
            timestamp,
            device,
            socket_set,
            already_changed,
        )
    }

    /// The egress until the device or the transports stop, resumed after a
    /// refused unit that left the lower layers nothing to send, or one of
    /// IP's own that left another message to send, and when UDP's next
    /// datagram waits for its pull.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn egress_for_queues<
        D: Device + ?Sized,
        TM: TcpMemory,
        UM: UdpMemory,
        const IS_IP: bool,
        const UDP_EMPTY: bool,
        const TCP_IDLE: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
        already_changed: bool,
    ) -> bool {
        let (changed, resume) = self.egress_until_blocked::<D, TM, UM, IS_IP, UDP_EMPTY, TCP_IDLE>(
            timestamp,
            device,
            socket_set,
            already_changed,
        );
        if resume {
            self.resume_egress::<D, TM, UM, IS_IP>(timestamp, device, socket_set);
        }
        changed
    }

    /// Which transport may have output this poll: whether the first turn
    /// goes to TCP or to UDP, and the other's.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn turn<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
        (tcp_due, udp_may): (bool, bool),
        changed: &mut bool,
    ) -> Went {
        if self.stack.tcp_first() {
            let first = if tcp_due {
                self.tcp_turn::<D, TM, UM, IS_IP>(timestamp, device, socket_set, udp_may, changed)
            } else {
                Went::Nothing
            };
            match first {
                Went::Nothing if udp_may => {
                    self.udp_turn::<D, TM, UM, IS_IP>(timestamp, device, socket_set, false, changed)
                }
                went => went,
            }
        } else {
            let first = if udp_may {
                self.udp_turn::<D, TM, UM, IS_IP>(timestamp, device, socket_set, tcp_due, changed)
            } else {
                Went::Nothing
            };
            match first {
                Went::Nothing if tcp_due => {
                    self.tcp_turn::<D, TM, UM, IS_IP>(timestamp, device, socket_set, false, changed)
                }
                went => went,
            }
        }
    }

    /// Delivers what IP owes this host itself, so that none of it is offered to
    /// the device, and then sends until the device or the transports stop.
    /// Whether anything changed, and whether egress is to be resumed: after
    /// a retry when the lower layers had no frame to send, and at the end
    /// when IP or UDP can go on ([`Self::quiet`]).
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn egress_until_blocked<
        D: Device + ?Sized,
        TM: TcpMemory,
        UM: UdpMemory,
        const IS_IP: bool,
        const UDP_EMPTY: bool,
        const TCP_IDLE: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
        already_changed: bool,
    ) -> (bool, bool) {
        if self.stack.inside_due() {
            self.stack.settle_inside(socket_set);
        }
        let mut changed = already_changed;
        if !self.lower_drain(timestamp, device, &mut changed) {
            return self.full(socket_set, changed);
        }
        loop {
            let now = self.stack.last_now();
            socket_set.tcp.now = now;
            let tcp_due = !TCP_IDLE && socket_set.tcp.egress_due(now);
            let udp_may =
                !UDP_EMPTY && socket_set.udp.udp.send_error.is_none() && socket_set.udp.waiting();
            if !tcp_due && !udp_may {
                return self.quiet(socket_set, false, changed);
            }
            let went = self.turn::<D, TM, UM, IS_IP>(
                timestamp,
                device,
                socket_set,
                (tcp_due, udp_may),
                &mut changed,
            );
            match went {
                Went::Sent => changed = true,
                Went::Retry => {
                    changed = true;
                    let more = match Self::lower_step(&mut self.stack, timestamp, device) {
                        Went::Sent => self.lower_drain(timestamp, device, &mut changed),
                        Went::Full => false,
                        Went::Nothing | Went::Retry => return (true, true),
                    };
                    // The unit refused may be UDP's: its socket has the
                    // refusal when the poll returns, frame or no frame.
                    if self.stack.tcp_first() {
                        let _ = socket_set.udp.pull_all(self.stack.last_now());
                    }
                    if !more {
                        return self.full(socket_set, changed);
                    }
                }
                Went::Nothing => return self.quiet(socket_set, udp_may, changed),
                Went::Full => return self.turn_full(socket_set, changed),
            }
        }
    }

    /// What `egress_until_blocked` answers when the device took no frame. TCP
    /// may have connections that this poll did not ask: the text they hold
    /// back waits from here, and every timer due runs all the same. What waits
    /// for a lookup put off is asked for again in the next poll, due now.
    #[cold]
    #[inline(never)]
    fn full<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        socket_set: &mut SocketSet<TM, UM>,
        changed: bool,
    ) -> (bool, bool) {
        if self.stack.lookups_stop() {
            self.stack.link_took(socket_set);
        }
        let now = self.stack.last_now();
        if socket_set.tcp.egress_due(now) {
            socket_set.tcp.host.held_text_waits(now);
            socket_set.tcp.host.run_timers(now);
            socket_set.tcp.touched = true;
        }
        (changed, false)
    }

    /// What `egress_until_blocked` answers when a transport's turn ended it.
    /// The limit of the turns inside the host is no full device: what the
    /// layers below can send still goes.
    #[cold]
    #[inline(never)]
    fn turn_full<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        socket_set: &mut SocketSet<TM, UM>,
        changed: bool,
    ) -> (bool, bool) {
        if self.local_turns >= LOCAL_TURN_LIMIT && self.quiet(socket_set, false, changed).1 {
            return (true, true);
        }
        self.full(socket_set, changed)
    }

    /// What `egress_until_blocked` answers when the transports have nothing
    /// more to send: egress resumes when IP has a message to send now, when
    /// Link holds a notice for IP, and when UDP, asked for a datagram, gave
    /// none and still wants a poll now. Its next datagram may then not go as
    /// it stands, and waits for `pull`. Else lookups put off have their turn:
    /// what waits for them is asked for again.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn quiet<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        socket_set: &mut SocketSet<TM, UM>,
        udp_asked: bool,
        changed: bool,
    ) -> (bool, bool) {
        let resume = self.stack.ip.ready(self.stack.last_now())
            || self.stack.link.owed_up_len > 0
            || (udp_asked && socket_set.udp.udp.wake() == 0);
        if resume {
            return (true, true);
        }
        if self.stack.lookups_next() {
            self.stack.link_took(socket_set);
            return (true, true);
        }
        (changed, false)
    }

    /// Pulls what Link owes IP and UDP its sockets, and goes on sending until
    /// nothing is left to resume for. It ends: lookups put off have their turn
    /// once in a poll, for none is put off from then on; Link has only so many
    /// notices to give at one time, whatever is sent; and past a pull UDP gives
    /// its next datagram or has none to send now, so each other resume follows
    /// a unit sent or refused.
    #[cold]
    #[inline(never)]
    fn resume_egress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) {
        loop {
            let _ = self.pull_phase(socket_set);
            let (_, resume) = self.egress_until_blocked::<D, TM, UM, IS_IP, false, false>(
                timestamp, device, socket_set, true,
            );
            if !resume {
                break;
            }
        }
    }

    /// Sends frames after the clock and configuration are ready.
    #[inline]
    fn ready_egress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        if ACQUIRING {
            let _ = self.prepare_sockets_bootstrap(socket_set);
        }
        let changed = if self.stack.is_ip_medium() {
            self.egress_loop::<D, TM, UM, true>(timestamp, device, socket_set, false, false)
        } else {
            self.egress_loop::<D, TM, UM, false>(timestamp, device, socket_set, false, false)
        } | socket_set.end_egress_poll(self.stack.last_now());
        poll_result_of(changed)
    }

    #[cold]
    #[inline(never)]
    fn acquisition_egress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        let _ = self.prepare_sockets_bootstrap(socket_set);
        let _ = self.pull_phase(socket_set);
        self.ready_egress::<D, TM, UM, true>(timestamp, device, socket_set)
    }

    /// Pulls what the layers owe up and sends the frames the interface and
    /// `sockets` owe, receiving none.
    pub fn poll_egress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        let eff_ts = self.advance_clocks(timestamp, socket_set);
        if self.changed {
            self.routes_due();
        }
        if socket_set.config_gen != self.stack.config_gen() {
            if socket_set.has_ipv4_bootstrap() {
                return self.acquisition_egress(eff_ts, device, socket_set);
            }
            self.sync_sockets_slow(socket_set);
        }
        let _ = self.pull_phase(socket_set);
        self.ready_egress::<D, TM, UM, false>(eff_ts, device, socket_set)
    }
}
