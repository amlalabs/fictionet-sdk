//! The set as the stack's upper layer: IP hands TCP and UDP records to the
//! layers the set holds, and the poll pulls what they owe their sockets.

use fictionet_core::layer::{Arrival, Layer, Learns, PairRefusal, Routed, Takes};
use fictionet_interface_datagrams::{Specific, TooBig, Up, Upward};
use fictionet_interface_datagrams_with_ports::FromUdp;
use fictionet_layer_udp::Bootstrap;

use super::tcp::forget_rooms;
use super::{SocketSet, TcpMemory, UdpError, UdpMemory};
use crate::facade::{aux_gen_set, has_aux_flag, select_transport_wake};
use crate::{IpAbove, IpRefusal, Upper};

impl<TM: TcpMemory, UM: UdpMemory> SocketSet<TM, UM> {
    /// Whether the set may have a UDP binding acquiring IPv4. None may in
    /// memory whose `BOOTSTRAP` is `Off`, and the polls for one are then not in
    /// the program.
    #[inline]
    pub(crate) const fn has_ipv4_bootstrap(&self) -> bool {
        matches!(UM::BOOTSTRAP, Bootstrap::Acquiring) && has_aux_flag(self.config_gen)
    }

    /// Refreshes IPv4 acquisition after a binding may have changed.
    pub(crate) fn refresh_ipv4_bootstrap(&mut self) -> bool {
        let active = self.udp.acquiring();
        self.config_gen = aux_gen_set(self.config_gen, active);
        active
    }

    /// The layers below took an arrival or a record themselves: TCP and UDP
    /// may send what they were told to wait for (`Layer::unblocked`).
    #[cold]
    #[inline(never)]
    pub(crate) fn unblocked_cold(&mut self) {
        self.tcp.mark_input();
        Layer::unblocked(&mut self.tcp.host);
        self.udp.unblock();
    }

    /// What TCP and UDP owe their sockets with no input, as core's `Pair`
    /// pulls it: TCP's reports, then UDP's send errors and the datagram at
    /// the head of a queue UDP may not send as it stands, which UDP drops
    /// and refuses (RFC 1122 section 3.3.4.2). UDP's `pull` answers nothing
    /// while no send error waits and no socket has a datagram queued, so it
    /// is asked only then, and `udp_quiet` says whether it was not.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn pull_transports(&mut self, now: u64) {
        self.pull_tcp(now);
        let quiet = self.udp.udp.send_error.is_none() && !self.udp.waiting();
        self.udp_quiet = quiet;
        if !quiet && self.udp.pull_all(now) {
            self.arrived_changed = true;
        }
    }

    /// Takes TCP's reports up to the sockets they name; a report taken is a
    /// socket changed.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull_tcp(&mut self, now: u64) {
        if self.tcp.pull_reports(now) {
            self.tcp.reported = true;
            self.tcp.touched = true;
        }
    }

    /// A failed IPv6 neighbour resolution, for the transports that wait on
    /// it: a UDP datagram refused for it marks its socket's error.
    #[cold]
    pub(crate) fn report_failed_v6(&mut self, now: u64, hop: u128) {
        self.tcp.host.failed_v6(now, hop);
        self.udp.udp.failed_v6(now, hop);
        while self.udp.udp.send_error.is_some() {
            let _ = self.udp.pull_once(now);
            self.arrived_changed = true;
        }
    }

    /// The end of a poll that sent: a timer that ran in its egress may have
    /// ended a connection, so when TCP's egress ran, its reports are taken
    /// up once more before the poll answers. The poll that ends a connection
    /// tells it.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn end_egress_poll(&mut self, now: u64) -> bool {
        if self.tcp.touched {
            self.pull_tcp(now);
        }
        self.finish_egress_poll()
    }

    /// The end of a poll that takes one frame at most. No connection is asked
    /// for a segment, so what the application's calls left waits from here.
    #[inline]
    pub(crate) fn finish_poll(&mut self, now: u64) -> bool {
        self.tcp.now = now;
        self.tcp.host.held_text_waits(now);
        self.finish_egress_poll()
    }

    /// The end of a poll: whether an arrival, a failed neighbour lookup or a
    /// report of UDP's changed a socket since the last poll's end, or a host
    /// call changed a connection since the last poll or a report of TCP's
    /// came. The room `send_room` gave before now is given up: the poll may
    /// have moved it.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn finish_egress_poll(&mut self) -> bool {
        let changed = self.finish_tcp_poll();
        if self.udp.leaving > 0 {
            self.udp.sweep_leaving();
        }
        changed
    }

    /// The end of a poll, but for UDP's sockets that are leaving.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn finish_tcp_poll(&mut self) -> bool {
        let mut changed = self.arrived_changed;
        self.arrived_changed = false;
        if self.tcp.touched {
            self.tcp.touched = false;
            if self.tcp.room_given {
                self.tcp.room_given = false;
                self.tcp.epoch = self.tcp.epoch.wrapping_add(1);
                if self.tcp.epoch == 0 {
                    forget_rooms(self.tcp.entries.as_mut());
                }
            }
            changed |= self.tcp.called | self.tcp.reported;
            self.tcp.called = false;
            self.tcp.reported = false;
            if self.tcp.pending {
                changed |= self.tcp.settle_pending();
            }
        }
        changed
    }

    /// The earliest transport deadline.
    #[inline]
    pub(crate) fn wake(&self) -> u64 {
        let tcp_wake = if self.tcp.live() {
            Layer::wake(&self.tcp.host)
        } else {
            u64::MAX
        };
        let udp_wake = if self.udp.count > 0 {
            Layer::wake(&self.udp.udp)
        } else {
            u64::MAX
        };
        select_transport_wake(
            self.tcp.count,
            usize::from(self.tcp.pending),
            tcp_wake,
            self.udp.count,
            udp_wake,
        )
    }

    /// A UDP record: a datagram for a socket straight to its queue, the
    /// rest (an ICMP error, an acquisition's datagram) through `arrive`.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive_udp<'a>(&mut self, now: u64, above: IpAbove<'a>) -> Option<IpRefusal<'a>> {
        if let Up::Upward(Upward::Transport { d, .. }) = above
            && !matches!(d.specific, Specific::Acquiring)
        {
            return match self.udp.udp.take(d) {
                Arrival::Up(_) => {
                    self.arrived_changed = true;
                    None
                }
                Arrival::Held | Arrival::Done => None,
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
            };
        }
        self.arrive_udp_cold(now, above)
    }

    #[cold]
    #[inline(never)]
    fn arrive_udp_cold<'a>(&mut self, now: u64, above: IpAbove<'a>) -> Option<IpRefusal<'a>> {
        match Takes::arrive(&mut self.udp.udp, now, above) {
            Arrival::Up(FromUdp::Icmp { handle, e, .. }) => {
                self.udp.note_error(handle, UdpError::Icmp(e.message));
                self.arrived_changed = true;
                None
            }
            Arrival::Up(_) => {
                self.arrived_changed = true;
                None
            }
            Arrival::Held | Arrival::Done => None,
            Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
        }
    }
}

impl<TM: TcpMemory, UM: UdpMemory> Upper for SocketSet<TM, UM> {
    #[allow(clippy::inline_always, reason = "keeps the set's ingress fused")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive<'a>(&mut self, now: u64, above: IpAbove<'a>) -> Option<IpRefusal<'a>> {
        let number = above.protocol();
        if number == fictionet_layer_tcp::PROTOCOL {
            self.arrived_changed = true;
            self.tcp.mark_input();
            if self.tcp.count == 0 {
                self.tcp.pending = true;
            }
            return match Takes::arrive(&mut self.tcp.host, now, above) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        if number == fictionet_layer_udp::PROTOCOL {
            return self.arrive_udp(now, above);
        }
        Some(PairRefusal::Neither(above))
    }

    /// TCP's lesson, else UDP's, as core's `Pair` asks them.
    fn too_big_taken(&mut self) -> Option<TooBig> {
        match self.tcp.host.learned() {
            Some(t) => Some(t),
            None => self.udp.udp.learned(),
        }
    }

    fn unblocked(&mut self) {
        self.unblocked_cold();
    }

    fn failed_v6(&mut self, now: u64, hop: u128) {
        self.report_failed_v6(now, hop);
    }

    #[allow(clippy::inline_always, reason = "two compares when nothing is owed")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, now: u64) {
        self.pull_transports(now);
    }
}
