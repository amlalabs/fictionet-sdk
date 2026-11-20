//! The established-state fast path: an in-order segment that carries text
//! or acknowledges something, in an ESTABLISHED connection with nothing
//! else under way. `fast_segment` is `segment` with the tests the guard
//! has already answered left out: it runs the same steps in the same order
//! and writes the same fields, so it gives `segment`'s result
//! (`fast_eq_general` in the proofs).

use super::*;

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    S: Services<B>,
    const SLOTS: usize,
    const SENT: usize,
    const SACK_WORDS: usize,
    const RECV: usize,
    const RECV_WORDS: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> Tcp<B, S, SLOTS, SENT, SACK_WORDS, RECV, RECV_WORDS, IPQ, USERQ, DEFER>
{
    /// Whether `a` (its payload's bounds already normalized) takes the fast
    /// path. ESTABLISHED; ACK, and PSH at most, at RCV.NXT; the last of its
    /// batch with none pending; no quiet time, timestamps, ECN, SACK
    /// blocks, FIN (sent or held), fast recovery or return route; a window
    /// to take text into; an ACK the general path processes; and not a bare
    /// ACK at SND.UNA, which may be a duplicate.
    pub(crate) fn fast_guard(&self, a: &Arrival<B>) -> bool {
        let t = &self.tcb;
        let p = &a.segment;
        if (t.state != State::Established) | ((p.flags & !flags::PSH) != flags::ACK) {
            return false;
        }
        if a.more
            | a.return_route.is_some()
            | t.batch_pending
            | (self.deferred_len != 0)
            | (self.releasing != 0)
            | t.quiet_until.is_some()
            | t.timestamps_active
            | t.ecn_active
            | (p.options.sack_len != 0)
            | t.fin_seq.is_some()
            | t.held_fin.is_some()
            | t.congestion.fast_recovery
            | (p.seq != wire(t.rcv_next))
            | (p.payload.is_empty() & (p.ack == wire(t.snd_una)))
            | (t.honored_window() == 0)
        {
            return false;
        }
        ack_action(
            t.ack_mitigation,
            false,
            wire(t.snd_una),
            wire(t.snd_next),
            t.max_window,
            p.ack,
        ) == AckAction::Process
    }

    /// `segment` for an arrival the guard admits: the path MTU, the ACK
    /// (RFC 9293 section 3.10.7.4 step five, RFC 5681 section 3.1), the
    /// text, the keep-alive restart. Returns the R2 refresh flag.
    pub(crate) fn fast_segment(&mut self, arrival: &Arrival<B>) -> bool {
        let p = &arrival.segment;
        let mtu = self.tcb.path_mtu;
        self.update_path(mtu);
        let ack = lift_seq(self.tcb.snd_una, p.ack);
        let refresh = self.fast_ack(p, ack);
        let need = self.receive_text(p);
        self.acknowledge(need);
        let now = self.tcb.now;
        self.tcb.last_received = now;
        self.tcb.keep_probes = 0;
        self.tcb.set_deadline(KEEP, None);
        refresh
    }

    /// `receive_ack` for an ACK the guard admits, and `complete_ack`'s R2
    /// refresh flag: not a duplicate, no ECN echo, no FIN to cover.
    #[inline(always)]
    fn fast_ack(&mut self, p: &Segment<B>, ack: u64) -> bool {
        let before = self.ack_before();
        self.fast_advance(p, ack);
        self.ack_window(p, ack, &before);
        self.push_fx(Fx::PathAck(wire(ack)));
        if self.tcb.state == State::Closed {
            self.tell(Notice::Closed);
        }
        let t = &self.tcb;
        let beyond = (t.snd_una + t.snd_window < t.snd_next) | (t.snd_window == 0);
        (before.snd_una <= ack) & (ack <= before.snd_next) & beyond
    }

    /// `ack_advance` for an ACK with no SACK blocks that is not a duplicate.
    #[inline(always)]
    fn fast_advance(&mut self, p: &Segment<B>, ack: u64) {
        let una = self.tcb.snd_una;
        let next = self.tcb.snd_next;
        let advanced = (una < ack) & (ack <= next);
        let reported = self.tcb.sack_reported | (p.options.sack_len != 0);
        let c = if advanced {
            new_ack(
                self.tcb.congestion,
                &self.choice,
                self.tcb.byte_counting,
                self.acked_text(ack),
            )
        } else {
            self.tcb.congestion
        };
        if advanced {
            self.take_ack(p, una, ack);
        }
        self.tcb.congestion = c;
        self.tcb.sack_reported = reported;
    }
}
