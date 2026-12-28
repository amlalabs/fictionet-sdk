import TcpLayer.Lemmas.NoHangs.Prepare.Tick.RtoParts

/-! # A retransmission from SND.UNA does not raise a row's weight

`rto_retransmit_weight`: with data outstanding, a retransmission timeout arms
the timer one RTO on (8 less) and moves SND.NXT back to SND.UNA: the cursor
takes the due timeout's part (one flight before and after), the resend cursor
is at most 1, the FIN may go again (2), the path repair is cancelled. A row
with data outstanding has sent its SYN, so it stays `SeatReady`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

theorem rto_retransmit_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row x : conn.Conn B E) {sa : assemble.Runs E} {st en red un rto : U64}
    {cg : congestion.Congestion} {cwr : Bool} {cc : conn.Cc} {t : fictionet_core.rtt.Tcp}
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hreach : reachedAt row.incarnation.timers.retransmit now.val = 1)
    (outstanding : (rtoC row).incarnation.send.max ≠ (rtoC row).incarnation.send.una)
    (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
      (TcpLayerRetransmitTimeout.cutRow (rtoC row) sa st en cg cwr red cc) = ok x)
    (expire : fictionet_core.rtt.Tcp.expire x.incarnation.rtt_config x.incarnation.rtt
      (TcpLayerRetransmitTimeout.synUnacked (rtoC row)) = ok t)
    (rtoMs : conn.Conn.rto_ms iR iM eR eM (TcpLayerRetransmitTimeout.armed (rtoC row) x t un) = ok rto) :
    rowWeight now.val (TcpLayerRetransmitTimeout.rearmed (rtoC row) x t un now rto) ≤
        rowWeight now.val row ∧
      (SeatReady row → SeatReady (TcpLayerRetransmitTimeout.rearmed (rtoC row) x t un now rto)) := by
  obtain ⟨hm_eq, _⟩ := refresh_cold_mask_spec iR iM eR eM _ _ refresh
  have keep {α : Type} (f : conn.Conn B E → α) := congrArg f hm_eq
  have floor := rto_expiry_floor (config := x.incarnation.rtt_config) (est := x.incarnation.rtt)
    (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd)
    (by rw [hm_eq]; exact hmin) expire
  have pos := rto_ms_pos iR iM eR eM _ _ floor rtoMs
  have retry := reachedAt_sat_add_pos now _ pos
  refine ⟨?_, fun hs => ⟨fun hi hst hm => ?_, fun syn => ?_⟩⟩
  rotate_left
  · exfalso
    have e1 : row.incarnation.isn = .Due := (keep fun y => y.incarnation.isn).symm.trans hi
    have e2 : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived := by
      have := (keep fun y => y.incarnation.state).symm
      rcases hst with h | h
      · exact Or.inl (this.trans h)
      · exact Or.inr (this.trans h)
    have e3 : row.incarnation.send.max = row.incarnation.send.iss :=
      ((keep fun y => y.incarnation.send.max).symm.trans hm).trans
        (keep fun y => y.incarnation.send.iss)
    obtain ⟨hu, _⟩ := hs.unsent e1 e2 e3
    exact outstanding (e3.trans hu.symm)
  · exact ((keep fun y => y.incarnation.send.una).trans
      (hs.received ((keep fun y => y.incarnation.state).symm.trans syn))).trans
        (keep fun y => y.incarnation.send.iss).symm
  refine weight_le_retx_drop (keep fun y => y.incarnation.state)
    (keep fun y => y.incarnation.timers.time_wait) (keep fun y => y.incarnation.tw_at_far)
    (le_of_eq (keep probeAnsBit)) (le_of_eq (keep resetBit))
    (le_of_eq (keep fun y => reachedAt y.incarnation.timers.idle now.val))
    (le_of_eq (keep fun y => reachedAt y.incarnation.timers.ack now.val)) retry hreach ?_
  refine fpBody_rearmed_le (keep fun y => y.incarnation.state)
    (keep fun y => y.incarnation.send.una) ?_ (keep fun y => y.incarnation.send.max)
    (keep fun y => y.incarnation.send.iss) (keep fun y => y.incarnation.isn)
    (keep fun y => y.send_buffer) ?_
    (keep fun y => y.flight.retry_end) outstanding (keep fun y => y.incarnation.ack_owed)
    (keep fun y => y.incarnation.timers.ack)
    retry hreach
  · show TcpLayerRetransmitTimeout.nextFrom _ x = _
    unfold TcpLayerRetransmitTimeout.nextFrom
    split
    · rename_i hsyn
      exact (keep fun y => y.incarnation.send.iss).trans hsyn.symm
    · exact keep fun y => y.incarnation.send.una
  · show TcpLayerRetransmitTimeout.resendOf _ _ = _ ∨ TcpLayerRetransmitTimeout.resendOf _ _ = _
    unfold TcpLayerRetransmitTimeout.resendOf
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

end TcpLayerNoHangs
