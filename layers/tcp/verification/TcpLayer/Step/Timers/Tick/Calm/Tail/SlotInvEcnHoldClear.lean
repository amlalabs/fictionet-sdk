import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Calm.Tail.SlotInvTickTail
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCalmTail

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem rrd_of_bit {r r' : conn.Conn Bf Rn} (ho : r'.owes = r.owes)
    (hb : (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.cold_mask.val &&& conn.COLD_DEFERRED.val)) :
    RowReadyOrDeferred r → RowReadyOrDeferred r' := fun hr =>
  hr.elim (fun h => Or.inl (ho.trans h)) (fun h => Or.inr (fun h0 => h (hb.symm.trans h0)))

/-- **ECN timer-hold release.** The retransmission timer is reached on a row with
nothing outstanding (`send.una = send.max`) and no hold set (`ecn.timer_hold = false`):
`Conn::tick` stops the timer, clears the hold and refreshes the cold mask. With
`timers.wake` settled again to `w`, the slot facts hold. -/
theorem slotInv_ecn_hold_clear
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row r : conn.Conn Bf Rn} {w : U64}
    (h : SlotInv laws config key cookieKey cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (hmax : row.send.una = row.send.max) (hhold : row.ecn.timer_hold = false)
    (hr : conn.Conn.refresh_cold_mask bR bM eR eM
      { row with
        incarnation.timers := { row.timers with retransmit := seq.FAR },
        incarnation.ecn := { row.ecn with timer_hold := false } } = ok r)
    (hw : w.val = min r.timers.retransmit.val
      (min r.timers.ack.val (min r.timers.time_wait.val
        (min r.timers.persist.val r.timers.idle.val)))) :
    SlotInv laws config key cookieKey cs l clk ro ao i { r with incarnation.timers := { r.timers with wake := w } } ∧
    r = { row with
      incarnation.cold_mask := r.cold_mask,
      incarnation.timers := { row.timers with retransmit := seq.FAR },
      incarnation.ecn := { row.ecn with timer_hold := false } } ∧
    (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { row with
      incarnation.timers := { row.timers with retransmit := seq.FAR },
      incarnation.ecn := { row.ecn with timer_hold := false } }
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hm).2
  rw [hm] at hr
  obtain rfl := ok_inj hr
  refine ⟨?_, rfl, hbit⟩
  have hbit' : (mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hbit
  have hsound' : ColdMaskSound
      ({ row with
        incarnation.cold_mask := mask,
        incarnation.timers := { row.timers with retransmit := seq.FAR, wake := w },
        incarnation.ecn := { row.ecn with timer_hold := false } } : conn.Conn Bf Rn) := hsound
  have hw' : w.val = min seq.FAR.val (min row.timers.ack.val (min row.timers.time_wait.val
      (min row.timers.persist.val row.timers.idle.val))) := hw
  show SlotInv laws config key cookieKey cs l clk ro ao i
    { row with
      incarnation.cold_mask := mask,
      incarnation.timers := { row.timers with retransmit := seq.FAR, wake := w },
      incarnation.ecn := { row.ecn with timer_hold := false } }
  have hrd := rrd_of_bit (r := row)
    (r' := { row with
      incarnation.cold_mask := mask,
      incarnation.timers := { row.timers with retransmit := seq.FAR, wake := w },
      incarnation.ecn := { row.ecn with timer_hold := false } }) rfl hbit'
  have hfr := h.slot_wf.connected
  have hnlt : ¬ row.send.una.val < row.send.max.val := by rw [hmax]; exact Nat.lt_irrefl _
  have hnlt2 : ¬ row.send.una.val < row.send.next.val := by
    obtain ⟨_, _, _, a4, _⟩ := hfr hft
    rw [hmax]; omega
  exact
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := fun _ _ hold _ => by cases hold
      row_fresh_isn := h.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (Nat.le_refl _)
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hsound'
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      next_rtt_default := h.next_rtt_default
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := { h.slot_wf with
          closed := fun hc => absurd hc (ne_closed_of_ft hft)
          listener := fun hl => absurd hl (ne_listen_of_ft hft)
          connected := fun hf => by
              obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm', c⟩ := hfr hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
                rmi_wake_set w (TcpLayerTopTimersTickRfc.rmi_ecn_hold_clear (row := row) (mask := mask) hm' hhold),
                c⟩ }
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (activeAt_back' h ha rfl rfl)
      rto_floor := fun _ _ hne => (hne rfl).elim
      persist_floor := fun inc ha => h.persist_floor inc (activeAt_back' h ha rfl rfl)
      persist_at_una := fun inc ha => h.persist_at_una inc (activeAt_back' h ha rfl rfl)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (activeAt_back' h ha rfl rfl)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := hw'
      owed_conn_replies := fun inc ha hne =>
        (h.owed_conn_replies inc (activeAt_back' h ha rfl rfl) hne).elim (fun r => Or.inl (hrd r))
          (fun held => absurd held.una_lt_max hnlt)
      active_open_syn_due := fun inc ha hs hn =>
        (h.active_open_syn_due inc (activeAt_back' h ha rfl rfl) hs hn).elim (fun r => Or.inl (hrd r))
          (fun flight => absurd flight.1 hnlt)
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨n1, n2, n3, hd⟩ := h.ack_deadline_armed inc idx rx (activeAt_back' h ha rfl rfl) hrx hn hno
        refine ⟨n1, n2, n3, ?_⟩
        rcases hd with hd | ⟨x, y, z⟩ | hd
        · exact Or.inl hd
        · exact Or.inr (Or.inl ⟨x, fun h0 => y (hbit'.symm.trans h0), z⟩)
        · exact Or.inr (Or.inr hd)
      unacked_rto_armed := fun inc t0 ha ht0 =>
        absurd (h.unacked_rto_armed inc t0 (activeAt_back' h ha rfl rfl) ht0).1 hnlt
      unacked_retransmit_armed := fun _ _ hlt => absurd hlt hnlt
      zwp_armed := fun inc b ha hp hpos => by
        obtain ⟨z1, _⟩ := h.zwp_armed inc b (activeAt_back' h ha rfl rfl) hp hpos
        refine ⟨fun he => ?_, fun hlt => absurd hlt hnlt2⟩
        rcases z1 he with r | p | flight | sat
        · exact Or.inl (hrd r)
        · exact Or.inr (Or.inl p)
        · exact absurd flight.1 hnlt
        · exact Or.inr (Or.inr (Or.inr (sat.of_frame (le_refl _) (fun hh => by rw [hhold] at hh; cases hh) (le_refl _))))
      fin_queued_progress := fun inc ha hq =>
        (h.fin_queued_progress inc (activeAt_back' h ha rfl rfl) hq).imp hrd
          (fun rest => rest.imp id (fun q => Or.imp (fun (a : TcpLayerTopInv.QueuedTimerArmed row) => TcpLayerTopInv.QueuedTimerArmed.of_frame (before := row) a id (fun hh => by rw [hhold] at hh; cases hh)) id q))
      fin_queued_ready := fun inc ha hq hm hl hfree =>
        hrd (h.fin_queued_ready inc (activeAt_back' h ha rfl rfl) hq hm hl hhold)
      unsent_progress := fun inc ha hf hs hp he =>
        (h.unsent_progress inc (activeAt_back' h ha rfl rfl) hf hs hp he).imp hrd
          (fun q => Or.imp (fun (a : TcpLayerTopInv.QueuedTimerArmed row) => TcpLayerTopInv.QueuedTimerArmed.of_frame (before := row) a id (fun hh => by rw [hhold] at hh; cases hh)) id q)
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (activeAt_back' h ha rfl rfl) }

end

#print axioms slotInv_ecn_hold_clear
end TcpLayerTopTimersTickCalmTail
