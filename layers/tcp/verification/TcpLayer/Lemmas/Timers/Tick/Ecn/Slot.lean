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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Late.AnsweredKept

/-! # Phase 4 (`TcpLayerTopTimersTickEcnSlot`): the slot facts after an ECN timer-hold release

The retransmission timer is reached on a row with nothing outstanding and an ECN
timer hold (`ecn.timer_hold = true`): `Conn::tick` (`layers/tcp/src/output.rs`) sets
`timers.retransmit := FAR` and `ecn.timer_hold := false` and refreshes the cold mask.

* `slotInv_ecn_release`: the slot facts of the released row (with `timers.wake`
  settled again) against a reading `cs'` of the log `l ++ es` that replaces the last
  log `inc` of the row's record by `inc'`, given that the released row matches `inc'`
  and `inc'` keeps the agreement, protocol log, pair and start of `inc` and owes
  nothing. With `es = []` and `inc' = inc` it is the release that logs nothing.
-/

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickEcnSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem rrd_of_bit {r r' : conn.Conn Bf Rn} (ho : r'.owes = r.owes)
    (hb : (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.cold_mask.val &&& conn.COLD_DEFERRED.val)) :
    RowReadyOrDeferred r → RowReadyOrDeferred r' := fun hr =>
  hr.elim (fun h => Or.inl (ho.trans h)) (fun h => Or.inr (fun h0 => h (hb.symm.trans h0)))

/-- **The slot facts after an ECN timer-hold release.** `row` (slot `i`, four-tuple,
nothing outstanding) has its retransmission timer stopped, its hold cleared and its
cold mask refreshed (`r`), and `timers.wake` settled again to `w`. The reading `cs'`
of the grown log `l ++ es` replaces the record's last log `inc` by `inc'`, which keeps
the agreement, protocol log, pair and start of `inc`, owes nothing, and is matched by
the released row. -/
theorem slotInv_ecn_release
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row r : conn.Conn Bf Rn} {deadline w reducedUntil : U64}
    {pre : List (Inc Msg)} {inc inc' : Inc Msg}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (hmax : row.send.una = row.send.max) (owes : row.owes = true)
    (deadlineSpec : deadline = seq.FAR ∨
      deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val)
    (hr : conn.Conn.refresh_cold_mask bR bM eR eM
      { row with
        incarnation.timers := { row.timers with retransmit := deadline },
        incarnation.ecn := { row.ecn with timer_hold := false, reduced_until := reducedUntil } } = ok r)
    (hw : w.val = min r.timers.retransmit.val
      (min r.timers.ack.val (min r.timers.time_wait.val
        (min r.timers.persist.val r.timers.idle.val))))
    (hcs : cs (slotRecordId i row) = pre ++ [inc])
    (hcs' : cs' (slotRecordId i row) = pre ++ [inc'])
    (hag : inc'.agreed = inc.agreed) (hpr : inc'.proto = inc.proto)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
      inc'.start.isReopened (inc'.own.any Ev.isRebuilt))
    (hrm' : ∀ mask : U8,
      r = { row with
        incarnation.cold_mask := mask,
        incarnation.timers := { row.timers with retransmit := deadline },
        incarnation.ecn := { row.ecn with timer_hold := false, reduced_until := reducedUntil } } →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row)
        { r with incarnation.timers := { r.timers with wake := w } } inc') :
    SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) clk ro ao i { r with incarnation.timers := { r.timers with wake := w } } ∧
    r = { row with
      incarnation.cold_mask := r.cold_mask,
      incarnation.timers := { row.timers with retransmit := deadline },
      incarnation.ecn := { row.ecn with timer_hold := false, reduced_until := reducedUntil } } ∧
    (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { row with
      incarnation.timers := { row.timers with retransmit := deadline },
      incarnation.ecn := { row.ecn with timer_hold := false, reduced_until := reducedUntil } }
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hm).2
  rw [hm] at hr
  obtain rfl := ok_inj hr
  have hrm := hrm' mask rfl
  refine ⟨?_, rfl, hbit⟩
  set row' : conn.Conn Bf Rn :=
    { row with
      incarnation.cold_mask := mask,
      incarnation.timers := { row.timers with retransmit := deadline, wake := w },
      incarnation.ecn := { row.ecn with timer_hold := false, reduced_until := reducedUntil } } with hrow'
  have hbit' : (mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hbit
  have hsound' : ColdMaskSound row' := hsound
  have hw' : w.val = min deadline.val (min row.timers.ack.val (min row.timers.time_wait.val
      (min row.timers.persist.val row.timers.idle.val))) := hw
  have hrm2 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row' inc' :=
    hrm
  show SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) clk ro ao i row'
  have hrd := rrd_of_bit (r := row) (r' := row') rfl hbit'
  have hid : slotRecordId i row' = slotRecordId i row := rfl
  have hne : row.state ≠ .Closed := ne_closed_of_ft hft
  have hlast : (cs (slotRecordId i row)).getLast? = some inc := by rw [hcs]; simp
  have hact0 : ActiveAt deviceMtu laws cs l i row inc := ⟨hne, hlast, rmi_last_of_slot h hne hlast⟩
  -- every incarnation the released row is active at is `inc'`
  have hlast' : (pre ++ [inc']).getLast? = some inc' := by simp
  have hinc : ∀ inc0, ActiveAt deviceMtu laws cs' (l ++ es) i row' inc0 → inc0 = inc' := by
    rintro inc0 ⟨_, hl0, _⟩
    rw [hid, hcs', hlast'] at hl0
    exact (Option.some.inj hl0).symm
  have hfr := h.slot_wf.connected
  have hnlt : ¬ row.send.una.val < row.send.max.val := by rw [hmax]; exact Nat.lt_irrefl _
  have hgen : row.generation.val > 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, c⟩ := hfr hft
    exact c
  exact
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := fun _ _ hold => by simp [row'] at hold
      row_fresh_isn := h.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (Nat.le_refl _)
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hsound'
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      closed_fin_none := h.closed_fin_none
      iss_lt := h.iss_lt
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
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _, _, _, _⟩ := hfr hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc',
                by rw [hid, hcs', hlast'], hrm2, hgen⟩ }
      reopen_saved_sync := fun inc0 ha htw => by
        have equal := hinc inc0 ha
        subst inc0
        exact h.reopen_saved_sync inc hact0 htw
      rto_floor := fun _ _ finite => by
        rcases deadlineSpec with disabled | armed
        · exact (finite disabled).elim
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rtoMin, _⟩ := hfr hft
          refine ⟨0, Nat.zero_le _, ?_⟩
          rw [armed, Nat.zero_add]
          exact min_le_min ((rtoFloorOf_le _).trans
            ((Nat.max_eq_right rtoMin).le.trans (by omega))) (le_refl _)
      persist_floor := fun _ _ => h.persist_floor inc hact0
      persist_at_una := fun _ _ => h.persist_at_una inc hact0
      time_wait_exact := fun inc0 ha => by
        obtain rfl := hinc inc0 ha
        rw [hag, hpr]
        exact h.time_wait_exact inc hact0
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := h.idle_deadlines_exact
        refine ⟨h1, h2, h3, fun hon => ?_, h5.frame rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
          (ready := fun kept eligible => hrd (kept eligible))⟩
        obtain ⟨hka, hut⟩ := h4 hon
        refine ⟨hka, ?_⟩
        rw [hut]
        have hnlt' : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := hnlt
        unfold userTimeoutDeadline
        simp only [row', conn.Conn.state, conn.Conn.user_timeout_ms, conn.Conn.send, conn.Conn.probe_answered,
          conn.Conn.keep_alive_ms, conn.Conn.probes_unanswered,
          conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt, hnlt', ↓reduceIte]
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := hw'
      owed_conn_replies := fun inc0 ha hne0 => by
        obtain rfl := hinc inc0 ha
        rw [hag, hpr] at hne0
        rcases h.owed_conn_replies inc hact0 hne0 with ready | held
        · exact Or.inl (hrd ready)
        · exact absurd held.una_lt_max hnlt
      active_open_syn_due := fun _ _ hs hn => (h.active_open_syn_due inc hact0 hs hn).elim
        (fun r => Or.inl (hrd r)) (fun flight => absurd flight.1 hnlt)
      ack_deadline_armed := fun inc0 idx rx ha hrx hn hno => by
        obtain rfl := hinc inc0 ha
        rw [hpr] at hrx hno
        rw [hag, hpr] at hn
        rw [hag] at hno
        obtain ⟨n1, n2, n3, hd⟩ := h.ack_deadline_armed inc idx rx hact0 hrx hn hno
        refine ⟨n1, n2, n3, ?_⟩
        rcases hd with hd | ⟨x, y, z⟩ | hd
        · exact Or.inl hd
        · refine Or.inr (Or.inl ⟨x, fun h0 => y (hbit'.symm.trans h0), ?_⟩)
          rcases z with z | z
          · exact Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right z)
          · exact Or.inr z
        · exact Or.inr (Or.inr hd)
      unacked_rto_armed := fun inc0 t0 ha ht0 => by
        obtain rfl := hinc inc0 ha
        rw [hag, hpr] at ht0
        exact absurd (h.unacked_rto_armed inc t0 hact0 ht0).1 hnlt
      unacked_retransmit_armed := fun _ _ hlt => absurd hlt hnlt
      zwp_armed := fun _ _ _ _ _ =>
        ⟨fun _ => Or.inl (Or.inl owes), fun _ => Or.inl (Or.inl owes)⟩
      fin_queued_progress := fun _ _ _ => Or.inl (Or.inl owes)
      fin_queued_ready := fun _ _ _ _ _ _ => .inl (Or.inl owes)
      text_kept := fun _ _ => .of_ready (Or.inl owes)
      resend_kept := fun inc0 ha => by
        obtain rfl := hinc inc0 ha
        exact .of_idle hmax
          (TcpLayerLetGo.answered_of_idle (by
            rw [hag, hpr]
            exact Option.eq_none_iff_forall_ne_some.mpr fun t0 out => hnlt (h.unacked_rto_armed inc t0 hact0 out).1))
          (h.resend_kept inc hact0).stamps.come
      unsent_progress := fun _ _ _ _ _ _ => Or.inl (Or.inl owes)
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc0 ha hnp => by
        obtain rfl := hinc inc0 ha
        exact absurd hno' hnp }

end

#print axioms slotInv_ecn_release

end TcpLayerTopTimersTickEcnSlot
