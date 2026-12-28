import TcpLayer.Effect.Output.ProbeStep
import TcpLayer.Lemmas.Timers.Waits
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Output.Probing
import TcpLayer.Lemmas.Data.Tick.ProbeTimeoutSpec

/-! # Phase 4 `output.Conn.tick` specification (`TcpLayerTopTimersTickRto`)

Full branch decomposition of `output.Conn.tick` and `tick_if_not_deferred`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTier1 (releasedEcn)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-! ## 5. `output.Conn.tick` and `tick_if_not_deferred` -/

/-- Exact branch decomposition of `output.Conn.tick`:
1. Early return (neither `timers.wake` reached nor `time_wait_due`): only `now := max row.now now`.
2. `time_wait_due = true`: closes row via `close_row` with `CloseReport.Normal`, `pending = true`.
3. A due released FIN-WAIT-2 row drops its queues and closes silently.
4. `idle_due` closes (`closed = true`): returns the closed row from `idle_due`.
5. Non-closing tick: runs `idle_due` (`closed = false`), optional `retransmit_timeout` (when
   `una < max`) or ECN-hold clear (when `una = max`), optional `incarnation.ack_owed := true` (`timers.ack := FAR`),
   optional `timers.persist := FAR`, and `Timers.settle`. -/

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- The idle hold releases the ECN wait, using a retained first handoff to
restore the ordinary deadline before checking whether its retry is due. -/
def tickEcnRelease {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) : Result (conn.Conn B E) := do
  let cleared : conn.Conn B E := { row with incarnation.ecn.timer_hold := false }
  let deferred := match row.retrans.first_handoff with
    | .None => false
    | .Deferred => true
  let deadline ← if deferred then do
      let rto ← conn.Conn.rto_ms bR bM eR eM cleared
      ok (core.num.U64.saturating_add row.retrans.retry_since rto)
    else ok seq.FAR
  let due ← seq.reached deadline now
  let ready ← conn.Conn.refresh_cold_mask bR bM eR eM
    { row with
      incarnation.timers.retransmit := deadline,
      incarnation.ecn := if !deferred || due then releasedEcn row else cleared.ecn }
  if due then output.Conn.retransmit_timeout bR bM eR eM ready now else ok ready

/-- The extracted release retains the handoff marker while preparing the row. -/
def tickEcnReleaseNative {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) : Result (conn.Conn B E) := do
  let (fh, deferred) ←
    match row.incarnation.retrans.first_handoff with
    | .None => ok (conn.FirstHandoff.None, false)
    | .Deferred => ok (conn.FirstHandoff.Deferred, true)
  let deadline ←
    if deferred then do
      let rto ← conn.Conn.rto_ms bR bM eR eM
        { row with
          incarnation.retrans.first_handoff := fh,
          incarnation.ecn.timer_hold := false }
      ok (core.num.U64.saturating_add row.incarnation.retrans.retry_since rto)
    else ok seq.FAR
  let due ← seq.reached deadline now
  let reduced ← if !deferred || due then conn.Sending.data_end row.send
    else ok row.ecn.reduced_until
  let ready ← conn.Conn.refresh_cold_mask bR bM eR eM
    { row with
      incarnation.timers.retransmit := deadline,
      incarnation.retrans.first_handoff := fh,
      incarnation.ecn := { row.ecn with timer_hold := false, reduced_until := reduced } }
  if due then output.Conn.retransmit_timeout bR bM eR eM ready now else ok ready

theorem tickEcnRelease_native_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    tickEcnReleaseNative bR bM eR eM row now = tickEcnRelease bR bM eR eM row now := by
  have read (fh : conn.FirstHandoff) (eq : row.retrans.first_handoff = fh)
      (deadline : U64) (ecn : conn.EcnState) :
      ({ row with
          incarnation.timers.retransmit := deadline,
          incarnation.retrans.first_handoff := fh,
          incarnation.ecn := ecn } : conn.Conn B E) =
        { row with incarnation.timers.retransmit := deadline, incarnation.ecn := ecn } := by
    rw [← eq]
  have clear (fh : conn.FirstHandoff) (eq : row.retrans.first_handoff = fh) :
      ({ row with
          incarnation.retrans.first_handoff := fh,
          incarnation.ecn.timer_hold := false } : conn.Conn B E) =
        { row with incarnation.ecn.timer_hold := false } := by rw [← eq]
  unfold tickEcnReleaseNative tickEcnRelease
  cases mark : row.incarnation.retrans.first_handoff
  · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, Bool.not_false, Bool.true_or,
      ↓reduceIte, TcpLayerTier1.eceDataEnd_read, read _ mark, releasedEcn]
  · simp only [bind_ok, uncurry_apply_pair, Bool.not_true, Bool.false_or, ↓reduceIte, clear _ mark]
    congr 1
    funext rto
    congr 1
    funext due
    cases due <;> simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTier1.eceDataEnd_read,
      bind_ok, read _ mark, releasedEcn]
/-- An idle hold with no handoff disarms the retransmission timer. -/
theorem tickEcnRelease_no_handoff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (none : row.retrans.first_handoff = .None) :
    tickEcnRelease bR bM eR eM row now =
      conn.Conn.refresh_cold_mask bR bM eR eM
        { row with
          incarnation.timers.retransmit := seq.FAR,
          incarnation.ecn := releasedEcn row } := by
  have finite : ¬ (seq.FAR.val ≤ now.val ∧ seq.FAR.val < seq.FAR.val) :=
    fun h => Nat.lt_irrefl _ h.2
  simp only [tickEcnRelease, none, Bool.false_eq_true, ↓reduceIte, bind_ok,
    TcpLayerTier1.seq_reached_eq, decide_eq_false finite, Bool.not_false, Bool.true_or]
  obtain ⟨_, refreshed, _⟩ := refresh_cold_mask_spec bR bM eR eM
    { row with incarnation.timers.retransmit := seq.FAR, incarnation.ecn := releasedEcn row }
  rw [refreshed, bind_ok]

/-- A deferred release records a reduction only when the retained retry is due. -/
def deferredReleaseEcn {B E : Type} (row : conn.Conn B E) (deadline now : U64) : conn.EcnState :=
  if deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val then releasedEcn row
  else { row.ecn with timer_hold := false }

theorem deferredReleaseEcn_hold_cleared {B E : Type}
    (row : conn.Conn B E) (deadline now : U64) :
    (deferredReleaseEcn row deadline now).timer_hold = false := by
  unfold deferredReleaseEcn
  split <;> rfl

/-- A retained first handoff reuses its origin and the current RTO.
Only a finite reached deadline enters the ordinary timeout handler. -/
theorem tickEcnRelease_deferred_step {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (pending : row.retrans.first_handoff = .Deferred) :
    ∃ mask deadline,
      let ready : conn.Conn B E := { row with
        incarnation.ecn := deferredReleaseEcn row deadline now,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask }
      deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val ∧
      conn.Conn.refresh_cold_mask bR bM eR eM
        { row with
          incarnation.ecn := deferredReleaseEcn row deadline now
          incarnation.timers.retransmit := deadline } = ok ready ∧
      tickEcnRelease bR bM eR eM row now =
        if deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val then
          output.Conn.retransmit_timeout bR bM eR eM ready now
        else ok ready := by
  let cleared : conn.Conn B E := { row with incarnation.ecn.timer_hold := false }
  obtain ⟨rto, hRto, val⟩ := TcpEffect.rto_ms_exists bR bM eR eM cleared
  let deadline := core.num.U64.saturating_add row.retrans.retry_since rto
  let pre : conn.Conn B E := { row with
    incarnation.timers.retransmit := deadline, incarnation.ecn := deferredReleaseEcn row deadline now }
  obtain ⟨mask, hMask, _⟩ := refresh_cold_mask_spec bR bM eR eM pre
  refine ⟨mask, deadline, ?_, hMask, ?_⟩
  · unfold deadline
    rw [u64_sat_add_val, val]
    change min (row.retrans.retry_since.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val = _
    omega
  · have hRto' : conn.Conn.rto_ms bR bM eR eM
        { row with incarnation.ecn.timer_hold := false } = ok rto := hRto
    have read : seq.reached deadline now =
        ok (decide (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val)) := TcpLayerTier1.seq_reached_eq _ _
    have deadlineEq : deadline = core.num.U64.saturating_add row.retrans.retry_since rto := rfl
    dsimp only [pre] at hMask
    by_cases due : deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val
    · rw [ite_eq_left due]
      simp only [deferredReleaseEcn, ite_eq_left due] at hMask ⊢
      simp only [tickEcnRelease, pending, ↓reduceIte, hRto', bind_ok, ← deadlineEq, read,
        decide_eq_true due, Bool.not_true, Bool.false_or, hMask]
    · rw [ite_eq_right due]
      simp only [deferredReleaseEcn, ite_eq_right due] at hMask ⊢
      simp only [tickEcnRelease, pending, ↓reduceIte, hRto', bind_ok, ← deadlineEq, read,
        decide_eq_false due, Bool.not_true, Bool.false_or, Bool.false_eq_true, hMask]

/-- The retained handoff deadline determines whether the tick invokes the
ordinary timeout handler immediately. -/
theorem tickEcnRelease_deferred {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (pending : row.retrans.first_handoff = .Deferred) :
    ∃ mask deadline,
      let ready : conn.Conn B E := { row with
        incarnation.ecn := deferredReleaseEcn row deadline now,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask }
      deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val ∧
      tickEcnRelease bR bM eR eM row now =
        if deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val then
          output.Conn.retransmit_timeout bR bM eR eM ready now
        else ok ready := by
  obtain ⟨mask, deadline, read, _, run⟩ :=
    tickEcnRelease_deferred_step bR bM eR eM row now pending
  exact ⟨mask, deadline, read, run⟩

theorem output_tick_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.incarnation.state → row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row)) :
    let now' : U64 := if row.now.val < now.val then now else row.now
    let row0 : conn.Conn B E := { row with now := now' }
    let twDue : Prop := row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))
    let wakeDue : Prop := TcpEffect.tickWakeDue row now = true
    let orphanDue : Prop := TcpEffect.isFinWait2Due row now = true
    ∃ row',
      output.Conn.tick bR bM eR eM row now = ok row' ∧
      (¬ wakeDue ∧ ¬ twDue → row' = row0) ∧
      (twDue →
        arrive.Conn.close_row bR bM eR eM
          { row0 with
            owes := true,
            reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } = ok row') ∧
      ((wakeDue ∧ ¬ twDue ∧ orphanDue) →
        alive.Conn.flush_and_close bR bM eR eM { row0 with owes := true } = ok row') ∧
      ((wakeDue ∧ ¬ twDue ∧ ¬ orphanDue) →
        ∃ closed row1,
          alive.Conn.idle_due bR bM eR eM { row0 with owes := true } now = ok (closed, row1) ∧
          (closed = true → row' = row1) ∧
          (closed = false →
            ∃ row2,
              (if row1.incarnation.timers.retransmit.val ≤ now.val ∧ row1.incarnation.timers.retransmit.val < seq.FAR.val then
                if (decide (row1.send.max = row1.send.una) && row1.incarnation.ecn.timer_hold) = true then
                  tickEcnRelease bR bM eR eM row1 now = ok row2
                else output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
               else row2 = row1) ∧
              ∃ (ack_owed' : Bool) (ack_t' persist_t' wake_t' : U64),
                (if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val
                 then ack_owed' = true ∧ ack_t' = seq.FAR
                 else ack_owed' = row2.incarnation.ack_owed ∧ ack_t' = row2.incarnation.timers.ack) ∧
                (if (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
                    (¬ TcpLayerTopTimersWaits.Waits row2 ∨
                     row2.send.max ≠ row2.send.una ∨
                     row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
                 then persist_t' = seq.FAR
                 else persist_t' = row2.incarnation.timers.persist) ∧
                wake_t'.val = min row2.incarnation.timers.retransmit.val
                  (min ack_t'.val (min row2.incarnation.timers.time_wait.val
                    (min persist_t'.val row2.incarnation.timers.idle.val))) ∧
                ((row2.incarnation.timers.persist.val ≤ now.val ∧
                    row2.incarnation.timers.persist.val < seq.FAR.val →
                    TcpEffect.probing
                      { row2 with
                        incarnation.ack_owed := ack_owed',
                        incarnation.timers := { row2.incarnation.timers with ack := ack_t' } } = false) →
                  row' = { row2 with
                    incarnation.ack_owed := ack_owed',
                    incarnation.timers := { row2.incarnation.timers with ack := ack_t', persist := persist_t', wake := wake_t' } }) ∧
                (row2.incarnation.timers.persist.val ≤ now.val ∧
                    row2.incarnation.timers.persist.val < seq.FAR.val →
                  TcpEffect.probing
                    { row2 with
                      incarnation.ack_owed := ack_owed',
                      incarnation.timers := { row2.incarnation.timers with ack := ack_t' } } = true →
                  TcpEffect.ProbingTail bR bM eR eM
                    { row2 with
                      incarnation.ack_owed := ack_owed',
                      incarnation.timers := { row2.incarnation.timers with ack := ack_t' } }
                    now row'))) := by
  dsimp only
  set now' : U64 := if row.now.val < now.val then now else row.now
  have hnow_eq : TcpEffect.tickClock row now = now' := by
    unfold TcpEffect.tickClock
    by_cases h : row.now.val < now.val
    · have hgt : now > row.now := by simpa [uscalar_gt_iff] using h
      simp [now', h, hgt]
    · have hngt : ¬ (now > row.now) := by simpa [uscalar_gt_iff] using h
      simp [now', h, hngt]
  set row0 : conn.Conn B E := { row with now := now' }
  have hclocked_eq : TcpEffect.tickClocked row now = row0 := by
    unfold TcpEffect.tickClocked
    rw [hnow_eq]
  have howed_eq : TcpEffect.tickOwedRow row now = { row0 with owes := true } := by
    unfold TcpEffect.tickOwedRow
    rw [hnow_eq]
  have htwclose_eq : TcpEffect.tickTwCloseRow row now =
      { row0 with
        owes := true,
        reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } := by
    unfold TcpEffect.tickTwCloseRow
    rw [hnow_eq]
  obtain ⟨tw_b, htw_eq, htw_iff⟩ := time_wait_due_spec bR bM eR eM row0 now
  have htw_eq' : conn.Conn.time_wait_due bR bM eR eM (TcpEffect.tickClocked row now) now = ok tw_b := by
    rw [hclocked_eq]; exact htw_eq
  set twDue : Prop := row.incarnation.state = conn.State.TimeWait ∧
    ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
     (now = seq.FAR ∧ row.incarnation.tw_at_far = true))
  have htw_iff' : tw_b = true ↔ twDue := htw_iff
  set wakeDue : Prop := TcpEffect.tickWakeDue row now = true
  set orphanDue : Prop := TcpEffect.isFinWait2Due row now = true
  have ⟨wake, wakeRead⟩ : ∃ wake, seq.reached row.incarnation.timers.wake now = ok wake :=
    ⟨_, TcpLayerTier1.seq_reached_eq _ _⟩
  -- Helper for the active body when `wakeDue ∨ twDue`.
  have hbody_tw : twDue →
      ∃ row', arrive.Conn.close_row bR bM eR eM
        { row0 with
          owes := true,
          reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } = ok row' := by
    intro _
    obtain ⟨_, row', _, hcl, _, _, _, _, _⟩ := close_row_spec bR bM eR eM
      { row0 with
        owes := true,
        reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } }
    exact ⟨row', hcl⟩
  have hbody_not_tw :
      ∃ closed row1,
        alive.Conn.idle_due bR bM eR eM { row0 with owes := true } now = ok (closed, row1) ∧
        (closed = false →
          ∃ row2,
            (if row1.incarnation.timers.retransmit.val ≤ now.val ∧ row1.incarnation.timers.retransmit.val < seq.FAR.val then
              if (decide (row1.send.max = row1.send.una) && row1.incarnation.ecn.timer_hold) = true then
                tickEcnRelease bR bM eR eM row1 now = ok row2
              else output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
             else row2 = row1) ∧
            TcpEffect.TickRetransRun bR bM eR eM row1 now row2) := by
    have hidle_ex0 :
        ({ row0 with owes := true } : conn.Conn B E).timers.idle.val =
          min ({ row0 with owes := true } : conn.Conn B E).keep_alive_at.val
              ({ row0 with owes := true } : conn.Conn B E).user_timeout_at.val ∧
        (({ row0 with owes := true } : conn.Conn B E).idle = conn.Idle.Off →
          ({ row0 with owes := true } : conn.Conn B E).keep_alive_at = seq.FAR ∧
          ({ row0 with owes := true } : conn.Conn B E).user_timeout_at = seq.FAR) ∧
        (({ row0 with owes := true } : conn.Conn B E).idle = conn.Idle.On →
          ({ row0 with owes := true } : conn.Conn B E).keep_alive_at.val =
            keepAliveDeadline { row0 with owes := true } ∧
          ({ row0 with owes := true } : conn.Conn B E).user_timeout_at.val =
            userTimeoutDeadline { row0 with owes := true }) := by
      exact hidle_exact
    obtain ⟨closed, row1, hidle_eq, _, hidle_f⟩ :=
      idle_due_spec bR bM eR eM { row0 with owes := true } now hiss hidle_ex0
    refine ⟨closed, row1, hidle_eq, fun hcl_f => ?_⟩
    obtain ⟨_, hrow1_shape⟩ := hidle_f hcl_f
    have hrow1_send : row1.send = row.send := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have hrow1_cong : row1.congestion = row.congestion := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have hrow1_cfg : row1.rtt_config = row.rtt_config := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have hrow1_rtt : row1.rtt = row.rtt := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have hretry (wait : conn.Conn B E) (hs : wait.send = row1.send)
        (hc : wait.congestion = row1.congestion) (hf : wait.rtt_config = row1.rtt_config)
        (hr : wait.rtt = row1.rtt) :
        ∃ row2, output.Conn.retransmit_timeout bR bM eR eM wait now = ok row2 := by
      obtain ⟨row2, run, _, _⟩ := retransmit_timeout_spec bR bM eR eM wait now
        (by rw [hs, hrow1_send]; exact huna) (by rw [hs, hrow1_send]; exact hdiff)
        (by rw [hc, hrow1_cong]; exact hmss) (by rw [hf, hrow1_cfg]; exact hcfg)
        (by rw [hf, hrow1_cfg]; exact hvalid) (by rw [hr, hrow1_rtt]; exact hbounded)
        (by rw [hr, hrow1_rtt]; exact hrto_lo) (by rw [hr, hrow1_rtt]; exact hrto_hi)
      exact ⟨row2, run⟩
    by_cases hret : row1.incarnation.timers.retransmit.val ≤ now.val ∧ row1.incarnation.timers.retransmit.val < seq.FAR.val
    · have hret_due : seq.reached row1.incarnation.timers.retransmit now = ok true := by
        rw [TcpLayerTier1.seq_reached_eq]; simp [hret]
      by_cases hold : (decide (row1.send.max = row1.send.una) && row1.incarnation.ecn.timer_hold) = true
      · cases mark : row1.incarnation.retrans.first_handoff
        · have hrel := tickEcnRelease_no_handoff bR bM eR eM row1 now mark
          obtain ⟨mask, refreshed, _⟩ := refresh_cold_mask_spec bR bM eR eM
            { row1 with
              incarnation.timers.retransmit := seq.FAR,
              incarnation.ecn := releasedEcn row1 }
          have hpre : { row1 with
              incarnation.timers.retransmit := seq.FAR,
              incarnation.ecn := releasedEcn row1 } =
              TcpEffect.tickEcnReleased row1 seq.FAR (TcpLayerTier1.eceDataEnd row1.incarnation.send) := by
            simp [releasedEcn, TcpEffect.tickEcnReleased]
          have href' : conn.Conn.refresh_cold_mask bR bM eR eM
              (TcpEffect.tickEcnReleased row1 seq.FAR (TcpLayerTier1.eceDataEnd row1.incarnation.send)) =
              ok { row1 with
                incarnation.timers.retransmit := seq.FAR,
                incarnation.ecn := releasedEcn row1,
                incarnation.cold_mask := mask } := by
            rwa [← hpre]
          refine ⟨_, ?_, .ecn_hold_none hret_due hold mark (TcpLayerTier1.eceDataEnd_read row1.incarnation.send) href'⟩
          simp only [hret, and_self, ↓reduceIte, hold, hrel, refreshed]
        · obtain ⟨rto, hRto, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM (TcpEffect.tickEcnUnhold row1)
          let deadline := core.num.U64.saturating_add row1.incarnation.retrans.retry_since rto
          have hRto' : conn.Conn.rto_ms bR bM eR eM { row1 with incarnation.ecn.timer_hold := false } = ok rto := hRto
          have read : seq.reached deadline now =
              ok (decide (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val)) :=
            TcpLayerTier1.seq_reached_eq _ _
          have deadlineEq : deadline = core.num.U64.saturating_add row1.incarnation.retrans.retry_since rto := rfl
          let pre : conn.Conn B E := { row1 with
            incarnation.timers.retransmit := deadline,
            incarnation.ecn := deferredReleaseEcn row1 deadline now }
          obtain ⟨mask, hMask, _⟩ := refresh_cold_mask_spec bR bM eR eM pre
          let ready : conn.Conn B E := { row1 with
            incarnation.ecn := deferredReleaseEcn row1 deadline now,
            incarnation.timers.retransmit := deadline,
            incarnation.cold_mask := mask }
          have hMask_eq : conn.Conn.refresh_cold_mask bR bM eR eM
              { row1 with
                incarnation.timers.retransmit := deadline,
                incarnation.ecn := deferredReleaseEcn row1 deadline now } = ok ready := hMask
          by_cases due : deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val
          · have hdl_true : seq.reached (core.num.U64.saturating_add row1.incarnation.retrans.retry_since rto) now = ok true := by
              rw [← deadlineEq, read]; exact congrArg ok (decide_eq_true due)
            have hpre_due : pre = TcpEffect.tickEcnReleased row1
                (core.num.U64.saturating_add row1.incarnation.retrans.retry_since rto)
                (TcpLayerTier1.eceDataEnd row1.incarnation.send) := by
              dsimp only [pre, deferredReleaseEcn, releasedEcn, TcpEffect.tickEcnReleased]
              rw [ite_eq_left due, ← deadlineEq]
            have hMask' : conn.Conn.refresh_cold_mask bR bM eR eM
                (TcpEffect.tickEcnReleased row1
                  (core.num.U64.saturating_add row1.incarnation.retrans.retry_since rto)
                  (TcpLayerTier1.eceDataEnd row1.incarnation.send)) = ok ready := by
              rw [← hpre_due]; exact hMask_eq
            have hrel_step : tickEcnRelease bR bM eR eM row1 now =
                output.Conn.retransmit_timeout bR bM eR eM ready now := by
              have hMask_due := hMask_eq
              simp only [deferredReleaseEcn, ite_eq_left due] at hMask_due
              simp only [tickEcnRelease, mark, ↓reduceIte, hRto', bind_ok, ← deadlineEq, read,
                decide_eq_true due, Bool.not_true, Bool.false_or, hMask_due]
            obtain ⟨row2, hto⟩ := hretry ready rfl rfl rfl rfl
            refine ⟨row2, ?_, .ecn_hold_deferred_due hret_due hold mark hRto hdl_true
                (TcpLayerTier1.eceDataEnd_read row1.incarnation.send) hMask' hto⟩
            simp only [hret, and_self, ↓reduceIte, hold, hrel_step, hto]
          · have hdl_false : seq.reached (core.num.U64.saturating_add row1.incarnation.retrans.retry_since rto) now = ok false := by
              rw [← deadlineEq, read]; exact congrArg ok (decide_eq_false due)
            have hpre_wait : pre = TcpEffect.tickEcnReleased row1
                (core.num.U64.saturating_add row1.incarnation.retrans.retry_since rto)
                row1.incarnation.ecn.reduced_until := by
              dsimp only [pre, deferredReleaseEcn, TcpEffect.tickEcnReleased]
              rw [ite_eq_right due, ← deadlineEq]
            have hMask' : conn.Conn.refresh_cold_mask bR bM eR eM
                (TcpEffect.tickEcnReleased row1
                  (core.num.U64.saturating_add row1.incarnation.retrans.retry_since rto)
                  row1.incarnation.ecn.reduced_until) = ok ready := by
              rw [← hpre_wait]; exact hMask_eq
            have hrel_step : tickEcnRelease bR bM eR eM row1 now = ok ready := by
              have hMask_wait := hMask_eq
              simp only [deferredReleaseEcn, ite_eq_right due] at hMask_wait
              simp only [tickEcnRelease, mark, ↓reduceIte, hRto', bind_ok, ← deadlineEq, read,
                decide_eq_false due, Bool.not_true, Bool.false_or, Bool.false_eq_true, hMask_wait]
            refine ⟨ready, ?_, .ecn_hold_deferred_wait hret_due hold mark hRto hdl_false hMask'⟩
            simp only [hret, and_self, ↓reduceIte, hold, hrel_step]
      · have hold_f : ((row1.incarnation.send.max = row1.incarnation.send.una) &&
            row1.incarnation.ecn.timer_hold) = false := Bool.eq_false_iff.mpr hold
        obtain ⟨row2, hto⟩ := hretry row1 rfl rfl rfl rfl
        refine ⟨row2, ?_, .timeout hret_due hold_f hto⟩
        simp only [hret, and_self, ↓reduceIte, hold_f, Bool.false_eq_true, hto]
    · have hret_nd : seq.reached row1.incarnation.timers.retransmit now = ok false := by
        rw [TcpLayerTier1.seq_reached_eq]; simp [hret]
      exact ⟨row1, by simp [hret], .not_due hret_nd⟩
  by_cases htw : twDue
  · have htwt : conn.Conn.time_wait_due bR bM eR eM (TcpEffect.tickClocked row now) now = ok true := by
      rw [htw_eq', htw_iff'.mpr htw]
    obtain ⟨row', hcl⟩ := hbody_tw htw
    have hcl' : arrive.Conn.close_row bR bM eR eM (TcpEffect.tickTwCloseRow row now) = ok row' := by
      rw [htwclose_eq]; exact hcl
    exact ⟨row', (TcpEffect.tick_effect bR bM eR eM row now row').mpr
      (.time_wait_close htwt wakeRead hcl'), fun h => (h.2 htw).elim, fun _ => hcl,
      fun h => (h.2.1 htw).elim, fun h => (h.2.1 htw).elim⟩
  have htw_f : conn.Conn.time_wait_due bR bM eR eM (TcpEffect.tickClocked row now) now = ok false := by
    rw [htw_eq', Bool.eq_false_iff.mpr (fun h => htw (htw_iff'.mp h))]
  by_cases hw : wakeDue
  · by_cases orphan : orphanDue
    · let owed := TcpEffect.tickOwedRow row now
      let send := { owed.send_buffer with start := 0#usize, len := 0#usize }
      let early := { owed.early with len := 0#usize, dropped := 0#u64 }
      let sacked := { owed.sacked with len := 0#usize, dropped := 0#u64 }
      obtain ⟨_, row', _, close, _, _, _, _, _⟩ := close_row_spec bR bM eR eM
        (TcpEffect.discardedRow owed send early sacked)
      have deleted := (TcpEffect.flush_and_close_eq bR bM eR eM owed).trans close
      exact ⟨row', TcpEffect.tick_of_run bR bM eR eM (.fin_wait_2_deleted htw_f hw orphan deleted),
        fun h => (h.1 hw).elim, fun h => (htw h).elim,
        fun _ => howed_eq ▸ deleted, fun h => (h.2.2 orphan).elim⟩
    · have not_orphan : TcpEffect.isFinWait2Due row now = false := Bool.eq_false_iff.mpr orphan
      obtain ⟨closed, row1, hidle_eq, hcont⟩ := hbody_not_tw
      have hidle_eq' : alive.Conn.idle_due bR bM eR eM (TcpEffect.tickOwedRow row now) now = ok (closed, row1) := by
        rw [howed_eq]; exact hidle_eq
      cases closed with
      | true =>
        exact ⟨row1, (TcpEffect.tick_effect bR bM eR eM row now row1).mpr
          (.idle_closed htw_f hw not_orphan hidle_eq'),
          fun h => absurd hw h.1, fun h => absurd h htw, fun h => (orphan h.2.2).elim,
          fun _ => ⟨true, row1, hidle_eq, fun _ => rfl, fun h => by cases h⟩⟩
      | false =>
        obtain ⟨row2, hrow2_spec, hretrans_run⟩ := hcont rfl
        set ackDue : Bool := decide (row2.incarnation.timers.ack.val ≤ now.val ∧
          row2.incarnation.timers.ack.val < seq.FAR.val)
        set persistDue : Bool := decide (row2.incarnation.timers.persist.val ≤ now.val ∧
          row2.incarnation.timers.persist.val < seq.FAR.val)
        have hack_due_ok : seq.reached row2.incarnation.timers.ack now = ok ackDue :=
          TcpLayerTier1.seq_reached_eq _ _
        have hpers_due_ok : seq.reached row2.incarnation.timers.persist now = ok persistDue :=
          TcpLayerTier1.seq_reached_eq _ _
        set ack_owed' : Bool :=
          if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val then true else row2.incarnation.ack_owed
        set ack_t' : U64 :=
          if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val then seq.FAR else row2.incarnation.timers.ack
        set persist_t' : U64 :=
          if (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
             (¬ TcpLayerTopTimersWaits.Waits row2 ∨
              row2.send.max ≠ row2.send.una ∨
              row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
          then seq.FAR else row2.incarnation.timers.persist
        have hack_owed_eq : TcpEffect.tickAckOwed row2 ackDue = ack_owed' := by
          unfold TcpEffect.tickAckOwed
          by_cases h : row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val <;>
            simp [ackDue, ack_owed', h]
        have hack_t_eq : TcpEffect.tickAckTimer row2 ackDue = ack_t' := by
          unfold TcpEffect.tickAckTimer
          by_cases h : row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val <;>
            simp [ackDue, ack_t', h]
        have htick_acked_eq : TcpEffect.tickAcked row2 ackDue =
            { row2 with incarnation.ack_owed := ack_owed', incarnation.timers := { row2.incarnation.timers with ack := ack_t' } } := by
          unfold TcpEffect.tickAcked
          rw [hack_owed_eq, hack_t_eq]
        obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM
          { row2 with incarnation.ack_owed := ack_owed', incarnation.timers := { row2.incarnation.timers with ack := ack_t' } }
        have hu' : conn.Conn.unsent bR bM eR eM (TcpEffect.tickAcked row2 ackDue) = ok u := by
          rw [htick_acked_eq]; exact hu
        have hpers_eq : TcpEffect.tickPersistTimer row2 persistDue u = persist_t' := by
          have hu0 : (!TcpEffect.waitsWith row2 u) = true ↔ ¬ TcpLayerTopTimersWaits.Waits row2 := by
            rw [Bool.not_eq_true']
            exact TcpLayerTopTimersWaits.waitsWith_false_iff huv
          have hsyn_iff : TcpEffect.tickSynState row2.incarnation.state = true ↔
              (row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived) := by
            unfold TcpEffect.tickSynState; cases row2.incarnation.state <;> simp
          unfold TcpEffect.tickPersistTimer
          by_cases hc : (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
              (¬ TcpLayerTopTimersWaits.Waits row2 ∨
               row2.send.max ≠ row2.send.una ∨
               row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
          · have hb : (persistDue && (((!TcpEffect.waitsWith row2 u || (row2.send.max != row2.send.una)) ||
                TcpEffect.tickSynState row2.incarnation.state))) = true := by
              simp only [persistDue, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
                hu0, hsyn_iff]
              refine ⟨hc.1, ?_⟩
              rcases hc.2 with h1 | h2 | h3 | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr (Or.inl h3)
              · exact Or.inr (Or.inr h4)
            rw [ite_eq_left hb]
            dsimp only [persist_t']
            rw [ite_eq_left hc]
          · have hb : ¬ ((persistDue && (((!TcpEffect.waitsWith row2 u || (row2.send.max != row2.send.una)) ||
                TcpEffect.tickSynState row2.incarnation.state))) = true) := by
              simp only [persistDue, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
                hu0, hsyn_iff]
              rintro ⟨h1, (h2 | h3) | (h4 | h5)⟩
              · exact hc ⟨h1, Or.inl h2⟩
              · exact hc ⟨h1, Or.inr (Or.inl h3)⟩
              · exact hc ⟨h1, Or.inr (Or.inr (Or.inl h4))⟩
              · exact hc ⟨h1, Or.inr (Or.inr (Or.inr h5))⟩
            rw [ite_eq_right hb]
            dsimp only [persist_t']
            rw [ite_eq_right hc]
        obtain ⟨wake_t', hwake, hwakev⟩ := TcpEffect.settle_exists
          { row2.incarnation.timers with persist := persist_t', ack := ack_t' }
        have hwake' : conn.Timers.settle
            { row2.incarnation.timers with
              persist := TcpEffect.tickPersistTimer row2 persistDue u,
              ack := TcpEffect.tickAckTimer row2 ackDue } =
            ok { row2.incarnation.timers with ack := ack_t', persist := persist_t', wake := wake_t' } := by
          rw [hpers_eq, hack_t_eq]
          exact hwake
        -- The row the delayed-ACK update hands to `unsent`, `probing` and `probe_timeout`.
        set acked : conn.Conn B E := { row2 with
          incarnation.ack_owed := ack_owed',
          incarnation.timers := { row2.incarnation.timers with ack := ack_t' } } with hacked
        set kept : conn.Conn B E := { row2 with
          incarnation.ack_owed := ack_owed',
          incarnation.timers := { row2.incarnation.timers with ack := ack_t', persist := persist_t', wake := wake_t' } }
        have hkept : TcpEffect.tickTailRow row2 ackDue
            { row2.incarnation.timers with ack := ack_t', persist := persist_t', wake := wake_t' } = kept := by
          unfold TcpEffect.tickTailRow
          rw [hack_owed_eq]
        have tail : ∃ row' : conn.Conn B E, TcpEffect.TickTailRun bR bM eR eM row2 now row' ∧
            ((row2.incarnation.timers.persist.val ≤ now.val ∧
                row2.incarnation.timers.persist.val < seq.FAR.val →
                TcpEffect.probing acked = false) → row' = kept) ∧
            (row2.incarnation.timers.persist.val ≤ now.val ∧
                row2.incarnation.timers.persist.val < seq.FAR.val →
              TcpEffect.probing acked = true → TcpEffect.ProbingTail bR bM eR eM acked now row') := by
          by_cases reached : row2.incarnation.timers.persist.val ≤ now.val ∧
              row2.incarnation.timers.persist.val < seq.FAR.val
          · have hpdT : persistDue = true := decide_eq_true reached
            rw [hpdT] at hpers_due_ok hwake'
            cases hprobing : TcpEffect.probing acked with
            | false =>
              have hpr : TcpEffect.probing (TcpEffect.tickAcked row2 ackDue) = false := by
                rw [htick_acked_eq]; exact hprobing
              refine ⟨kept, ?_, fun _ => rfl, fun _ h => by cases h⟩
              rw [← hkept]
              exact .persist_due hack_due_ok hpers_due_ok hpr hu' hwake'
            | true =>
              obtain ⟨out, tail⟩ := TcpLayerTopDataTick.probing_tail_ok bR bM eR eM hprobing hpers_due_ok
              refine ⟨out, .probing hack_due_ok hpers_due_ok ?_ ?_, fun h => absurd (h reached) (by simp),
                fun _ _ => tail⟩ <;> rw [htick_acked_eq]
              · exact hprobing
              · exact tail
          · have hpdF : persistDue = false := decide_eq_false reached
            rw [hpdF] at hpers_due_ok
            have hpkeep : persist_t' = row2.incarnation.timers.persist := by
              dsimp only [persist_t']
              rw [ite_eq_right (fun h => reached h.1)]
            have hsettle : conn.Timers.settle
                { row2.incarnation.timers with ack := TcpEffect.tickAckTimer row2 ackDue } =
                ok { row2.incarnation.timers with ack := ack_t', persist := persist_t', wake := wake_t' } := by
              rw [hack_t_eq, hpkeep]
              rw [hpkeep] at hwake
              exact hwake
            refine ⟨kept, ?_, fun _ => rfl, fun h => absurd h reached⟩
            rw [← hkept]
            exact .not_due hack_due_ok hpers_due_ok hsettle
        obtain ⟨row', htail_run, hkeptRow, hprobeRow⟩ := tail
        have hack_s :
            (if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val
             then ack_owed' = true ∧ ack_t' = seq.FAR
             else ack_owed' = row2.incarnation.ack_owed ∧ ack_t' = row2.incarnation.timers.ack) := by
          by_cases h : row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val <;>
            simp [ack_owed', ack_t', h]
        have hpers_s :
            (if (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
                (¬ TcpLayerTopTimersWaits.Waits row2 ∨
                 row2.send.max ≠ row2.send.una ∨
                 row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
             then persist_t' = seq.FAR
             else persist_t' = row2.incarnation.timers.persist) := by
          by_cases h : (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
              (¬ TcpLayerTopTimersWaits.Waits row2 ∨
               row2.send.max ≠ row2.send.una ∨
               row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
          · rw [ite_eq_left h]; dsimp only [persist_t']; rw [ite_eq_left h]
          · rw [ite_eq_right h]; dsimp only [persist_t']; rw [ite_eq_right h]
        refine ⟨row',
          (TcpEffect.tick_effect bR bM eR eM row now _).mpr
            (.timers htw_f hw not_orphan hidle_eq' hretrans_run htail_run),
          fun h => absurd hw h.1, fun h => absurd h htw, fun h => (orphan h.2.2).elim,
          fun _ => ⟨false, row1, hidle_eq, (fun h => by cases h),
            (fun _ => ⟨row2, hrow2_spec, ack_owed', ack_t', persist_t', wake_t',
              hack_s, hpers_s, hwakev, hkeptRow, hprobeRow⟩)⟩⟩
  · have wakeFalse : TcpEffect.tickWakeDue row now = false := Bool.eq_false_iff.mpr hw
    exact ⟨row0, TcpEffect.tick_of_run bR bM eR eM (hclocked_eq ▸ .quiet htw_f wakeFalse),
      fun _ => rfl, fun h => (htw h).elim, fun h => (hw h.1).elim, fun h => (hw h.1).elim⟩

/-- The normal tick tail cannot retain a reached persist timer with data in flight (SND.MAX away from UNA).
The premises are the exact persist branch and returned row of `output_tick_spec`. -/
theorem tick_tail_reached_persist_next_eq {B E : Type}
    (row after : conn.Conn B E) (now : U64) (ack : Bool) (ackAt persist wake : U64)
    (persistStep :
      if (row.incarnation.timers.persist.val ≤ now.val ∧ row.incarnation.timers.persist.val < seq.FAR.val) ∧
          (¬ TcpLayerTopTimersWaits.Waits row ∨
           row.send.max ≠ row.send.una ∨ row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
      then persist = seq.FAR else persist = row.incarnation.timers.persist)
    (tail : after = { row with
      incarnation.ack_owed := ack
      incarnation.timers := { row.incarnation.timers with ack := ackAt, persist := persist, wake := wake } })
    (finite : after.timers.persist ≠ seq.FAR)
    (reached : after.timers.persist.val ≤ now.val) :
    after.send.max = after.send.una := by
  rw [tail] at finite reached ⊢
  change persist ≠ seq.FAR at finite
  change persist.val ≤ now.val at reached
  change row.send.max = row.send.una
  by_cases same : row.send.max = row.send.una
  · exact same
  · split at persistStep
    · exact (finite persistStep).elim
    · rename_i notCleared
      have bound := persist.hBounds
      have far := seq.FAR_val
      have unequal : persist.val ≠ seq.FAR.val := fun equal => finite (UScalar.eq_of_val_eq equal)
      have below : persist.val < seq.FAR.val := by
        dsimp only [UScalar.max, UScalarTy.numBits] at bound
        omega
      apply False.elim
      apply notCleared
      rw [← persistStep]
      exact ⟨⟨reached, below⟩, Or.inr (Or.inl same)⟩

#print axioms tick_tail_reached_persist_next_eq

theorem tick_if_not_deferred_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (htick : TcpEffect.TickRuns row now →
      ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1) :
    (¬ TcpEffect.TickRuns row now →
      tick_if_not_deferred bR bM eR eM row now = ok ((false, false), row)) ∧
    (TcpEffect.TickRuns row now →
      ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1 ∧
        tick_if_not_deferred bR bM eR eM row now =
          ok ((row1.reports.pending, row1.retrans.negative_advice_owed), row1)) := by
  rw [TcpEffect.tick_if_not_deferred_eq]
  constructor
  · intro left
    rw [ite_eq_right left]
  · intro runs
    obtain ⟨row1, htick_eq⟩ := htick runs
    refine ⟨row1, htick_eq, ?_⟩
    rw [ite_eq_left runs, htick_eq, bind_ok]

#print axioms tickEcnRelease_no_handoff
#print axioms tickEcnRelease_deferred_step
#print axioms tickEcnRelease_deferred
#print axioms output_tick_spec
#print axioms tick_if_not_deferred_spec

end TcpLayerTopTimersTickRto
