import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Plan.PassedBy
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.StampHeld
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersWake (planOf)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)
open TcpLayerTopTimersTickRow (seq_sub0_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlan

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PlanTotal

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `Conn::plan_new_initial` is total. -/
theorem plan_new_initial_total (row : conn.Conn B E) (unsent : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hsize : ∃ mss, output.Conn.next_mss iR iM eR eM row = ok mss)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_new_initial iR iM eR eM row unsent = ok p := by
  by_cases htx : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · by_cases hpos : unsent > 0#u64
    · obtain ⟨t1, ht1⟩ := sendable_counted_total iR iM eR eM row unsent row.incarnation.agreed.send_mss hiss hwin hu2
      obtain ⟨p, hp⟩ := plan_new_text_total iR iM eR eM row unsent t1 hwin hnext
      exact ⟨p, (TcpEffect.plan_new_initial_effect iR iM eR eM row unsent p).mpr
        (.hot_pos htx hpos ht1 hp)⟩
    · have hzero : unsent = 0#u64 := UScalar.eq_of_val_eq (by
        rw [gt_iff_lt, UScalar.lt_equiv] at hpos
        have : (0#u64 : U64).val = 0 := rfl
        omega)
      obtain ⟨p, hp⟩ := plan_new_text_total iR iM eR eM row unsent 0#u64 hwin hnext
      exact ⟨p, (TcpEffect.plan_new_initial_effect iR iM eR eM row unsent p).mpr
        (.hot_zero htx hzero hp)⟩
  · obtain ⟨p, hp⟩ := plan_new_tx_total iR iM eR eM row unsent true hiss hsize hnext hwin hu2
    exact ⟨p, (TcpEffect.plan_new_initial_effect iR iM eR eM row unsent p).mpr (.cold_tx htx hp)⟩

/-- `Conn::plan_new_cold` is total. -/
theorem plan_new_cold_total (row : conn.Conn B E) (unsent : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hsize : ∃ mss, output.Conn.next_mss iR iM eR eM row = ok mss)
    (hroom : ∃ room, output.Conn.limited_transmit_room iR iM eR eM row = ok room)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, output.Conn.plan_new_cold iR iM eR eM row unsent = ok p := by
  cases goes : TcpEffect.awaitsResent row with
  | true =>
    obtain ⟨_ | _, ack, -⟩ := plan_ack_total iR iM eR eM row
    · exact ⟨_, (TcpEffect.plan_new_cold_effect iR iM eR eM row unsent _).mpr (.awaits goes ack)⟩
    · exact ⟨_, (TcpEffect.plan_new_cold_effect iR iM eR eM row unsent _).mpr (.awaits_ack goes ack)⟩
  | false =>
  obtain ⟨limited, hlimited⟩ := plan_limited_transmit_total iR iM eR eM row unsent hiss hroom hmss
  cases limited with
  | some p =>
    exact ⟨output.Planned.Segment p,
      (TcpEffect.plan_new_cold_effect iR iM eR eM row unsent _).mpr (.limited_transmit goes hlimited)⟩
  | none =>
    by_cases hiw : (row.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8
    · obtain ⟨p, hp⟩ := plan_new_tx_total iR iM eR eM row unsent false hiss hsize hnext hwin hu2
      exact ⟨p, (TcpEffect.plan_new_cold_effect iR iM eR eM row unsent p).mpr
        (.tx goes hlimited hiw hp)⟩
    · obtain ⟨p, hp⟩ := plan_new_initial_total iR iM eR eM row unsent hiss hsize hnext hwin hu2
      exact ⟨p, (TcpEffect.plan_new_cold_effect iR iM eR eM row unsent p).mpr
        (.initial goes hlimited hiw hp)⟩

theorem plan_no_resend_total (row : conn.Conn B E)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hsize : ∃ mss, output.Conn.next_mss iR iM eR eM row = ok mss)
    (hroom : ∃ room, output.Conn.limited_transmit_room iR iM eR eM row = ok room)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max)
    (hbuf2 : 2 * row.send_buffer.len.val ≤ U64.max) (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, output.Conn.plan_no_resend iR iM eR eM row = ok p := by
  obtain ⟨u, hu, huv⟩ := unsent_total iR iM eR eM row
  have hu2 : 2 * u.val ≤ U64.max := by omega
  by_cases hack : u = 0#u64 ∧ row.incarnation.send.fin = .None ∧ row.incarnation.keep_alive_owed = .No
  · obtain ⟨hz, hfin, hka⟩ := hack
    rw [hz] at hu
    obtain ⟨oa, hoa, _⟩ := plan_ack_total iR iM eR eM row
    obtain ⟨p, hp⟩ := seg_or_nothing_total oa
    exact ⟨p, (TcpEffect.plan_no_resend_effect iR iM eR eM row p).mpr
      (.ack_only hu hfin hka hoa hp)⟩
  · have hnao : u = 0#u64 → ¬ (row.incarnation.send.fin = .None ∧ row.incarnation.keep_alive_owed = .No) :=
      fun hz ⟨hf, hk⟩ => hack ⟨hz, hf, hk⟩
    by_cases hcold : (row.incarnation.cold_mask &&& TcpEffect.planNewColdMask) = 0#u8
    · by_cases hu0 : u = 0#u64
      · subst hu0
        obtain ⟨p, hp⟩ := plan_new_text_total iR iM eR eM row 0#u64 0#u64 hwin hnext
        exact ⟨p, (TcpEffect.plan_no_resend_effect iR iM eR eM row p).mpr
          (.warm_zero hu (hnao rfl) hcold hp)⟩
      · have hpos : 0 < u.val := by
          have : u.val ≠ 0 := fun hv => hu0 (UScalar.eq_of_val_eq (by rw [hv]; rfl))
          omega
        obtain ⟨t1, ht1⟩ := sendable_unsent_total iR iM eR eM row u row.incarnation.agreed.send_mss hwin hu2
        obtain ⟨p, hp⟩ := plan_new_text_total iR iM eR eM row u t1 hwin hnext
        exact ⟨p, (TcpEffect.plan_no_resend_effect iR iM eR eM row p).mpr
          (.warm_pos hu hpos hcold ht1 hp)⟩
    · obtain ⟨p, hp⟩ := plan_new_cold_total iR iM eR eM row u hiss hsize hroom hnext hwin hu2 hmss
      exact ⟨p, (TcpEffect.plan_no_resend_effect iR iM eR eM row p).mpr
        (.cold hu hnao hcold hp)⟩

/-- Why a planner holds a FIN with no text before it: the ECN hold, the round
budget of fast recovery, or `fin_goes`, which finds no place in the window. -/
def FinHeldBack (row : conn.Conn B E) : Prop :=
  row.incarnation.ecn.timer_hold = true ∨
    row.incarnation.congestion.recovery = congestion.Recovery.Fast ∨
    TcpEffect.finGoesValue row 0#u64 0#u64 = false

private theorem held_waits_fin {row : conn.Conn B E}
    (held : (if TcpEffect.waitsWith row 0#u64 then output.Planned.Held else .Nothing) = .Held) :
    TcpEffect.finUnsent row = true := by
  by_contra fin
  rw [TcpEffect.waitsWith_eq_false.mpr ⟨rfl, Bool.eq_false_iff.mpr fin⟩] at held
  cases held

private theorem plan_new_tx_zero_passed (row : conn.Conn B E) (counted : Bool) {out : output.Planned}
    (passed : PassedBy row out) (run : output.Conn.plan_new_tx iR iM eR eM row 0#u64 counted = ok out) :
    FinHeldBack row ∧ (out = .Held → TcpEffect.finUnsent row = true) := by
  have tail_held : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail iR iM eR eM row 0#u64 mss tsRoom epHolds out →
      out = output.Planned.Held → TcpEffect.finUnsent row = true := by
    intro mss tsRoom epHolds out ht heq
    match ht with
    | .no_ack .. => exact held_waits_fin heq
    | .persist_text .. | .ask .. | .ack .. => cases heq
  match (TcpEffect.plan_new_tx_effect iR iM eR eM row 0#u64 counted _).mp run, passed with
  | .ecn_hold hold hecn, _ => exact ⟨.inl hold, fun held => plan_ecn_hold_zero_held iR iM eR eM row (held ▸ hecn)⟩
  | .send .., passed => exact (passed.not_next rfl).elim
  | .zero_text (text := text) (fin_ok := fin) (text_zero := zero) (tail_run := ht) .., _ =>
    obtain rfl : text = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos zero)
    rw [TcpEffect.fin_goes_eq] at fin
    exact ⟨.inr (.inr (ok_inj fin)), tail_held ht⟩
  | .held_by_ep (cannot_send := cannot) (tail_run := ht) .., _ =>
    refine ⟨.inr (.inl ?_), tail_held ht⟩
    cases recovery : row.incarnation.congestion.recovery <;>
      simp [TcpEffect.planNewTxCanSend, TcpEffect.planNewTxInFast, recovery] at cannot ⊢

private theorem plan_new_text_zero_passed (row : conn.Conn B E) {out : output.Planned} (passed : PassedBy row out)
    (run : output.Conn.plan_new_text iR iM eR eM row 0#u64 0#u64 = ok out) :
    FinHeldBack row ∧ (out = .Held → TcpEffect.finUnsent row = true) := by
  have back {goes : Bool} (fin : output.Conn.fin_goes iR iM eR eM row 0#u64 0#u64 = ok goes)
      (idle : (decide ((0#u64 : U64) > 0#u64) || goes) = false) : FinHeldBack row := by
    rw [TcpEffect.fin_goes_eq] at fin
    exact .inr (.inr ((ok_inj fin).trans (Bool.or_eq_false_iff.mp idle).2))
  match (TcpEffect.plan_new_text_effect iR iM eR eM row 0#u64 0#u64 _).mp run, passed with
  | .segment .., passed => exact (passed.not_next rfl).elim
  | .persist (fin_ok := fin) (no_seg := idle) .., _ | .keep_alive (fin_ok := fin) (no_seg := idle) .., _
  | .ack (fin_ok := fin) (no_seg := idle) .., _ => exact ⟨back fin idle, nofun⟩
  | .no_ack (fin_ok := fin) (no_seg := idle) .., _ => exact ⟨back fin idle, held_waits_fin⟩

private theorem plan_new_cold_zero_passed (row : conn.Conn B E)
    (buffered : row.incarnation.send.max.val ≤ row.incarnation.send.una.val + 2) {out : output.Planned}
    (passed : PassedBy row out) (run : output.Conn.plan_new_cold iR iM eR eM row 0#u64 = ok out) :
    FinHeldBack row ∧ (out = .Held → TcpEffect.finUnsent row = true) := by
  cases (TcpEffect.plan_new_cold_effect iR iM eR eM row 0#u64 _).mp run with
  | awaits_ack waits | awaits waits =>
    have := TcpEffect.awaitsResent_iff.mp waits
    omega
  | limited_transmit _ limited => exact (passed.not_limited limited).elim
  | initial _ _ _ hinit =>
    match (TcpEffect.plan_new_initial_effect iR iM eR eM row 0#u64 _).mp hinit with
    | .cold_tx (tx_ok := htx) .. => exact plan_new_tx_zero_passed iR iM eR eM row true passed htx
    | .hot_pos (pos := hp) .. => exact absurd hp (by decide)
    | .hot_zero (text_ok := htext) .. => exact plan_new_text_zero_passed iR iM eR eM row passed htext
  | tx _ _ _ htx => exact plan_new_tx_zero_passed iR iM eR eM row false passed htx

/-- What a Held answer waits for: text in the send buffer, or a FIN that is
held back. -/
def HeldFor (row : conn.Conn B E) : Prop :=
  0 < row.send_buffer.len.val ∨ (TcpEffect.finUnsent row = true ∧ FinHeldBack row)

private theorem plan_no_resend_passed (row : conn.Conn B E)
    (buffer : row.incarnation.send.max.val ≤ row.incarnation.send.una.val + row.send_buffer.len.val + 2)
    {out : output.Planned} (passed : PassedBy row out) (run : output.Conn.plan_no_resend iR iM eR eM row = ok out) :
    0 < row.send_buffer.len.val ∨ (FinHeldBack row ∧ (out = .Held → TcpEffect.finUnsent row = true)) := by
  by_cases buffered : 0 < row.send_buffer.len.val
  · exact .inl buffered
  right
  obtain ⟨unsent, read, value⟩ := unsent_total iR iM eR eM row
  have zero : unsent = 0#u64 := UScalar.eq_of_val_eq (by
    show unsent.val = 0
    rw [value]; omega)
  match (TcpEffect.plan_no_resend_effect iR iM eR eM row _).mp run with
  | .ack_only (ack_ok := ack) (seg_ok := seg) .. => exact (passed.not_ack ack seg).elim
  | .cold (unsent_ok := hu) (cold_ok := hcold) .. =>
    rw [read, Result.ok.injEq] at hu
    subst hu
    rw [zero] at hcold
    exact plan_new_cold_zero_passed iR iM eR eM row (by omega) passed hcold
  | .warm_zero (text_ok := htext) .. => exact plan_new_text_zero_passed iR iM eR eM row passed htext
  | .warm_pos (unsent_ok := hu) (unsent_pos := hpos) .. =>
    rw [read, Result.ok.injEq] at hu
    subst hu
    rw [zero] at hpos
    cases hpos

private theorem plan_no_resend_held_waits (row : conn.Conn B E)
    (buffer : row.incarnation.send.max.val ≤ row.incarnation.send.una.val + row.send_buffer.len.val + 2)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok output.Planned.Held) :
    HeldFor row :=
  (plan_no_resend_passed iR iM eR eM row buffer .held run).imp_right fun back => ⟨back.2 rfl, back.1⟩

/-- With nothing in flight and no text, a planner that passes by the FIN has it held back. -/
theorem fin_held_back_of_passed {row : conn.Conn B E} (una : row.incarnation.send.una = row.incarnation.send.max)
    (empty : row.send_buffer.len = 0#usize) (law : PoolProofs.Lawful eR eM) (sack : TcpLayerSackInv.SackBoardInv law row)
    (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val) {out : output.Planned} (passed : PassedBy row out)
    (run : output.Conn.plan iR iM eR eM row = ok out) : FinHeldBack row :=
  passed_of_new una (fun run => ((plan_no_resend_passed iR iM eR eM row (by rw [una]; omega) passed run).resolve_left
    (by rw [empty]; exact Nat.lt_irrefl 0)).1) law sack mss retryEnd passed run

private theorem plan_owed_held_waits (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (sack : TcpLayerSackInv.SackBoardInv lwE row)
    (mss : row.incarnation.congestion.mss.val ≤ 65535) (maximum : row.incarnation.send.max.val < seq.LIMIT.val)
    (ordered : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (buffer : row.incarnation.send.max.val ≤ row.incarnation.send.una.val + row.send_buffer.len.val + 2)
    (run : output.Conn.plan_owed iR iM eR eM row = ok output.Planned.Held) :
    HeldFor row := by
  match (TcpEffect.plan_owed_effect iR iM eR eM row output.Planned.Held).mp run with
  | .none (new_ok := hnew) .. => exact plan_no_resend_held_waits iR iM eR eM row buffer hnew
  | .held (p := plan) (resend_some := selected) (held_true := capped) .. =>
    have positive := TcpEffect.stamp_held_text_positive iR iM eR eM capped
    have bound : plan.text.val ≤ row.send_buffer.len.val := by
      cases (TcpEffect.plan_resend_effect iR iM eR eM row (some plan)).mp selected with
      | first _ hfirst =>
        obtain ⟨candidate, actual, bound⟩ := plan_first_total_with_buffer_bound iR iM eR eM lwE row sack maximum ordered
        exact bound plan (ok_inj (actual.symm.trans hfirst))
      | lost _ hlost =>
        obtain ⟨candidate, actual, bound⟩ := plan_lost_total_with_buffer_bound iR iM eR eM lwE row sack mss maximum span
        exact bound plan (ok_inj (actual.symm.trans hlost))
    exact .inl (positive.trans_le bound)

private theorem plan_open_held_waits (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (sack : TcpLayerSackInv.SackBoardInv lwE row)
    (mss : row.incarnation.congestion.mss.val ≤ 65535) (maximum : row.incarnation.send.max.val < seq.LIMIT.val)
    (ordered : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (buffer : row.incarnation.send.max.val ≤ row.incarnation.send.una.val + row.send_buffer.len.val + 2)
    (run : output.Conn.plan_open iR iM eR eM row = ok output.Planned.Held) :
    HeldFor row := by
  cases (TcpEffect.plan_open_effect iR iM eR eM row _).mp run with
  | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | pathRetryHeld _ _ _ retry capped _ =>
    have positive := TcpEffect.stamp_held_text_positive iR iM eR eM capped
    obtain ⟨_, _, _, _, _, heldText, _, _, _⟩ := TcpLayerFlight.plan_path_retry_retry_bounds retry positive
    exact .inl (by omega)
  | fresh _ _ _ run => exact plan_no_resend_held_waits iR iM eR eM row buffer run
  | owed _ _ run => exact plan_owed_held_waits iR iM eR eM lwE row sack mss maximum ordered span buffer run

variable {M Bf Rn Rw Ow : Type}

/-- A real Held result has something to wait for: text in the send buffer, or a
FIN still to go that the peer's window has no place for. -/
theorem plan_held_waits (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    (held : planOf mem row = ok output.Planned.Held) :
    HeldFor row := by
  have wf := rows.slot_wf i row slot
  have openCase (four : HasFourTuple row.incarnation.state)
      (run : output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok output.Planned.Held) :
      HeldFor row := by
    have sack := wf.sack_board
    have hc := wf.connected four
    have buffer : row.incarnation.send.max.val ≤ row.incarnation.send.una.val + row.send_buffer.len.val + 2 := by
      have most := rows.send_max_le_buf i row slot four
      have first := hc.iss_le_una
      unfold textStart at most
      dsimp only [conn.Conn.send] at most first
      split at most <;> (try split at most) <;> omega
    exact plan_open_held_waits _ _ _ _ (runsLaw laws) row sack hc.congestion_wf.1 hc.max_lt_limit
      (hc.una_le_next.trans hc.next_le_max) (span_of_room hc.send_room) buffer run
  change output.Conn.plan _ _ _ _ row = ok output.Planned.Held at held
  cases (TcpEffect.plan_effect _ _ _ _ _ _).mp held with
  | ack _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | synReceived _ held =>
    cases (TcpEffect.plan_syn_received_effect _ _ _ _ _ _).mp held with
    | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
    | ack _ _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | opened state held =>
    exact openCase (by rcases state with e | e | e | e | e | e <;> rw [e] <;> trivial) held

#print axioms plan_held_waits

/-- Totality of `planOf mem row` for a well-formed slot. -/
theorem planOf_total (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) :
    ∃ p, planOf mem row = ok p := by
  have hwf := hRows.slot_wf i row hslot
  have flightRows : RowsFlightWf laws s := hRows.flight_wf
  unfold planOf
  have hlim := seq.LIMIT_val
  have hcyc := seq.CYCLE_val
  have hu64 := u64_max_val
  have husz := usize_max_le_u64_max
  have hbuf2 : 2 * row.send_buffer.len.val ≤ U64.max := by
    have h1 := hwf.send_ring.1
    have h2 := hwf.send_ring.2.1
    omega
  have hopen : HasFourTuple row.incarnation.state → row.incarnation.state ≠ .TimeWait →
      ∃ p, output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := by
    intro h4 notTimeWait
    have h4w := hwf.connected h4
    obtain ⟨inc, -, matched, -⟩ := h4w.matched
    have taken : row.incarnation.send.taken.val ≤ 1073725440 :=
      (matched.edge_sync h4 notTimeWait).taken_le
    have hiss_min := h4w.iss_min
    have hiss_una := h4w.iss_le_una
    have huna_next := h4w.una_le_next
    have hnext_max := h4w.next_le_max
    have hmax_lim := h4w.max_lt_limit
    have hwnd_lim := h4w.send_window_limit
    simp only [conn.Conn.send] at hiss_min hiss_una huna_next hnext_max hmax_lim hwnd_lim
    have hsack := hwf.sack_board
    have hnext : 1 ≤ row.incarnation.send.next.val := by omega
    have hwin : row.incarnation.send.una.val +
        max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max := by omega
    have hiss : row.incarnation.send.iss.val < U64.max := by omega
    have hmss : row.incarnation.congestion.mss.val ≤ 65535 := ((hRows.connected hslot h4).congestion_wf).1
    have hroom := limited_transmit_room_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (runsLaw laws) row hsack hmss hmax_lim
      (Nat.le_trans huna_next hnext_max) (span_of_room h4w.send_room)
    have hsize := next_mss_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (runsLaw laws) row hsack.len_le
    by_cases hni : row.incarnation.send.next = row.incarnation.send.iss
    · obtain ⟨o, ho⟩ := plan_syn_total _ _ _ _ row (arrive.SYN ||| arrive.ACK)
      exact ⟨_, (TcpEffect.plan_open_effect _ _ _ _ row _).mpr
        (.syn hni ho (TcpEffect.segment_or_nothing_eq o))⟩
    · cases hr : row.incarnation.resend with
      | No =>
        by_cases hret : (row.flight.retry_end != 0#u64) = true
        · have hhas : flight.Flight.has_retry row.flight = ok true := by
            rw [TcpEffect.flight_has_retry_eq, hret]
          obtain ⟨o, hpr⟩ := TcpLayerFlight.plan_path_retry_total _ _ _ _ (runsLaw laws) row
            (flightRows i row hslot) h4w.max_lt_limit hsack.1
          cases o with
          | none =>
            obtain ⟨p, hp⟩ := plan_no_resend_total _ _ _ _ row hiss hsize hroom hnext hwin hbuf2 hmss
            exact ⟨p, (TcpEffect.plan_open_effect _ _ _ _ row p).mpr
              (.fresh hni hr (Or.inr ⟨hhas, hpr⟩) hp)⟩
          | some pl =>
            obtain ⟨hb, hhb⟩ := stamp_held_total _ _ _ _ row pl
            cases hb with
            | false =>
              exact ⟨.Segment pl, (TcpEffect.plan_open_effect _ _ _ _ row _).mpr
                (.pathRetry hni hr hhas hpr hhb)⟩
            | true =>
              obtain ⟨o1, ho1, _⟩ := plan_ack_total _ _ _ _ row
              cases o1 with
              | none =>
                exact ⟨.Held, (TcpEffect.plan_open_effect _ _ _ _ row _).mpr
                  (.pathRetryHeld hni hr hhas hpr hhb ho1)⟩
              | some ack =>
                exact ⟨.Segment ack, (TcpEffect.plan_open_effect _ _ _ _ row _).mpr
                  (.pathRetryAck hni hr hhas hpr hhb ho1)⟩
        · have hno : flight.Flight.has_retry row.flight = ok false := by
            rw [TcpEffect.flight_has_retry_eq, Bool.eq_false_iff.mpr hret]
          obtain ⟨p, hp⟩ := plan_no_resend_total _ _ _ _ row hiss hsize hroom hnext hwin hbuf2 hmss
          exact ⟨p, (TcpEffect.plan_open_effect _ _ _ _ row p).mpr
            (.fresh hni hr (Or.inl hno) hp)⟩
      | First =>
        obtain ⟨o, ho⟩ := plan_first_total _ _ _ _ (runsLaw laws) row hsack h4w.max_lt_limit
          (Nat.le_trans h4w.una_le_next h4w.next_le_max)
        have hres : output.Conn.plan_resend mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok o :=
          (TcpEffect.plan_resend_effect _ _ _ _ row o).mpr
            (.first (by rw [hr]; intro e; cases e) ho)
        have owed : ∃ p, output.Conn.plan_owed mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := by
          cases o with
          | none =>
            obtain ⟨p, hp⟩ := plan_no_resend_total _ _ _ _ row hiss hsize hroom hnext hwin hbuf2 hmss
            exact ⟨p, (TcpEffect.plan_owed_effect _ _ _ _ row p).mpr (.none hres hp)⟩
          | some p =>
            obtain ⟨hb, hhb⟩ := stamp_held_total _ _ _ _ row p
            cases hb with
            | false =>
              exact ⟨.Segment p, (TcpEffect.plan_owed_effect _ _ _ _ row (.Segment p)).mpr
                (.direct hres hhb)⟩
            | true =>
              obtain ⟨o1, ho1, _⟩ := plan_ack_total _ _ _ _ row
              cases o1 with
              | none =>
                exact ⟨.Held, (TcpEffect.plan_owed_effect _ _ _ _ row .Held).mpr
                  (.held hres hhb ho1)⟩
              | some a =>
                exact ⟨.Segment a, (TcpEffect.plan_owed_effect _ _ _ _ row (.Segment a)).mpr
                  (.held_ack hres hhb ho1)⟩
        obtain ⟨p, hp⟩ := owed
        exact ⟨p, (TcpEffect.plan_open_effect _ _ _ _ row p).mpr
          (.owed hni (by rw [hr]; intro e; cases e) hp)⟩
      | Lost =>
        obtain ⟨o, ho⟩ := plan_lost_total _ _ _ _ (runsLaw laws) row hsack hmss
          h4w.max_lt_limit (span_of_room h4w.send_room)
        have hres : output.Conn.plan_resend mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok o :=
          (TcpEffect.plan_resend_effect _ _ _ _ row o).mpr (.lost hr ho)
        have owed : ∃ p, output.Conn.plan_owed mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := by
          cases o with
          | none =>
            obtain ⟨p, hp⟩ := plan_no_resend_total _ _ _ _ row hiss hsize hroom hnext hwin hbuf2 hmss
            exact ⟨p, (TcpEffect.plan_owed_effect _ _ _ _ row p).mpr (.none hres hp)⟩
          | some p =>
            obtain ⟨hb, hhb⟩ := stamp_held_total _ _ _ _ row p
            cases hb with
            | false =>
              exact ⟨.Segment p, (TcpEffect.plan_owed_effect _ _ _ _ row (.Segment p)).mpr
                (.direct hres hhb)⟩
            | true =>
              obtain ⟨o1, ho1, _⟩ := plan_ack_total _ _ _ _ row
              cases o1 with
              | none =>
                exact ⟨.Held, (TcpEffect.plan_owed_effect _ _ _ _ row .Held).mpr
                  (.held hres hhb ho1)⟩
              | some a =>
                exact ⟨.Segment a, (TcpEffect.plan_owed_effect _ _ _ _ row (.Segment a)).mpr
                  (.held_ack hres hhb ho1)⟩
        obtain ⟨p, hp⟩ := owed
        exact ⟨p, (TcpEffect.plan_open_effect _ _ _ _ row p).mpr
          (.owed hni (by rw [hr]; intro e; cases e) hp)⟩
  cases hst : row.incarnation.state with
  | Closed | Listen | TimeWait =>
    obtain ⟨o, ho, _⟩ := plan_ack_total _ _ _ _ row
    exact ⟨_, (TcpEffect.plan_effect _ _ _ _ row _).mpr
      (.ack (by unfold TcpEffect.AckOnly; simp [hst]) ho (TcpEffect.segment_or_nothing_eq o))⟩
  | SynSent =>
    obtain ⟨o, ho⟩ := plan_syn_total _ _ _ _ row arrive.SYN
    exact ⟨_, (TcpEffect.plan_effect _ _ _ _ row _).mpr (.syn hst ho (TcpEffect.segment_or_nothing_eq o))⟩
  | SynReceived =>
    obtain ⟨p, hp⟩ := plan_syn_received_total _ _ _ _ row
    exact ⟨p, (TcpEffect.plan_effect _ _ _ _ row p).mpr (.synReceived hst hp)⟩
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    obtain ⟨p, hp⟩ := hopen (by rw [hst]; trivial) (by rw [hst]; exact conn.State.noConfusion)
    exact ⟨p, (TcpEffect.plan_effect _ _ _ _ row p).mpr
      (.opened (by unfold TcpEffect.Opened; simp [hst]) hp)⟩

end PlanTotal

section AckNotNothing

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem plan_new_cold_ack_owed (row : conn.Conn B E) (u : U64) (p : output.Planned)
    (h : output.Conn.plan_new_cold iR iM eR eM row u = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  match (TcpEffect.plan_new_cold_effect iR iM eR eM row u p).mp h with
  | .awaits_ack .. | .limited_transmit .. => exact ⟨_, rfl⟩
  | .awaits _ none_ =>
    obtain ⟨_, answer, some_⟩ := plan_ack_total iR iM eR eM row
    obtain ⟨_, rfl⟩ := some_ ha h1 h2 h3
    cases ok_inj (none_.symm.trans answer)
  | .initial (initial_ok := hinit) .. =>
    match (TcpEffect.plan_new_initial_effect iR iM eR eM row u p).mp hinit with
    | .cold_tx (tx_ok := htx) .. => exact plan_new_tx_ack_owed iR iM eR eM row u true p htx ha h1 h2 h3
    | .hot_pos (text := text) (text_ok := htext) .. =>
      exact plan_new_text_ack_owed iR iM eR eM row u text p htext ha h1 h2 h3
    | .hot_zero (text_ok := htext) .. =>
      exact plan_new_text_ack_owed iR iM eR eM row u 0#u64 p htext ha h1 h2 h3
  | .tx (tx_ok := htx) .. => exact plan_new_tx_ack_owed iR iM eR eM row u false p htx ha h1 h2 h3

private theorem plan_no_resend_ack_owed (row : conn.Conn B E) (p : output.Planned)
    (h : output.Conn.plan_no_resend iR iM eR eM row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  match (TcpEffect.plan_no_resend_effect iR iM eR eM row p).mp h with
  | .ack_only (ack_ok := hoa) (seg_ok := hseg) .. =>
    obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM row
    rw [hoa] at ho'
    obtain rfl := ok_inj ho'
    obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
    rw [hp', TcpEffect.segment_or_nothing_eq] at hseg
    obtain rfl := ok_inj hseg
    exact ⟨_, rfl⟩
  | .cold (cold_ok := hcold) .. => exact plan_new_cold_ack_owed iR iM eR eM row _ p hcold ha h1 h2 h3
  | .warm_zero (text_ok := htext) .. => exact plan_new_text_ack_owed iR iM eR eM row 0#u64 0#u64 p htext ha h1 h2 h3
  | .warm_pos (unsent := u) (text := text) (text_ok := htext) .. =>
    exact plan_new_text_ack_owed iR iM eR eM row u text p htext ha h1 h2 h3

variable {M Bf Rn Rw Ow : Type}

/-- Whenever a synchronized or `SYN-RECEIVED` or `TIME-WAIT` row has `ack_owed = true`,
its `planOf` is a segment: neither `Nothing` nor `Held`. A retransmission held by the
timestamp byte budget gives way to the owed ACK. -/
theorem ack_owed_plan_segment (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (p : output.Planned)
    (hp : planOf mem row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold planOf at hp
  have ackSeg : ∀ o : Option output.Plan,
      output.Conn.plan_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok o →
      output.segment_or_nothing o = ok p → ∃ pl, p = output.Planned.Segment pl := by
    intro o hoa hp
    obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ row
    rw [hoa] at ho'; obtain rfl := ok_inj ho'
    obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
    rw [hp', TcpEffect.segment_or_nothing_eq] at hp
    obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
  have hopen : ∀ (h4 : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .SynSent),
      output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p →
      ∃ pl, p = output.Planned.Segment pl := by
    intro ⟨hc, hl, hs⟩ ho
    cases (TcpEffect.plan_open_effect _ _ _ _ row _).mp ho with
    | syn hni hoa ho =>
      rw [TcpEffect.plan_syn_at_iss _ _ _ _ _ hni] at hoa
      obtain rfl := ok_inj hoa
      rw [TcpEffect.segment_or_nothing_eq] at ho
      obtain rfl := ok_inj ho; exact ⟨_, rfl⟩
    | pathRetry _ _ _ _ _ => exact ⟨_, rfl⟩
    | pathRetryAck _ _ _ _ _ _ => exact ⟨_, rfl⟩
    | pathRetryHeld _ _ _ _ _ ho1 =>
      obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ row
      rw [ho1] at ho'
      obtain rfl := ok_inj ho'
      obtain ⟨p', hp'⟩ := hsome ha hc hl hs
      cases hp'
    | fresh _ _ _ ho => exact plan_no_resend_ack_owed _ _ _ _ row p ho ha hc hl hs
    | owed _ _ ho =>
      cases (TcpEffect.plan_owed_effect _ _ _ _ row p).mp ho with
      | none _ hnew => exact plan_no_resend_ack_owed _ _ _ _ row p hnew ha hc hl hs
      | direct _ _ => exact ⟨_, rfl⟩
      | held _ _ ho1 =>
        obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ row
        rw [ho1] at ho'
        obtain rfl := ok_inj ho'
        obtain ⟨p', hp'⟩ := hsome ha hc hl hs
        cases hp'
      | held_ack _ _ _ => exact ⟨_, rfl⟩
  cases (TcpEffect.plan_effect _ _ _ _ row _).mp hp with
  | ack state hoa hp =>
    rcases state with hst | hst | hst
    · exact absurd hst h1
    · exact absurd hst h2
    · exact ackSeg _ hoa hp
  | syn hst _ _ => exact absurd hst h3
  | synReceived _ hp =>
    cases (TcpEffect.plan_syn_received_effect _ _ _ _ row _).mp hp with
    | syn hni hoa hp =>
      rw [TcpEffect.plan_syn_at_iss _ _ _ _ _ hni] at hoa
      obtain rfl := ok_inj hoa
      rw [TcpEffect.segment_or_nothing_eq] at hp
      obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
    | fin _ _ _ => exact ⟨_, rfl⟩
    | ack _ _ hoa hp => exact ackSeg _ hoa hp
  | opened _ hp => exact hopen ⟨h1, h2, h3⟩ hp

/-- Whenever a synchronized or `SYN-RECEIVED` or `TIME-WAIT` row has `ack_owed = true`,
its `planOf` is never `output.Planned.Nothing`. -/
theorem ack_owed_plan_not_nothing (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (p : output.Planned)
    (hp : planOf mem row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    p ≠ output.Planned.Nothing := by
  obtain ⟨_, rfl⟩ := ack_owed_plan_segment mem row p hp ha h1 h2 h3
  intro h; cases h

/-- A row that plans `Held` owes no ACK, in every state outside Closed, LISTEN and SYN-SENT:
`Held` clears `owes` without leaving an owed ACK behind it. -/
theorem held_plan_ack_not_owed (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn)
    (hp : planOf mem row = ok output.Planned.Held)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    row.incarnation.ack_owed = false := by
  cases ha : row.incarnation.ack_owed
  · rfl
  · obtain ⟨_, h⟩ := ack_owed_plan_segment mem row _ hp ha h1 h2 h3
    cases h

end AckNotNothing

#print axioms planOf_total
#print axioms ack_owed_plan_segment
end TcpLayerTopTimersPlan
