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
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Wake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersWake (planOf far_val)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val max64_val sub0_val)
open TcpLayerTopTimersTickRow (seq_sub0_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlan

section PlanTotal

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `Conn::plan_new_initial` is total. -/
theorem plan_new_initial_total (row : conn.Conn B E) (unsent : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_new_initial iR iM eR eM row unsent = ok p := by
  unfold output.Conn.plan_new_initial
  simp only [lift, bind_ok]
  split
  · exact plan_new_tx_total iR iM eR eM row unsent true hiss hnext hwin hu2
  · have htxt : ∃ text : U64,
        (if unsent > 0#u64 then
          do let text1 ← output.Conn.sendable_counted iR iM eR eM row unsent row.incarnation.agreed.send_mss
             ok (row.incarnation.agreed, text1)
         else ok (row.incarnation.agreed, 0#u64)) = ok (row.incarnation.agreed, text) := by
      split
      · obtain ⟨t1, ht1⟩ := sendable_counted_total iR iM eR eM row unsent row.incarnation.agreed.send_mss hiss hwin hu2
        exact ⟨t1, by simp [ht1]⟩
      · exact ⟨0#u64, rfl⟩
    obtain ⟨text, htxt⟩ := htxt
    rw [htxt, bind_ok]
    exact plan_new_text_total iR iM eR eM { row with incarnation.agreed := row.incarnation.agreed } unsent text hwin hnext

/-- `Conn::plan_new_cold` is total. -/
theorem plan_new_cold_total (row : conn.Conn B E) (unsent : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, output.Conn.plan_new_cold iR iM eR eM row unsent = ok p := by
  unfold output.Conn.plan_new_cold
  obtain ⟨limited, hlimited⟩ := plan_limited_transmit_total iR iM eR eM row unsent hmss
  rw [hlimited, bind_ok]
  cases limited with
  | some p => exact ⟨output.Planned.Segment p, rfl⟩
  | none =>
    simp only [lift, bind_ok]
    split
    · exact plan_new_initial_total iR iM eR eM row unsent hiss hnext hwin hu2
    · exact plan_new_tx_total iR iM eR eM row unsent false hiss hnext hwin hu2

private theorem planNewBody_total (r0 : conn.Conn B E) (u : U64)
    (hiss : r0.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ r0.incarnation.send.next.val)
    (hwin : r0.incarnation.send.una.val + r0.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) (hmss : r0.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, planNewBody iR iM eR eM r0 u = ok p := by
  unfold planNewBody
  simp only [lift, bind_ok]
  split
  · exact plan_new_cold_total iR iM eR eM r0 u hiss hnext hwin hu2 hmss
  · have htxt : ∃ text : U64,
        (if u > 0#u64 then
          do let text1 ← output.Conn.sendable_unsent iR iM eR eM r0 u r0.incarnation.agreed.send_mss
             ok (r0.incarnation.agreed, text1)
         else ok (r0.incarnation.agreed, 0#u64)) = ok (r0.incarnation.agreed, text) := by
      split
      · obtain ⟨t1, ht1⟩ := sendable_unsent_total iR iM eR eM r0 u r0.incarnation.agreed.send_mss hwin hu2
        exact ⟨t1, by simp [ht1]⟩
      · exact ⟨0#u64, rfl⟩
    obtain ⟨text, htxt⟩ := htxt
    rw [htxt, bind_ok]
    exact plan_new_text_total iR iM eR eM { r0 with incarnation.agreed := r0.incarnation.agreed } u text hwin hnext

theorem plan_new_total (row : conn.Conn B E)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hbuf2 : 2 * row.send_buffer.len.val ≤ U64.max) (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, output.Conn.plan_new iR iM eR eM row = ok p := by
  unfold output.Conn.plan_new
  obtain ⟨u, hu, huv⟩ := unsent_total iR iM eR eM row
  rw [hu, bind_ok]
  have hu2 : 2 * u.val ≤ U64.max := by omega
  by_cases hu0 : u = 0#u64
  · simp only [hu0, ↓reduceIte]
    have h0b : 2 * (0#u64).val ≤ U64.max := by rw [u64_max_val]; change 0 ≤ 18446744073709551615; omega
    have hstep : ∀ (f : conn.Fin) (b : Bool) (owed : conn.KeepAlive) (b1 : Bool),
        f = row.incarnation.send.fin → owed = row.incarnation.keep_alive_owed →
        ∃ p, (if b && (¬ b1) then do
                let o ← output.Conn.plan_ack iR iM eR eM
                  { row with incarnation.keep_alive_owed := owed, incarnation.send := { row.incarnation.send with fin := f } }
                output.segment_or_nothing o
              else
                planNewBody iR iM eR eM
                  { row with incarnation.keep_alive_owed := owed, incarnation.send := { row.incarnation.send with fin := f } } 0#u64) = ok p := by
      intro f b owed b1 _ _
      by_cases hc : (b && (¬ b1)) = true
      · simp only [hc, ↓reduceIte]
        obtain ⟨oa, hoa, _⟩ := plan_ack_total iR iM eR eM
          { row with incarnation.keep_alive_owed := owed, incarnation.send := { row.incarnation.send with fin := f } }
        rw [hoa, bind_ok]; exact seg_or_nothing_total oa
      · have hcf : (b && (¬ b1)) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact planNewBody_total iR iM eR eM
          { row with incarnation.keep_alive_owed := owed, incarnation.send := { row.incarnation.send with fin := f } } 0#u64 hiss hnext hwin h0b hmss
    cases hf : row.incarnation.send.fin <;> cases hk : row.incarnation.keep_alive_owed <;> (
      rw [bind_ok]; simp only [uncurry_apply_pair]
      rw [bind_ok]; simp only [uncurry_apply_pair]
      exact hstep _ _ _ _ hf.symm hk.symm)
  · simp only [hu0, ↓reduceIte]
    exact planNewBody_total iR iM eR eM row u hiss hnext hwin hu2 hmss

private theorem plan_new_tx_zero_not_held (row : conn.Conn B E) (counted : Bool)
    (run : output.Conn.plan_new_tx iR iM eR eM row 0#u64 counted = ok output.Planned.Held) : False := by
  unfold output.Conn.plan_new_tx at run
  split at run
  · exact plan_ecn_hold_zero_not_held iR iM eR eM row run
  · obtain ⟨mss, _, run⟩ := bind_ok_inv run
    obtain ⟨room, _, run⟩ := bind_ok_inv run
    obtain ⟨⟨recovery, fast⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨hold, _, run⟩ := bind_ok_inv run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    have falseZero : ¬ ((0#u64 : U64) > 0#u64) := by decide
    simp only [falseZero, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, bind_ok, uncurry_apply_pair] at run
    split at run
    · obtain ⟨fin, _, run⟩ := bind_ok_inv run
      cases fin with
      | true =>
        simp only [↓reduceIte, lift, bind_ok] at run
        cases ok_inj run
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨reached, _, run⟩ := bind_ok_inv run
        exact zero_output_tail_not_held iR iM eR eM _ run
    · obtain ⟨reached, _, run⟩ := bind_ok_inv run
      exact zero_output_tail_not_held iR iM eR eM _ run

private theorem plan_new_text_zero_not_held (row : conn.Conn B E)
    (run : output.Conn.plan_new_text iR iM eR eM row 0#u64 0#u64 = ok output.Planned.Held) : False := by
  unfold output.Conn.plan_new_text at run
  have falseZero : ¬ ((0#u64 : U64) > 0#u64) := by decide
  simp only [falseZero, ↓reduceIte, bind_ok, uncurry_apply_pair] at run
  obtain ⟨fin, _, run⟩ := bind_ok_inv run
  cases fin with
  | true =>
    simp only [Bool.or_true, ↓reduceIte, lift, bind_ok] at run
    cases ok_inj run
  | false =>
    simp only [Bool.or_false, falseZero, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨reached, _, run⟩ := bind_ok_inv run
    exact zero_output_tail_not_held iR iM eR eM _ run

private theorem plan_new_cold_zero_not_held (row : conn.Conn B E)
    (run : output.Conn.plan_new_cold iR iM eR eM row 0#u64 = ok output.Planned.Held) : False := by
  unfold output.Conn.plan_new_cold at run
  obtain ⟨limited, -, run⟩ := bind_ok_inv run
  cases limited with
  | some _ => cases ok_inj run
  | none =>
    simp only [lift, bind_ok] at run
    split at run
    · unfold output.Conn.plan_new_initial at run
      simp only [lift, bind_ok] at run
      split at run
      · exact plan_new_tx_zero_not_held iR iM eR eM row true run
      · simp only [show ¬ ((0#u64 : U64) > 0#u64) from by decide, ↓reduceIte,
          bind_ok, uncurry_apply_pair] at run
        exact plan_new_text_zero_not_held iR iM eR eM _ run
    · exact plan_new_tx_zero_not_held iR iM eR eM row false run

private theorem planNewBody_zero_not_held (row : conn.Conn B E)
    (run : planNewBody iR iM eR eM row 0#u64 = ok output.Planned.Held) : False := by
  unfold planNewBody at run
  simp only [lift, bind_ok] at run
  split at run
  · exact plan_new_cold_zero_not_held iR iM eR eM row run
  · simp only [show ¬ ((0#u64 : U64) > 0#u64) from by decide, ↓reduceIte,
      bind_ok, uncurry_apply_pair] at run
    exact plan_new_text_zero_not_held iR iM eR eM _ run

private theorem plan_new_held_buffer_positive (row : conn.Conn B E)
    (run : output.Conn.plan_new iR iM eR eM row = ok output.Planned.Held) :
    0 < row.send_buffer.len.val := by
  by_contra absent
  have empty : row.send_buffer.len.val = 0 := by omega
  obtain ⟨unsent, read, value⟩ := unsent_total iR iM eR eM row
  have zero : unsent = 0#u64 := UScalar.eq_of_val_eq (by rw [value, empty]; simp)
  unfold output.Conn.plan_new at run
  rw [read, bind_ok, zero] at run
  simp only [↓reduceIte] at run
  obtain ⟨⟨fin, noFin⟩, _, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨keep, keepOwed⟩, _, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨ack, _, run⟩ := bind_ok_inv run
    cases ack <;> unfold output.segment_or_nothing at run <;> cases ok_inj run
  · exact planNewBody_zero_not_held iR iM eR eM
      { row with incarnation.keep_alive_owed := keep, incarnation.send := { row.incarnation.send with fin := fin } } run

private theorem plan_owed_held_buffer_positive (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (sack : TcpLayerSackInv.SackBoardInv lwE row)
    (mss : row.incarnation.congestion.mss.val ≤ 65535) (maximum : row.incarnation.send.max.val < seq.LIMIT.val)
    (ordered : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (run : output.Conn.plan_owed iR iM eR eM row = ok output.Planned.Held) :
    0 < row.send_buffer.len.val := by
  unfold output.Conn.plan_owed at run
  obtain ⟨candidate, selected, run⟩ := bind_ok_inv run
  cases candidate with
  | none => exact plan_new_held_buffer_positive iR iM eR eM row run
  | some plan =>
    obtain ⟨held, capped, run⟩ := bind_ok_inv run
    cases held with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases ok_inj run
    | true =>
      have positive : 0 < plan.text.val := by
        unfold output.Conn.stamp_held at capped
        obtain ⟨room, _, capped⟩ := bind_ok_inv capped
        have both := ok_inj capped
        simp only [Bool.and_eq_true, decide_eq_true_eq] at both
        exact both.1
      have bound : plan.text.val ≤ row.send_buffer.len.val := by
        unfold output.Conn.plan_resend at selected
        cases resend : row.incarnation.resend with
        | No =>
          simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at selected
          have same : ({ row with incarnation.resend := .No } : conn.Conn B E) = row := by rw [← resend]
          rw [same] at selected
          obtain ⟨candidate, actual, bound⟩ := plan_first_total_with_buffer_bound iR iM eR eM lwE row sack maximum ordered
          exact bound plan (ok_inj (actual.symm.trans selected))
        | First =>
          simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at selected
          have same : ({ row with incarnation.resend := .First } : conn.Conn B E) = row := by rw [← resend]
          rw [same] at selected
          obtain ⟨candidate, actual, bound⟩ := plan_first_total_with_buffer_bound iR iM eR eM lwE row sack maximum ordered
          exact bound plan (ok_inj (actual.symm.trans selected))
        | Lost =>
          simp only [resend, bind_ok, uncurry_apply_pair, ↓reduceIte] at selected
          have same : ({ row with incarnation.resend := .Lost } : conn.Conn B E) = row := by rw [← resend]
          rw [same] at selected
          obtain ⟨candidate, actual, bound⟩ := plan_lost_total_with_buffer_bound iR iM eR eM lwE row sack mss maximum span
          exact bound plan (ok_inj (actual.symm.trans selected))
      exact positive.trans_le bound

private theorem plan_open_held_buffer_positive (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (sack : TcpLayerSackInv.SackBoardInv lwE row)
    (mss : row.incarnation.congestion.mss.val ≤ 65535) (maximum : row.incarnation.send.max.val < seq.LIMIT.val)
    (ordered : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (run : output.Conn.plan_open iR iM eR eM row = ok output.Planned.Held) :
    0 < row.send_buffer.len.val := by
  unfold output.Conn.plan_open at run
  split at run
  · simp only [lift, bind_ok] at run
    obtain ⟨candidate, _, run⟩ := bind_ok_inv run
    cases candidate <;> unfold output.segment_or_nothing at run <;> cases ok_inj run
  · cases resend : row.incarnation.resend with
    | No =>
      simp only [resend, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
      have same : ({ row with incarnation.resend := .No } : conn.Conn B E) = row := by rw [← resend]
      rw [same] at run
      exact plan_new_held_buffer_positive iR iM eR eM row run
    | First =>
      simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      have same : ({ row with incarnation.resend := .First } : conn.Conn B E) = row := by rw [← resend]
      rw [same] at run
      exact plan_owed_held_buffer_positive iR iM eR eM lwE row sack mss maximum ordered span run
    | Lost =>
      simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      have same : ({ row with incarnation.resend := .Lost } : conn.Conn B E) = row := by rw [← resend]
      rw [same] at run
      exact plan_owed_held_buffer_positive iR iM eR eM lwE row sack mss maximum ordered span run

/-- A real Held result requires buffered data; a queued empty FIN cannot take it. -/
theorem plan_held_buffer_positive {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    (held : planOf mem row = ok output.Planned.Held) :
    0 < row.send_buffer.len.val := by
  have wf := rows.slot_wf i row slot
  have openCase (four : HasFourTuple row.incarnation.state)
      (run : output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok output.Planned.Held) :
      0 < row.send_buffer.len.val := by
    have sack := wf.sack_board
    have bounds := wf.connected
    obtain ⟨_, _, lower, upper, maximum, span, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, congestion, _⟩ := bounds four
    exact plan_open_held_buffer_positive _ _ _ _ (runsLaw laws) row sack congestion.1 maximum
      (lower.trans upper) (span_of_room span) run
  change output.Conn.plan _ _ _ _ row = ok output.Planned.Held at held
  unfold output.Conn.plan at held
  cases state : row.incarnation.state with
  | Closed | Listen | SynSent | TimeWait =>
    rw [state] at held
    obtain ⟨candidate, _, held⟩ := bind_ok_inv held
    cases candidate <;> unfold output.segment_or_nothing at held <;> cases ok_inj held
  | SynReceived =>
    rw [state] at held
    unfold output.Conn.plan_syn_received at held
    by_cases initial : row.incarnation.send.next = row.incarnation.send.iss
    · simp only [initial, ↓reduceIte, lift, bind_ok] at held
      obtain ⟨candidate, _, held⟩ := bind_ok_inv held
      cases candidate <;> unfold output.segment_or_nothing at held <;> cases ok_inj held
    · simp only [initial, ↓reduceIte] at held
      cases fin : row.incarnation.send.fin with
      | None | Sent at_ =>
        simp only [fin, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at held
        obtain ⟨candidate, _, held⟩ := bind_ok_inv held
        cases candidate <;> unfold output.segment_or_nothing at held <;> cases ok_inj held
      | Queued =>
        simp only [fin, bind_ok, uncurry_apply_pair, ↓reduceIte] at held
        by_cases empty : row.send_buffer.len = 0#usize
        · simp only [empty, ↓reduceIte, lift, bind_ok] at held
          cases ok_inj held
        · simp only [empty, ↓reduceIte] at held
          obtain ⟨candidate, _, held⟩ := bind_ok_inv held
          cases candidate <;> unfold output.segment_or_nothing at held <;> cases ok_inj held
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    rw [state] at held
    exact openCase (by rw [state]; trivial) held

#print axioms plan_held_buffer_positive

/-- Full unconditional totality of `planOf mem row` for every well-formed slot row. -/
theorem planOf_total {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) :
    ∃ p, planOf mem row = ok p := by
  have hwf := hRows.slot_wf i row hslot
  unfold planOf output.Conn.plan
  have hlim := limit_val
  have hcyc := cycle_val
  have hu64 := u64_max_val
  have husz := usize_max_le_u64_max
  have hbuf2 : 2 * row.send_buffer.len.val ≤ U64.max := by
    have h1 := hwf.send_ring.1
    have h2 := hwf.send_ring.2.1
    omega
  have hopen : HasFourTuple row.incarnation.state →
      ∃ p, output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := by
    intro h4
    have h4w := hwf.connected h4
    have hiss_min := h4w.iss_min
    have hiss_una := h4w.iss_le_una
    have huna_next := h4w.una_le_next
    have hnext_max := h4w.next_le_max
    have hmax_lim := h4w.max_lt_limit
    have hwnd_lim := h4w.send_window_limit
    simp only [conn.Conn.send] at hiss_min hiss_una huna_next hnext_max hmax_lim hwnd_lim
    have hsack := hwf.sack_board
    have hnext : 1 ≤ row.incarnation.send.next.val := by omega
    have hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max := by omega
    have hiss : row.incarnation.send.iss.val < U64.max := by omega
    have hmss : row.incarnation.congestion.mss.val ≤ 65535 := ((hRows.connected hslot h4).congestion_wf).1
    unfold output.Conn.plan_open
    by_cases hni : row.incarnation.send.next = row.incarnation.send.iss
    · simp only [hni, ↓reduceIte, lift, bind_ok]
      obtain ⟨o, ho⟩ := plan_syn_total _ _ _ _ row (arrive.SYN ||| arrive.ACK)
      rw [ho, bind_ok]; exact seg_or_nothing_total o
    · simp only [hni, ↓reduceIte]
      cases hr : row.incarnation.resend with
      | No =>
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
        have hwith : ({ row with incarnation.resend := conn.Resend.No } : conn.Conn Bf Rn) = row := by rw [← hr]
        rw [hwith]
        exact plan_new_total _ _ _ _ row hiss hnext hwin hbuf2 hmss
      | First =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have hwith : ({ row with incarnation.resend := conn.Resend.First } : conn.Conn Bf Rn) = row := by rw [← hr]
        rw [hwith]
        unfold output.Conn.plan_owed output.Conn.plan_resend
        simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        rw [hwith]
        obtain ⟨o, ho⟩ := plan_first_total _ _ _ _ (runsLaw laws) row hsack h4w.max_lt_limit
          (Nat.le_trans h4w.una_le_next h4w.next_le_max)
        rw [ho, bind_ok]
        cases o with
        | some p =>
          obtain ⟨hb, hhb⟩ := stamp_held_total _ _ _ _ row p
          dsimp only
          rw [hhb, bind_ok]
          split
          · obtain ⟨o1, ho1, _⟩ := plan_ack_total _ _ _ _ row
            rw [ho1, bind_ok]
            cases o1 <;> exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        | none => exact plan_new_total _ _ _ _ row hiss hnext hwin hbuf2 hmss
      | Lost =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have hwith : ({ row with incarnation.resend := conn.Resend.Lost } : conn.Conn Bf Rn) = row := by rw [← hr]
        rw [hwith]
        unfold output.Conn.plan_owed output.Conn.plan_resend
        simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte]
        rw [hwith]
        obtain ⟨o, ho⟩ := plan_lost_total _ _ _ _ (runsLaw laws) row hsack hmss
          h4w.max_lt_limit (span_of_room h4w.send_room)
        rw [ho, bind_ok]
        cases o with
        | some p =>
          obtain ⟨hb, hhb⟩ := stamp_held_total _ _ _ _ row p
          dsimp only
          rw [hhb, bind_ok]
          split
          · obtain ⟨o1, ho1, _⟩ := plan_ack_total _ _ _ _ row
            rw [ho1, bind_ok]
            cases o1 <;> exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        | none => exact plan_new_total _ _ _ _ row hiss hnext hwin hbuf2 hmss
  cases hst : row.incarnation.state with
  | Closed | Listen =>
    obtain ⟨o, ho, _⟩ := plan_ack_total _ _ _ _ row
    rw [ho, bind_ok]; exact seg_or_nothing_total o
  | SynSent =>
    obtain ⟨o, ho⟩ := plan_syn_total _ _ _ _ row arrive.SYN
    rw [ho, bind_ok]; exact seg_or_nothing_total o
  | SynReceived => exact plan_syn_received_total _ _ _ _ row
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    exact hopen (by rw [hst]; trivial)
  | TimeWait =>
    obtain ⟨o, ho, _⟩ := plan_ack_total _ _ _ _ row
    rw [ho, bind_ok]; exact seg_or_nothing_total o

end PlanTotal

section AckNotNothing

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem plan_new_cold_ack_owed (row : conn.Conn B E) (u : U64) (p : output.Planned)
    (h : output.Conn.plan_new_cold iR iM eR eM row u = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨limited, -, h⟩ := bind_ok_inv h
  cases limited with
  | some pl => exact ⟨pl, (ok_inj h).symm⟩
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact plan_new_tx_ack_owed iR iM eR eM row u true p h ha h1 h2 h3
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact plan_new_text_ack_owed iR iM eR eM { row with incarnation.agreed := a } u text p h ha h1 h2 h3
    · exact plan_new_tx_ack_owed iR iM eR eM row u false p h ha h1 h2 h3

private theorem planNewBody_ack_owed (r0 : conn.Conn B E) (u : U64) (p : output.Planned)
    (hb : planNewBody iR iM eR eM r0 u = ok p)
    (ha0 : r0.incarnation.ack_owed = true)
    (h10 : r0.incarnation.state ≠ .Closed) (h20 : r0.incarnation.state ≠ .Listen) (h30 : r0.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold planNewBody at hb
  simp only [lift, bind_ok] at hb
  split at hb
  · exact plan_new_cold_ack_owed iR iM eR eM r0 u p hb ha0 h10 h20 h30
  · obtain ⟨⟨a, text⟩, _, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
    exact plan_new_text_ack_owed iR iM eR eM { r0 with incarnation.agreed := a } u text p hb ha0 h10 h20 h30

private theorem plan_new_ack_owed (row : conn.Conn B E) (p : output.Planned)
    (h : output.Conn.plan_new iR iM eR eM row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨o, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨oa, hoa, h⟩ := bind_ok_inv h
      obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM { row with incarnation.keep_alive_owed := o, incarnation.send := { row.incarnation.send with fin := f } }
      rw [hoa] at ho'; obtain rfl := ok_inj ho'
      obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
      rw [hp'] at h
      simp only [output.segment_or_nothing] at h
      obtain rfl := ok_inj h; exact ⟨_, rfl⟩
    · exact planNewBody_ack_owed iR iM eR eM { row with incarnation.keep_alive_owed := o, incarnation.send := { row.incarnation.send with fin := f } } u p h ha h1 h2 h3
  · exact planNewBody_ack_owed iR iM eR eM row u p h ha h1 h2 h3

/-- Whenever a synchronized or `SYN-RECEIVED` or `TIME-WAIT` row has `ack_owed = true`,
its `planOf` is a segment: neither `Nothing` nor `Held`. A retransmission held by the
timestamp byte budget gives way to the owed ACK. -/
theorem ack_owed_plan_segment {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (p : output.Planned)
    (hp : planOf mem row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold planOf output.Conn.plan at hp
  have hopen : ∀ (h4 : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .SynSent),
      output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p →
      ∃ pl, p = output.Planned.Segment pl := by
    intro ⟨hc, hl, hs⟩ ho
    unfold output.Conn.plan_open at ho
    by_cases hni : row.incarnation.send.next = row.incarnation.send.iss
    · simp only [hni, ↓reduceIte, lift, bind_ok] at ho
      obtain ⟨o, hoa, ho⟩ := bind_ok_inv ho
      unfold output.Conn.plan_syn at hoa
      simp only [hni, ↓reduceIte] at hoa
      obtain rfl := ok_inj hoa
      simp only [output.segment_or_nothing] at ho
      obtain rfl := ok_inj ho; exact ⟨_, rfl⟩
    · simp only [hni, ↓reduceIte] at ho
      obtain ⟨⟨r, b⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
      split at ho
      · exact plan_new_ack_owed _ _ _ _ { row with incarnation.resend := r } p ho ha hc hl hs
      · unfold output.Conn.plan_owed at ho
        obtain ⟨o, _, ho⟩ := bind_ok_inv ho
        cases o with
        | some _ =>
          obtain ⟨_, _, ho⟩ := bind_ok_inv ho
          split at ho
          · obtain ⟨o1, ho1, ho⟩ := bind_ok_inv ho
            obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ { row with incarnation.resend := r }
            rw [ho1] at ho'; obtain rfl := ok_inj ho'
            obtain ⟨p', hp'⟩ := hsome ha hc hl hs
            rw [hp'] at ho
            obtain rfl := ok_inj ho; exact ⟨_, rfl⟩
          · obtain rfl := ok_inj ho; exact ⟨_, rfl⟩
        | none => exact plan_new_ack_owed _ _ _ _ { row with incarnation.resend := r } p ho ha hc hl hs
  cases hst : row.incarnation.state with
  | Closed => exact absurd hst h1
  | Listen => exact absurd hst h2
  | SynSent => exact absurd hst h3
  | TimeWait =>
    rw [hst] at hp
    obtain ⟨o, hoa, hp⟩ := bind_ok_inv hp
    obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ row
    rw [hoa] at ho'; obtain rfl := ok_inj ho'
    obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
    rw [hp'] at hp
    simp only [output.segment_or_nothing] at hp
    obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
  | SynReceived =>
    rw [hst] at hp
    unfold output.Conn.plan_syn_received at hp
    by_cases hni : row.incarnation.send.next = row.incarnation.send.iss
    · simp only [hni, ↓reduceIte, lift, bind_ok] at hp
      obtain ⟨o, hoa, hp⟩ := bind_ok_inv hp
      unfold output.Conn.plan_syn at hoa
      simp only [hni, ↓reduceIte] at hoa
      obtain rfl := ok_inj hoa
      simp only [output.segment_or_nothing] at hp
      obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
    · simp only [hni, ↓reduceIte] at hp
      obtain ⟨⟨f, b⟩, _, hp⟩ := bind_ok_inv hp; simp only [uncurry_apply_pair] at hp
      cases b with
      | true =>
        simp only [↓reduceIte] at hp
        by_cases hbl : row.send_buffer.len = 0#usize
        · simp only [hbl, ↓reduceIte, lift, bind_ok] at hp
          obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
        · simp only [hbl, ↓reduceIte] at hp
          obtain ⟨o, hoa, hp⟩ := bind_ok_inv hp
          obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ { row with incarnation.send := { row.incarnation.send with fin := f } }
          rw [hoa] at ho'; obtain rfl := ok_inj ho'
          obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
          rw [hp'] at hp
          simp only [output.segment_or_nothing] at hp
          obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨o, hoa, hp⟩ := bind_ok_inv hp
        obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ { row with incarnation.send := { row.incarnation.send with fin := f } }
        rw [hoa] at ho'; obtain rfl := ok_inj ho'
        obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
        rw [hp'] at hp
        simp only [output.segment_or_nothing] at hp
        obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    rw [hst] at hp
    exact hopen ⟨h1, h2, h3⟩ hp

/-- Whenever a synchronized or `SYN-RECEIVED` or `TIME-WAIT` row has `ack_owed = true`,
its `planOf` is never `output.Planned.Nothing`. -/
theorem ack_owed_plan_not_nothing {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (p : output.Planned)
    (hp : planOf mem row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    p ≠ output.Planned.Nothing := by
  obtain ⟨_, rfl⟩ := ack_owed_plan_segment mem row p hp ha h1 h2 h3
  intro h; cases h

/-- A row that plans `Held` owes no ACK, in every state outside Closed, LISTEN and SYN-SENT:
`Held` clears `owes` without leaving an owed ACK behind it. -/
theorem held_plan_ack_not_owed {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
