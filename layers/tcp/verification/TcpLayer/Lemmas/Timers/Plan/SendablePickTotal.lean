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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val max64_val sub0_val)
open TcpLayerTopTimersTickRow (seq_sub0_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlan

/-! # Phase 4: row planning totality, ACK non-emptiness, and `Takes.pull` facts

Pure row-level properties shared by `wake_step`, `progress_step`, and `prepare_step`:
* `planOf_total`: under `RowsInv.slot_wf` (plus the `plan_lost` `cwnd` overflow bound
  pending the 1-line `saturating_add` fix in `output.rs:519`), `output.Conn.plan`
  never fails on any well-formed row.
* `ack_owed_plan_not_nothing`: whenever a non-`Closed`/`Listen`/`SynSent` row has
  `row.incarnation.ack_owed = true`, `planOf mem row = ok p` implies `p ≠ .Nothing`.
* `pull_ne_taken`: `Tcp`'s `Takes.pull` never returns `Pulled.Taken` (discharging
  `progress_step` clause 1 vacuously).
* `pull_clock_le`: `Tcp`'s `Takes.pull` never decreases `s.clock` (discharging
  `progress_step` clause 2).
* `pull_nothing_no_pending`: if `Takes.pull s now = ok (.Nothing, s')` under
  `HostQueueInv`, then every slot in `s` has `row.reports.pending = false`.
-/

/-! ## `seq` total helpers -/

theorem sub0_exists (a b : U64) : ∃ v, seq.sub0 a b = ok v ∧ v.val = a.val - b.val := by
  exact seq_sub0_spec a b

theorem min64_exists (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a.val < b.val
  · have h' : a < b := h
    refine ⟨a, by simp [h'], by omega⟩
  · have h' : ¬ (a < b) := h
    refine ⟨b, by simp [h'], by omega⟩

theorem max64_exists (a b : U64) : ∃ v, seq.max64 a b = ok v ∧ v.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a.val < b.val
  · have h' : a < b := h
    refine ⟨b, by simp [h'], by omega⟩
  · have h' : ¬ (a < b) := h
    refine ⟨a, by simp [h'], by omega⟩

theorem reached_exists (a b : U64) :
    ∃ r, seq.reached a b = ok r ∧ (r = true ↔ a.val ≤ b.val ∧ a.val < seq.FAR.val) := by
  unfold seq.reached
  refine ⟨(a <= b) && (a < seq.FAR), rfl, ?_⟩
  simp [UScalar.le_equiv, UScalar.lt_equiv]

theorem cast_usize_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx := x.hBounds
  have hle : UScalarTy.Usize.numBits ≤ 64 := by
    cases System.Platform.numBits_eq with
    | inl h => simp [UScalarTy.numBits, h]
    | inr h => simp [UScalarTy.numBits, h]
  exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hle)

theorem uscalar_u64_max : UScalar.max .U64 = 18446744073709551615 := by
  scalar_tac

theorem u64_max_val : U64.max = 18446744073709551615 := by
  scalar_tac

theorem limit_val : seq.LIMIT.val = 4611686018427387904 := by
  simp [seq.LIMIT]

theorem cycle_val : seq.CYCLE.val = 4294967296 := by
  simp [seq.CYCLE]

theorem usize_max_le_u64_max : Usize.max ≤ U64.max := by
  rw [Usize.max_def, u64_max_val]
  cases System.Platform.numBits_eq with
  | inl e => simp [Usize.numBits, e]
  | inr e => simp [Usize.numBits, e]

section PlanTotal

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem plan_ack_total (row : conn.Conn B E) :
    ∃ o, output.Conn.plan_ack iR iM eR eM row = ok o ∧
      (row.incarnation.ack_owed = true →
        row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen → row.incarnation.state ≠ .SynSent →
        ∃ p, o = some p) := by
  unfold output.Conn.plan_ack
  have hbody : ∀ b : Bool,
      ∃ o : Option output.Plan, (if row.incarnation.ack_owed && !b then
        ok (some { seq := row.incarnation.send.max, text := 0#u64, flags := arrive.ACK })
      else ok none) = ok o ∧ (row.incarnation.ack_owed = true → b = false → ∃ p, o = some p) := by
    intro b
    cases ha : row.incarnation.ack_owed <;> cases b
    · exact ⟨none, rfl, fun h _ => by cases h⟩
    · exact ⟨none, rfl, fun h _ => by cases h⟩
    · simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
      exact ⟨_, rfl, fun _ _ => ⟨_, rfl⟩⟩
    · exact ⟨none, rfl, fun _ h => by cases h⟩
  cases hst : row.incarnation.state <;> simp only [bind_ok]
  all_goals
    obtain ⟨o, ho, hsome⟩ := hbody _
    exact ⟨o, ho, fun ha h1 h2 h3 => by
      first
      | exact hsome ha rfl
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3⟩

theorem plan_syn_total (row : conn.Conn B E) (flags : U8) :
    ∃ o, output.Conn.plan_syn iR iM eR eM row flags = ok o := by
  unfold output.Conn.plan_syn
  by_cases h : row.incarnation.send.next = row.incarnation.send.iss
  · exact ⟨some { seq := row.incarnation.send.iss, text := 0#u64, flags }, by simp [h]⟩
  · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM row
    exact ⟨o, by simp [h, ho]⟩

theorem seg_or_nothing_total (o : Option output.Plan) :
    ∃ p, output.segment_or_nothing o = ok p := by
  cases o <;> exact ⟨_, rfl⟩

theorem plan_syn_received_total (row : conn.Conn B E) :
    ∃ p, output.Conn.plan_syn_received iR iM eR eM row = ok p := by
  unfold output.Conn.plan_syn_received
  by_cases h : row.incarnation.send.next = row.incarnation.send.iss
  · simp only [h, ↓reduceIte, lift, bind_ok]
    obtain ⟨o, ho⟩ := plan_syn_total iR iM eR eM row (arrive.SYN ||| arrive.ACK)
    rw [ho, bind_ok]; exact seg_or_nothing_total o
  · simp only [h, ↓reduceIte]
    cases hf : row.incarnation.send.fin with
    | None =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.None } }
      change ∃ p, (do let o1 ← output.Conn.plan_ack iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.None } }; output.segment_or_nothing o1) = ok p
      rw [ho, bind_ok]; exact seg_or_nothing_total o
    | Queued =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      by_cases hbl : row.send_buffer.len = 0#usize
      · simp only [hbl, ↓reduceIte]
        cases row.incarnation.ecn.timer_hold <;> simp [lift]
      · simp only [hbl, ↓reduceIte]
        obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.Queued } }
        change ∃ p, (do let o1 ← output.Conn.plan_ack iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.Queued } }; output.segment_or_nothing o1) = ok p
        rw [ho, bind_ok]; exact seg_or_nothing_total o
    | Sent at' =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.Sent at' } }
      change ∃ p, (do let o1 ← output.Conn.plan_ack iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.Sent at' } }; output.segment_or_nothing o1) = ok p
      rw [ho, bind_ok]; exact seg_or_nothing_total o

theorem unsent_total (row : conn.Conn B E) :
    ∃ u, conn.Conn.unsent iR iM eR eM row = ok u ∧
      u.val = row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) := by
  unfold conn.Conn.unsent
  obtain ⟨s, hs, hsv⟩ := sub0_exists row.incarnation.send.next row.incarnation.send.una
  obtain ⟨u, hu, huv⟩ := sub0_exists (UScalar.cast .U64 row.send_buffer.len) s
  refine ⟨u, by simp [hs, lift, hu], ?_⟩
  rw [huv, cast_usize_u64_val, hsv]

theorem sack_blocks_cap_total (row : conn.Conn B E) (has_text : Bool) :
    ∃ k, output.Conn.sack_blocks_cap iR iM eR eM row has_text = ok k ∧ k.val ≤ 4 := by
  unfold output.Conn.sack_blocks_cap
  cases row.incarnation.agreed.sack with
  | Off => exact ⟨0#usize, by simp, by decide⟩
  | On =>
    by_cases hl : row.early.len = 0#usize
    · exact ⟨0#usize, by simp [hl], by decide⟩
    · simp only [bind_ok, Bool.not_true, hl, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hbody : ∀ (st : Bool),
          (match row.incarnation.agreed.stamps with | .Off => ok false | .On => ok true) = ok st →
          ∃ k, (do
            let max_blocks ← if st then ok 3#usize else ok 4#usize
            let raw ← if row.early.len < max_blocks then ok row.early.len else ok max_blocks
            if has_text && (row.incarnation.agreed.send_mss = 0#u64) then ok 0#usize
            else
              let avail ← if has_text then row.incarnation.agreed.send_mss - 1#u64 else ok row.incarnation.agreed.send_mss
              let fit ←
                if st then avail / 8#u64
                else if avail >= 12#u64 then (do let i ← avail - 4#u64; i / 8#u64) else ok 0#u64
              let i ← lift (UScalar.cast .U64 raw)
              if i < fit then ok raw else ok (UScalar.cast .Usize fit)) = ok k ∧ k.val ≤ 4 := by
        intro st _
        let mb : Usize := if st then 3#usize else 4#usize
        have hmb_le : mb.val ≤ 4 := by cases st <;> decide
        let raw : Usize := if row.early.len < mb then row.early.len else mb
        have hraw_le : raw.val ≤ 4 := by
          dsimp [raw]
          split
          · rename_i hlt; have : row.early.len.val < mb.val := hlt; omega
          · exact hmb_le
        have hmb_eq : (if st then ok 3#usize else ok 4#usize) = ok mb := by cases st <;> rfl
        have hraw_eq : (if row.early.len < mb then ok row.early.len else ok mb) = ok raw := by
          dsimp [raw]; split <;> rfl
        rw [hmb_eq, bind_ok, hraw_eq, bind_ok]
        by_cases hzero : has_text = true ∧ row.incarnation.agreed.send_mss = 0#u64
        · exact ⟨0#usize, by simp [hzero.1, hzero.2], by decide⟩
        · have hzf : (has_text && decide (row.incarnation.agreed.send_mss = 0#u64)) = false := by
            cases has_text <;> simp_all
          simp only [hzf, Bool.false_eq_true, ↓reduceIte]
          have hav : ∃ avail : U64,
              (if has_text then row.incarnation.agreed.send_mss - 1#u64 else ok row.incarnation.agreed.send_mss) = ok avail := by
            cases has_text with
            | false => exact ⟨row.incarnation.agreed.send_mss, rfl⟩
            | true =>
              have hm0 : row.incarnation.agreed.send_mss ≠ 0#u64 := fun h => hzero ⟨rfl, h⟩
              have hmpos : 1 ≤ row.incarnation.agreed.send_mss.val := by
                by_contra h0
                apply hm0; apply UScalar.eq_of_val_eq
                show row.incarnation.agreed.send_mss.val = 0; omega
              obtain ⟨avail, hav, _⟩ := ok_of_spec (UScalar.sub_spec (x := row.incarnation.agreed.send_mss) (y := 1#u64) (by scalar_tac))
              exact ⟨avail, hav⟩
          obtain ⟨avail, hav⟩ := hav
          have hfit : ∃ fit : U64,
              (if st then avail / 8#u64
               else if avail >= 12#u64 then (do let i ← avail - 4#u64; i / 8#u64) else ok 0#u64) = ok fit := by
            cases st with
            | true =>
              obtain ⟨q, hq, _⟩ := UScalar.div_spec avail (y := 8#u64) (by decide)
              exact ⟨q, by simp [hq]⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases h12 : avail.val ≥ 12
              · have h12' : avail >= 12#u64 := h12
                obtain ⟨a4, ha4, _⟩ := ok_of_spec (UScalar.sub_spec (x := avail) (y := 4#u64) (by scalar_tac))
                obtain ⟨q, hq, _⟩ := UScalar.div_spec a4 (y := 8#u64) (by decide)
                exact ⟨q, by simp [h12', ha4, hq]⟩
              · have h12' : ¬ (avail >= 12#u64) := h12
                exact ⟨0#u64, by simp [h12']⟩
          obtain ⟨fit, hfit⟩ := hfit
          rw [hav, bind_ok, hfit, bind_ok]; simp only [lift, bind_ok]
          by_cases hlt : (UScalar.cast .U64 raw).val < fit.val
          · have hlt' : UScalar.cast .U64 raw < fit := hlt
            exact ⟨raw, by simp [hlt'], hraw_le⟩
          · have hlt' : ¬ (UScalar.cast .U64 raw < fit) := hlt
            have hfit_le : fit.val ≤ raw.val := by
              rw [cast_usize_u64_val] at hlt; omega
            refine ⟨UScalar.cast .Usize fit, by simp [hlt'], ?_⟩
            rw [UScalar.cast_val_eq]
            exact Nat.le_trans (Nat.mod_le _ _) (by omega)
      cases hst : row.incarnation.agreed.stamps with
      | Off => simp only [bind_ok]; exact hbody false (by simp [hst])
      | On => simp only [bind_ok]; exact hbody true (by simp [hst])

theorem fits_total (row : conn.Conn B E) (u mss : U64)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max) :
    ∃ v, output.Conn.fits iR iM eR eM row u mss = ok v := by
  unfold output.Conn.fits
  obtain ⟨w, hw, hwv⟩ := min64_exists row.incarnation.send.window row.incarnation.congestion.cwnd
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.una) (y := w) (by omega))
  obtain ⟨rm, hrm, _⟩ := sub0_exists i row.incarnation.send.next
  obtain ⟨i1, hi1, _⟩ := min64_exists rm u
  obtain ⟨v, hv, _⟩ := min64_exists i1 mss
  exact ⟨v, by simp [hw, hi, hrm, hi1, hv]⟩

theorem sendable_unsent_total (row : conn.Conn B E) (u mss : U64)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, output.Conn.sendable_unsent iR iM eR eM row u mss = ok v := by
  unfold output.Conn.sendable_unsent
  cases hfast : ((row.incarnation.send.next = row.incarnation.send.una) && (u <= row.incarnation.send.window)) with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨i, hi, _⟩ := min64_exists row.incarnation.congestion.cwnd u
    obtain ⟨v, hv, _⟩ := min64_exists i mss
    exact ⟨v, by simp [hi, hv]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_u64 := uscalar_u64_max
    have hu64 := u64_max_val
    obtain ⟨w, hw, hwv⟩ := min64_exists row.incarnation.send.window row.incarnation.congestion.cwnd
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.una) (y := w) (by omega))
    obtain ⟨us, hus, _⟩ := sub0_exists i row.incarnation.send.next
    obtain ⟨bt, hbt, hbtv⟩ := min64_exists u us
    have hmul_b : (2#u64).val * bt.val ≤ UScalar.max .U64 := by
      change 2 * bt.val ≤ UScalar.max .U64; omega
    obtain ⟨i1, hi1, _⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := bt) hmul_b)
    cases row.settings.nagle <;> (
      simp only [hw, hi, hus, hbt, hi1, bind_ok]
      split
      · obtain ⟨v, hv, _⟩ := min64_exists bt mss
        exact ⟨v, hv⟩
      · exact ⟨0#u64, rfl⟩)

theorem fin_goes_total (row : conn.Conn B E) (text unsent : U64) :
    ∃ b, output.Conn.fin_goes iR iM eR eM row text unsent = ok b := by
  unfold output.Conn.fin_goes
  cases row.incarnation.send.fin <;> exact ⟨_, rfl⟩

theorem ts_byte_room_total (row : conn.Conn B E) :
    ∃ r, output.Conn.ts_byte_room iR iM eR eM row = ok r := by
  unfold output.Conn.ts_byte_room
  cases hst : row.incarnation.agreed.stamps with
  | Off => exact ⟨seq.FAR, by simp [hst]⟩
  | On =>
    simp only [hst, bind_ok, ↓reduceIte]
    split
    · obtain ⟨v, hv, _⟩ := sub0_exists 2147483647#u64 0#u64
      exact ⟨v, by simp [hv]⟩
    · obtain ⟨v, hv, _⟩ := sub0_exists 2147483647#u64 (UScalar.cast .U64 row.incarnation.send_cold.ts_bytes)
      exact ⟨v, by simp [hv]⟩

theorem stamp_held_total (row : conn.Conn B E) (p : output.Plan) :
    ∃ b, output.Conn.stamp_held iR iM eR eM row p = ok b := by
  unfold output.Conn.stamp_held
  obtain ⟨r, hr⟩ := ts_byte_room_total iR iM eR eM row
  rw [hr, bind_ok]
  exact ⟨_, rfl⟩

theorem sendable_counted_total (row : conn.Conn B E) (u mss : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, output.Conn.sendable_counted iR iM eR eM row u mss = ok v := by
  unfold output.Conn.sendable_counted
  obtain ⟨t, ht⟩ := sendable_unsent_total iR iM eR eM row u mss hwin hu2
  rw [ht, bind_ok]
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.iss) (y := 1#u64) (by
    change row.incarnation.send.iss.val + 1 ≤ UScalar.max .U64; omega))
  rw [hi]
  have hseg : ∃ n, congestion.initial_window_segments row.incarnation.congestion.mss = ok n := by
    unfold congestion.initial_window_segments
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := hseg
  cases phase : row.incarnation.congestion.recovery <;>
    by_cases small : row.incarnation.congestion.cwnd ≤ row.incarnation.congestion.mss <;>
    simp only [phase, small, decide_true, decide_false, Bool.false_eq_true,
      Bool.true_and, Bool.false_and, not_false_eq_true, not_true_eq_false, ↓reduceIte,
      bind_ok, uncurry_apply_pair, hn]
  all_goals
    split
    · obtain ⟨d, hd, _⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.next
      obtain ⟨v, hv, _⟩ := min64_exists t d
      exact ⟨v, by rw [hd, bind_ok, hv]⟩
    · exact ⟨t, rfl⟩

theorem sendable_pick_total (row : conn.Conn B E) (counted : Bool) (u mss : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, (if counted then output.Conn.sendable_counted iR iM eR eM row u mss
      else output.Conn.sendable_unsent iR iM eR eM row u mss) = ok v := by
  split
  · exact sendable_counted_total iR iM eR eM row u mss hiss hwin hu2
  · exact sendable_unsent_total iR iM eR eM row u mss hwin hu2

theorem plan_new_text_total (r0 : conn.Conn B E) (u text : U64)
    (hwin : r0.incarnation.send.una.val + r0.incarnation.send.window.val ≤ U64.max)
    (hnext : 1 ≤ r0.incarnation.send.next.val) :
    ∃ p, output.Conn.plan_new_text iR iM eR eM r0 u text = ok p := by
  unfold output.Conn.plan_new_text
  obtain ⟨fin, hfin⟩ := fin_goes_total iR iM eR eM r0 text u
  rw [hfin, bind_ok]
  split
  · have hfl : ∃ fl : U8, (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = ok fl := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ := hfl
    rw [hfl, bind_ok]
    cases fin <;> simp [lift]
  · obtain ⟨b, hb, _⟩ := reached_exists r0.incarnation.timers.persist r0.now
    rw [hb, bind_ok]
    split
    · obtain ⟨ft, hft⟩ := fits_total iR iM eR eM r0 u r0.incarnation.agreed.send_mss hwin
      rw [hft, bind_ok]
      simp only [lift, bind_ok]
      split <;> exact ⟨_, rfl⟩
    · cases r0.incarnation.keep_alive_owed <;> (
        rw [bind_ok]
        split
        · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := r0.incarnation.send.next) (y := 1#u64) (by scalar_tac))
          exact ⟨output.Planned.Segment { seq := s1, text := 0#u64, flags := arrive.ACK }, by simp [hs1]⟩
        · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM r0
          rw [ho, bind_ok]
          cases o with
          | some p => exact ⟨output.Planned.Segment p, rfl⟩
          | none =>
            by_cases hu : u > 0#u64
            · exact ⟨output.Planned.Held, by simp [hu]⟩
            · exact ⟨output.Planned.Nothing, by simp [hu]⟩)

def planNewBody (r0 : conn.Conn B E) (u : U64) : Result output.Planned := do
  let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
  let i1 ← lift (i ||| conn.COLD_LIMITED)
  let i2 ← lift (r0.incarnation.cold_mask &&& i1)
  if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM r0 u
  else
    let (a, text) ←
      if u > 0#u64 then
        do let text1 ← output.Conn.sendable_unsent iR iM eR eM r0 u r0.incarnation.agreed.send_mss
           ok (r0.incarnation.agreed, text1)
      else ok (r0.incarnation.agreed, 0#u64)
    output.Conn.plan_new_text iR iM eR eM { r0 with incarnation.agreed := a } u text

theorem lost_edge_loop_total (rows : Slice assemble.Run) (len : Usize) (mss dropped : U64)
    (lo hi : Nat)
    (hRuns : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (hmss : mss.val ≤ 65535)
    (hspan : hi - lo ≤ 1073741826) :
    ∀ (fuel : Nat) (above_bytes above_runs : U64) (i : Usize),
      i.val ≤ fuel → i.val ≤ len.val →
      (∀ j (hj : j < len.val), j = i.val →
        above_bytes.val + (rows.val[j]'(Nat.lt_of_lt_of_le hj hRuns.le_len)).start.val ≤ hi) →
      (i.val = len.val → above_bytes.val = 0) → above_runs.val < 3 →
      ∃ e, assemble.lost_edge_loop rows mss dropped above_bytes above_runs i = ok e ∧ e.val ≤ hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro ab ar i hfuel _ _ _ _
    have hi0 : ¬ (i > 0#usize) := fun h => by have : 0 < i.val := h; omega
    refine ⟨0#u64, ?_, Nat.zero_le _⟩
    rw [assemble.lost_edge_loop]; simp only [hi0, ↓reduceIte]
  | succ fuel ih =>
    intro ab ar i hfuel hile hab hab0 har
    have hm_u64 := uscalar_u64_max
    by_cases hpos : 0 < i.val
    · have hpos' : i > 0#usize := hpos
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi1v' : i1.val = i.val - 1 := by simpa using hi1v.1
      have hi1_lt_len : i1.val < len.val := by omega
      have hi1_lt_rows : i1.val < rows.val.length := Nat.lt_of_lt_of_le hi1_lt_len hRuns.le_len
      have hidx : Slice.index_usize rows i1 = ok (rows.val[i1.val]'hi1_lt_rows) := by
        simp [Slice.index_usize, hi1_lt_rows]
      set run := rows.val[i1.val]'hi1_lt_rows
      have hrb := hRuns.bounds i1.val hi1_lt_len
      have hrb1 : lo ≤ run.start.val := hrb.1
      have hrb2 : run.start.val < run.«end».val := hrb.2.1
      have hrb3 : run.«end».val ≤ hi := hrb.2.2
      -- the octets counted so far lie above this run (the runs are apart)
      have habEnd : ab.val + run.«end».val ≤ hi := by
        by_cases hil : i.val < len.val
        · have hap : run.«end».val < (rows.val[i1.val + 1]'(by
              have := hRuns.le_len; omega)).start.val := hRuns.apart i1.val (by omega)
          have hnext := hab (i1.val + 1) (by omega) (by omega)
          omega
        · have := hab0 (by omega)
          omega
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := run.«end») (y := run.start) (by omega))
      have hi2v' : i2.val = run.«end».val - run.start.val := by simpa using hi2v.1
      have hab_b : ab.val + i2.val ≤ UScalar.max .U64 := by rw [hm_u64]; omega
      obtain ⟨ab1, hab1, hab1v⟩ := ok_of_spec (UScalar.add_spec (x := ab) (y := i2) hab_b)
      have hab1v' : ab1.val = ab.val + i2.val := by simpa using hab1v
      have runCount : ∃ ar1, (if dropped ≤ run.start then ar + 1#u64 else ok ar) = ok ar1 := by
        by_cases kept : dropped ≤ run.start
        · have har_b : ar.val + (1#u64).val ≤ UScalar.max .U64 := by
            rw [hm_u64]; change ar.val + 1 ≤ 18446744073709551615; omega
          obtain ⟨ar1, added, _⟩ := ok_of_spec (UScalar.add_spec (x := ar) (y := 1#u64) har_b)
          exact ⟨ar1, by simpa only [kept, ↓reduceIte] using added⟩
        · exact ⟨ar, by simp only [kept, ↓reduceIte]⟩
      obtain ⟨ar1, har1⟩ := runCount
      by_cases h3 : ar1.val ≥ 3
      · have h3' : ar1 >= 3#u64 := h3
        refine ⟨run.start, ?_, by omega⟩
        rw [assemble.lost_edge_loop]
        simp only [hpos', ↓reduceIte, hi1, hidx, hi2, hab1, har1, h3', bind_ok]
      · have h3' : ¬ (ar1 >= 3#u64) := h3
        have hmul_b : (2#u64).val * mss.val ≤ UScalar.max .U64 := by
          rw [hm_u64]; change 2 * mss.val ≤ 18446744073709551615; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hmul_b)
        by_cases hgt : (mss > 0#u64) && (ab1 > i3)
        · refine ⟨run.start, ?_, by omega⟩
          rw [assemble.lost_edge_loop]
          simp only [hpos', ↓reduceIte, hi1, hidx, hi2, hab1, har1, h3', hi3, hgt, bind_ok]
        · obtain ⟨e, he, heli⟩ := ih ab1 ar1 i1 (by omega) (by omega)
            (fun j hj hji => by
              subst hji
              show ab1.val + run.start.val ≤ hi
              omega)
            (fun _ => by omega) (by omega)
          refine ⟨e, ?_, heli⟩
          rw [assemble.lost_edge_loop]
          simp only [hpos', ↓reduceIte, hi1, hidx, hi2, hab1, har1, h3', hi3, hgt, bind_ok, he,
            Bool.false_eq_true]
    · have hpos' : ¬ (i > 0#usize) := hpos
      refine ⟨0#u64, ?_, Nat.zero_le _⟩
      rw [assemble.lost_edge_loop]; simp only [hpos', ↓reduceIte]

private theorem first_hole_loop_total (rows : Slice assemble.Run) (len : Usize) (mx : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∀ (fuel : Nat) (cur : U64) (i : Usize),
      len.val - i.val ≤ fuel → cur.val < mx.val →
      ∃ hs he, assemble.first_hole_loop rows len mx cur i = ok (hs, he) ∧
        hs.val ≤ he.val ∧ he.val ≤ mx.val ∧ (hs.val < he.val → cur.val ≤ hs.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur i hfuel hlt
    have hge : ¬ (i < len) := fun h => by have : i.val < len.val := h; omega
    refine ⟨cur, mx, ?_, by omega, le_refl _, fun _ => le_refl _⟩
    rw [assemble.first_hole_loop]; simp only [hge, ↓reduceIte]
  | succ fuel ih =>
    intro cur i hfuel hlt
    by_cases hilt : i.val < len.val
    · have hilt' : i < len := hilt
      have hi_rows : i.val < rows.val.length := Nat.lt_of_lt_of_le hilt hlen
      have hidx : Slice.index_usize rows i = ok (rows.val[i.val]'hi_rows) := by
        simp [Slice.index_usize, hi_rows]
      set run := rows.val[i.val]'hi_rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi1v' : i1.val = i.val + 1 := by simpa using hi1v
      by_cases h1 : run.«end».val ≤ cur.val
      · have h1' : run.«end» <= cur := h1
        obtain ⟨hs, he, heq, hle, hmx, hcur⟩ := ih cur i1 (by omega) hlt
        refine ⟨hs, he, ?_, hle, hmx, hcur⟩
        rw [assemble.first_hole_loop]
        simp only [hilt', ↓reduceIte, hidx, h1', hi1, bind_ok, heq]
      · have h1' : ¬ (run.«end» <= cur) := h1
        by_cases h2 : cur.val < run.start.val
        · have h2' : run.start > cur := h2
          obtain ⟨m1, hm1, hm1v⟩ := min64_exists run.start mx
          refine ⟨cur, m1, ?_, by omega, by omega, fun _ => le_refl _⟩
          rw [assemble.first_hole_loop]
          simp only [hilt', ↓reduceIte, hidx, h1', h2', hm1, bind_ok]
        · have h2' : ¬ (run.start > cur) := h2
          by_cases h3 : mx.val ≤ run.«end».val
          · have h3' : run.«end» >= mx := h3
            refine ⟨mx, mx, ?_, le_refl _, le_refl _, fun h => by omega⟩
            rw [assemble.first_hole_loop]
            simp only [hilt', ↓reduceIte, hidx, h1', h2', h3', bind_ok]
          · have h3' : ¬ (run.«end» >= mx) := h3
            obtain ⟨hs, he, heq, hle, hmx, hcur⟩ := ih run.«end» i1 (by omega) (by omega)
            refine ⟨hs, he, ?_, hle, hmx, fun hlt2 => by have := hcur hlt2; omega⟩
            rw [assemble.first_hole_loop]
            simp only [hilt', ↓reduceIte, hidx, h1', h2', h3', hi1, bind_ok, heq]
    · have hge : ¬ (i < len) := hilt
      refine ⟨cur, mx, ?_, by omega, le_refl _, fun _ => le_refl _⟩
      rw [assemble.first_hole_loop]; simp only [hge, ↓reduceIte]

theorem first_hole_total (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (frm mx : U64)
    (hlen : r.len.val ≤ (lwE.view r.rows).length) :
    ∃ hs he, assemble.Runs.first_hole eR eM r frm mx = ok (hs, he) ∧
      (hs.val < he.val → frm.val ≤ hs.val ∧ he.val ≤ mx.val) := by
  unfold assemble.Runs.first_hole assemble.first_hole
  rw [lwE.as_ref, bind_ok]
  by_cases hge : mx.val ≤ frm.val
  · have hge' : frm >= mx := hge
    exact ⟨frm, frm, by simp [hge'], fun h => by omega⟩
  · have hge' : ¬ (frm >= mx) := hge
    obtain ⟨hs, he, heq, _, hmx, hcur⟩ :=
      first_hole_loop_total (lwE.view r.rows) r.len mx hlen r.len.val frm 0#usize
        (by simp) (by omega)
    exact ⟨hs, he, by simp [hge', heq], fun h => ⟨hcur h, hmx⟩⟩

theorem plan_again_total_with_text (row : conn.Conn B E) (start text : U64)
    (hsum : start.val + text.val ≤ U64.max) :
    ∃ p, output.Conn.plan_again iR iM eR eM row start text = ok p ∧ p.text = text := by
  unfold output.Conn.plan_again
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  have hfin_body : ∀ fn : Bool,
      ∃ p : output.Plan, (do
        let flags ← if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK
        if fn then do let flags1 ← lift (flags ||| arrive.FIN); ok ({ seq := start, text, flags := flags1 } : output.Plan)
        else ok ({ seq := start, text, flags } : output.Plan)) = ok p ∧ p.text = text := by
    intro fn
    have hfl : ∃ fl : U8, (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = ok fl := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ := hfl
    rw [hfl, bind_ok]
    cases fn <;> simp [lift]
  cases row.incarnation.send.fin with
  | None => simp only [bind_ok]; exact hfin_body false
  | Queued => simp only [bind_ok]; exact hfin_body false
  | Sent at' =>
    obtain ⟨s, hs, _⟩ := ok_of_spec (UScalar.add_spec (x := start) (y := text) (by omega))
    simp only [hs, bind_ok]
    exact hfin_body (decide (s = at'))

end PlanTotal

section AckNotNothing

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem plan_new_text_ack_owed (r0 : conn.Conn B E) (u text : U64) (p : output.Planned)
    (hb : output.Conn.plan_new_text iR iM eR eM r0 u text = ok p)
    (ha0 : r0.incarnation.ack_owed = true)
    (h10 : r0.incarnation.state ≠ .Closed) (h20 : r0.incarnation.state ≠ .Listen) (h30 : r0.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold output.Conn.plan_new_text at hb
  obtain ⟨fin, _, hb⟩ := bind_ok_inv hb
  split at hb
  · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
    split at hb
    · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      obtain rfl := ok_inj hb; exact ⟨_, rfl⟩
    · obtain rfl := ok_inj hb; exact ⟨_, rfl⟩
  · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
    split at hb
    · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      split at hb <;> (obtain rfl := ok_inj hb; exact ⟨_, rfl⟩)
    · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      split at hb
      · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
        obtain rfl := ok_inj hb; exact ⟨_, rfl⟩
      · obtain ⟨o, ho, hb⟩ := bind_ok_inv hb
        obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM r0
        rw [ho] at ho'; obtain rfl := ok_inj ho'
        obtain ⟨p', hp'⟩ := hsome ha0 h10 h20 h30
        rw [hp'] at hb
        obtain rfl := ok_inj hb; exact ⟨_, rfl⟩

end AckNotNothing

section PullFacts

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## `Takes.pull` facts (`progress_step` clauses 1 & 2 and `CleanAt` report draining) -/

private theorem pull_report_loop_ne_taken :
    ∀ (fuel : Nat) (t : Rw) (b : Bool) (count at_ : Usize) (t' : Rw) (b' : Bool),
      count.val - at_.val ≤ fuel →
      Tcp.pull_report_loop mem t b count at_ = ok (.Taken, t', b') → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro t b count at_ t' b' hfuel h
    have hge : ¬ (at_ < count) := fun hlt => by have : at_.val < count.val := hlt; omega
    rw [Tcp.pull_report_loop] at h
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | succ fuel ih =>
    intro t b count at_ t' b' hfuel h
    rw [Tcp.pull_report_loop] at h
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      simp only [hlt', ↓reduceIte] at h
      obtain ⟨⟨o, back⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        exact ih (back none) b count at1 t' b' (by omega) h
      | some row =>
        cases hp : row.reports.pending with
        | true =>
          simp only [hp, ↓reduceIte] at h
          obtain ⟨⟨o1, c⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none =>
            obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
            have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
            exact ih (back (some c)) b count at1 t' b' (by omega) h
          | some rep =>
            obtain ⟨tr, _, h⟩ := bind_ok_inv h
            cases (Prod.mk.inj (ok_inj h)).1
        | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
          exact ih (back (some row)) b count at1 t' b' (by omega) h
    · have hge : ¬ (at_ < count) := hlt
      simp only [hge, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

/-- `Tcp`'s `Takes.pull` never returns `Pulled.Taken`. -/
theorem pull_ne_taken
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (h : (tcpTakes mem).pull s now = ok (.Taken, s')) : False := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = ok (.Taken, s') at h
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at h
  split at h
  · unfold Tcp.pull_report_at Tcp.pull_report at h
    rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
    obtain ⟨count, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨p, t', b'⟩, hloop, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hp : p = .Taken := (Prod.mk.inj (ok_inj h)).1
    subst hp
    exact pull_report_loop_ne_taken mem count.val _ _ count 0#usize t' b' (by simp) hloop
  · cases (Prod.mk.inj (ok_inj h)).1

/-- `Tcp`'s `Takes.pull` never decreases `s.clock`. -/
theorem pull_clock_le {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {p}
    (h : (tcpTakes mem).pull s now = ok (p, s')) : s.clock.val ≤ s'.clock.val := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = ok (p, s') at h
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at h
  split at h
  · unfold Tcp.pull_report_at Tcp.pull_report at h
    rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
    obtain ⟨count, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨p1, t', b'⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hs' : s' = { stepped s now with rows := t', reports_owed := b' } :=
      (Prod.mk.inj (ok_inj h)).2.symm
    rw [hs']
    change s.clock.val ≤ (stepped s now).clock.val
    rw [stepped_clock, effNow_val]
    exact Nat.le_max_right _ _
  · have hs' : s' = s := (Prod.mk.inj (ok_inj h)).2.symm
    rw [hs']

theorem take_report_some_of_pending {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (c : conn.Conn B E)
    (hp : row.reports.pending = true)
    (hne : rowPendingReports row ≠ [])
    (ht : conn.Conn.take_report iR iM eR eM row = ok (none, c)) : False := by
  unfold conn.Conn.take_report conn.Conn.refresh_has_report at ht
  cases hc : row.reports.close <;> cases hu : row.reports.urgent <;>
    cases hi : row.reports.icmp.active <;> cases hr : row.reports.r1 <;>
    by_cases ha : 0 < row.reports.abandoned.val <;>
    simp [hp, hc, hu, hi, hr, ha, conn.IcmpReport.NONE, rowPendingReports] at hne ht

end PullFacts
end TcpLayerTopTimersPlan
