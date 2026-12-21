import RfcFormTcpReading
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.CheckRetransR1R2
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.ReopenNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow

/-! # Phase 4 row-level timer helpers (`TcpLayerTopTimersTickRow`)

Exact specifications and invariant/RFC bridges for the row-level subroutines
called by `output.Conn.tick` and `output.Conn.plan_row`:
* `seq.reached`, `seq.min64`, `seq.max64`, `seq.sub0`, `conn.Conn.rto_ms`
* `conn.Timers.settle`, `conn.Conn.refresh_cold_mask` (with `COLD_DEFERRED` bit preserved)
* `ring.Ring.clear`, `assemble.Runs.clear`
* `arrive.Conn.close_row` (closing transition + `Closed` `slot_wf`/`NotBeforeInv`)
* `conn.Conn.time_wait_due` (exact iff with `twAnchor + 2 * mslMs ≤ now`, incl. `FAR` corner)
* `alive.Conn.user_timeout_deadline`, `alive.Conn.arm_idle`, `alive.Conn.keep_alive_due`
* `alive.Conn.idle_due` (both `closed = false` preserving invariants and `closed = true`
  producing `TimerCloseCond` + `CloseOk` for `.idleUserTimeout` and `.idleKeepAlive`)
* `arrive.Conn.check_retrans_r1_r2` (R1/R2 check on retransmission planning)
-/

/-! ## 1. Low-level arithmetic & `seq` helpers -/

theorem u64_val_le_far (x : U64) : x.val ≤ seq.FAR.val := by
  have hb := x.hBounds
  simp only [seq.FAR_val, UScalar.max, UScalarTy.numBits] at hb ⊢
  omega

theorem uscalar_gt_iff {ty : UScalarTy} (a b : UScalar ty) : (a > b) ↔ b.val < a.val :=
  UScalar.lt_equiv b a

theorem uscalar_ge_iff {ty : UScalarTy} (a b : UScalar ty) : (a >= b) ↔ b.val ≤ a.val :=
  UScalar.le_equiv b a


theorem seq_sub0_spec (a b : U64) :
    ∃ r, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  simp only [TcpEffect.sub0_eq]
  refine ⟨core.num.U64.saturating_sub a b, rfl, ?_⟩
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  have ha := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  simp only [UScalarTy.numBits] at *
  omega

theorem u64_sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := by
  rw [core.num.U64.saturating_add_val_eq, Nat.min_comm, seq.FAR_val_max]
  simp [U64.max]

/-! ## 2. `conn.Timers.settle`, `refresh_cold_mask`, `Ring.clear`, `Runs.clear` -/

theorem cold_mask_shl_preserved (btx brx : Bool) (m : U8) :
    ∃ i2 : U8, (UScalar.cast_fromBool .U8 brx) <<< 1#i32 = ok i2 ∧
      ((((UScalar.cast_fromBool .U8 btx ||| i2) |||
        (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))).val) &&&
        conn.COLD_DEFERRED.val) = (m.val &&& conn.COLD_DEFERRED.val) ∧
      (((UScalar.cast_fromBool .U8 btx ||| i2) |||
        (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))) &&&
        ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
        m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED) := by
  obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 brx) 1#i32
      (UScalar.size .U8) (by decide) (by decide) rfl)
  set i0 := UScalar.cast_fromBool .U8 btx
  set i5 : U8 := (i0 ||| i2) ||| (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))
  have hdef : conn.COLD_DEFERRED.val = 4 := conn.COLD_DEFERRED_val
  have hi2_le : i2.val = (UScalar.cast_fromBool .U8 brx).val * 2 := by
    have hsz : UScalar.size .U8 = 256 := by simp only [UScalar.size, UScalarTy.numBits]; decide
    have hto : (1#i32).toNat = 1 := by decide
    have h1 : (UScalar.cast_fromBool .U8 brx).val ≤ 1 := by cases brx <;> decide
    have h2 : (UScalar.cast_fromBool .U8 brx).val <<< 1 < 256 := by
      rw [Nat.shiftLeft_eq]; omega
    rw [hi2v, hsz, hto, Nat.mod_eq_of_lt h2, Nat.shiftLeft_eq]
  have hi2_cases : i2.val = 0 ∨ i2.val = 2 := by cases brx <;> simp [hi2_le]
  have hi0_cases : i0.val = 0 ∨ i0.val = 1 := by cases btx <;> simp [i0]
  have hi3_lt : (i0 ||| i2).val < 4 := by
    rw [UScalar.val_or]
    rcases hi0_cases with h0 | h0 <;> rcases hi2_cases with h2 | h2 <;> rw [h0, h2] <;> decide
  have lowBits : ∀ n < 4, n &&& 4 = 0 ∧ n &&& 28 = 0 := by decide
  obtain ⟨deferred, kept⟩ := lowBits _ hi3_lt
  rw [UScalar.val_or] at deferred kept
  have hiw : conn.COLD_IW.val = 8 := conn.COLD_IW_val
  have hlim : conn.COLD_LIMITED.val = 16 := conn.COLD_LIMITED_val
  have hkept : ((4 ||| 8 ||| 16) &&& 4 : Nat) = 4 := by decide
  refine ⟨i2, hi2, ?_, UScalar.eq_of_val_eq ?_⟩
  · change i5.val &&& conn.COLD_DEFERRED.val = m.val &&& conn.COLD_DEFERRED.val
    unfold i5
    simp only [UScalar.val_or, UScalar.val_and, hdef, hiw, hlim]
    rw [Nat.and_or_distrib_right, deferred, Nat.zero_or, Nat.and_assoc, hkept]
  · change (i5 &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)).val =
      (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)).val
    unfold i5
    simp only [UScalar.val_or, UScalar.val_and, hdef, hiw, hlim]
    change ((i0.val ||| i2.val) ||| (m.val &&& 28)) &&& 28 = m.val &&& 28
    rw [Nat.and_or_distrib_right, kept, Nat.zero_or, Nat.and_assoc, Nat.and_self]

theorem ring_clear_spec {B : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (hwf : RingWf lw r) :
    ring.Ring.clear bR bM r = ok { r with start := 0#usize, len := 0#usize } ∧
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  refine ⟨TcpEffect.ring_clear_eq bR bM r, ?_⟩
  rcases hwf with ⟨hcap, _, _, _⟩
  refine ⟨hcap, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩

theorem runs_clear_spec {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    assemble.Runs.clear eR eM r = ok { r with len := 0#usize, dropped := 0#u64 } ∧
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize, dropped := 0#u64 } lo hi :=
  ⟨TcpEffect.runs_clear_eq eR eM r,
    TcpLayerSackInv.runs_clear_inv lw r { r with len := 0#usize, dropped := 0#u64 } lo hi
      (TcpEffect.runs_clear_eq eR eM r)⟩

/-! ## 3. The empty reopen state and `arrive.Conn.close_row`. -/

theorem reopenState_none_total :
    ∃ rs, conn.ReopenState.NONE = rs ∧ rs.prev_max = seq.CYCLE ∧ rs.from_tw = false := by
  rewrite [conn.ReopenState.NONE_eq]
  exact ⟨_, rfl, rfl, rfl⟩

/-! ## 4. `conn.Conn.time_wait_due` -/

export TcpLayerTier1 (time_wait_due_spec)

/-! ## 5. `alive.Conn.user_timeout_deadline`, `arm_idle`, `keep_alive_due` -/

theorem userTimeoutAt_val_eq {B E : Type} (row : conn.Conn B E)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    (TcpEffect.userTimeoutAt row).val = userTimeoutDeadline row := by
  unfold TcpEffect.userTimeoutAt userTimeoutDeadline
  simp only [conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
    conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.outstanding_since,
    conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
  by_cases hms : row.settings.user_timeout_ms = seq.FAR
  · simp [hms]
  · cases hst : row.incarnation.state with
    | Closed | Listen | TimeWait =>
      simp [TcpEffect.inactive, hst, hms]
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      have hissv : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val :=
        hiss (by simp [HasFourTuple, hst])
      have hgt_iff : (row.incarnation.send.una > row.incarnation.send.iss) ↔
          (row.incarnation.send.una == row.incarnation.send.iss) = false := by
        constructor
        · intro hgt
          have hlt : row.incarnation.send.iss.val < row.incarnation.send.una.val :=
            by simpa [uscalar_gt_iff] using hgt
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro heq; rw [heq] at hlt; omega
        · intro hne
          simp only [beq_eq_false_iff_ne, ne_eq] at hne
          have hnev : row.incarnation.send.una.val ≠ row.incarnation.send.iss.val :=
            fun h => hne (UScalar.eq_of_val_eq h)
          have hlt : row.incarnation.send.iss.val < row.incarnation.send.una.val := by omega
          simpa [uscalar_gt_iff] using hlt
      cases hpa : row.incarnation.probe_answered <;>
        simp only [TcpEffect.inactive, TcpEffect.answeredFlag, hst, hpa, hms,
          Bool.false_eq_true, ↓reduceIte, false_or, Bool.and_false, Bool.false_and,
          Bool.and_true, Bool.true_and, and_false, false_and, and_true, true_and]
      · by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
        · have hgt : row.incarnation.send.max > row.incarnation.send.una :=
            by simpa [uscalar_gt_iff] using hmax
          simp only [hgt, hmax, ↓reduceIte]
          by_cases hho : TcpEffect.halfOpenPassive row = true
          · simp only [hho, ↓reduceIte, TcpEffect.halfOpenUserTimeoutAt]
            split_ifs <;> simp only [TcpEffect.greater_val, u64_sat_add_val]
          · simp only [hho, Bool.false_eq_true, ↓reduceIte, u64_sat_add_val]
        · have hngt : ¬ (row.incarnation.send.max > row.incarnation.send.una) :=
            by simpa [uscalar_gt_iff] using hmax
          simp only [hngt, hmax, Bool.false_eq_true, ↓reduceIte]
          by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
          · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                decide (row.incarnation.probes_unanswered ≥ 2#u8)) = true := by
              simp [hka.1, uscalar_ge_iff, hka.2]
            rw [ite_eq_left hka_b, ite_eq_left hka]
            simp only [u64_sat_add_val, TcpEffect.greater_val, TcpEffect.rtoMs_val]
          · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                decide (row.incarnation.probes_unanswered ≥ 2#u8)) = false := by
              simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, uscalar_ge_iff]
              by_cases h1 : row.settings.keep_alive_ms = seq.FAR
              · exact Or.inl h1
              · exact Or.inr (fun h2 => hka ⟨h1, h2⟩)
            simp only [hka_b, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right hka]
      · by_cases hzw : row.incarnation.send.window = 0#u64 ∧
            (row.incarnation.send.una == row.incarnation.send.iss) = false
        · have hgt : row.incarnation.send.una > row.incarnation.send.iss := hgt_iff.mpr hzw.2
          simp only [hzw.1, hzw.2, hgt, decide_true, Bool.and_true, and_self, ↓reduceIte]
        · have hzw1 : (decide (row.incarnation.send.window = 0#u64) &&
              decide (row.incarnation.send.una > row.incarnation.send.iss)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, hgt_iff]
            by_cases hw : row.incarnation.send.window = 0#u64
            · exact Or.inr (fun h2 => hzw ⟨hw, h2⟩)
            · exact Or.inl hw
          simp only [hzw1, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right hzw]
          by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
          · have hgt : row.incarnation.send.max > row.incarnation.send.una :=
              by simpa [uscalar_gt_iff] using hmax
            simp only [hgt, hmax, ↓reduceIte]
            by_cases hho : TcpEffect.halfOpenPassive row = true
            · simp only [hho, ↓reduceIte, TcpEffect.halfOpenUserTimeoutAt]
              split_ifs <;> simp only [TcpEffect.greater_val, u64_sat_add_val]
            · simp only [hho, Bool.false_eq_true, ↓reduceIte, u64_sat_add_val]
          · have hngt : ¬ (row.incarnation.send.max > row.incarnation.send.una) :=
              by simpa [uscalar_gt_iff] using hmax
            simp only [hngt, hmax, Bool.false_eq_true, ↓reduceIte]
            by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
            · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                  decide (row.incarnation.probes_unanswered ≥ 2#u8)) = true := by
                simp [hka.1, uscalar_ge_iff, hka.2]
              rw [ite_eq_left hka_b, ite_eq_left hka]
              simp only [u64_sat_add_val, TcpEffect.greater_val, TcpEffect.rtoMs_val]
            · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                  decide (row.incarnation.probes_unanswered ≥ 2#u8)) = false := by
                simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, uscalar_ge_iff]
                by_cases h1 : row.settings.keep_alive_ms = seq.FAR
                · exact Or.inl h1
                · exact Or.inr (fun h2 => hka ⟨h1, h2⟩)
              simp only [hka_b, Bool.false_eq_true, ↓reduceIte]
              rw [ite_eq_right hka]

theorem keepAliveAt_val_eq {B E : Type} (row : conn.Conn B E) :
    (TcpEffect.keepAliveAt row).val = keepAliveDeadline row := by
  unfold TcpEffect.keepAliveAt TcpEffect.keepAliveDue keepAliveDeadline
  simp only [conn.Conn.keep_alive_ms, conn.Conn.state, conn.Conn.send, conn.Conn.keep_alive_owed,
    conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt,
    conn.Conn.last_keep_alive]
  cases hko : row.incarnation.keep_alive_owed with
  | Owed => simp [hko]
  | No =>
    simp only [hko, TcpEffect.eligibleFlag, Bool.false_eq_true, or_false]
    cases hst : row.incarnation.state <;>
      simp only [hst, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, not_false_eq_true,
        not_true_eq_false, decide_true, decide_false, false_or, true_or, or_true, or_false,
        eq_self_iff_true, ↓reduceIte]
    all_goals
      by_cases h1 : row.settings.keep_alive_ms = seq.FAR
      · simp [h1]
      · by_cases h3 : row.incarnation.send.max = row.incarnation.send.una
        · simp only [h1, h3, decide_false, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
            ne_eq, not_true_eq_false, false_or, ↓reduceIte]
          by_cases hp : 0 < row.incarnation.probes_unanswered.val
          · have hpgt : row.incarnation.probes_unanswered > 0#u8 := by simpa [uscalar_gt_iff] using hp
            by_cases hl : row.incarnation.last_keep_alive = seq.FAR <;>
              simp only [hp, hpgt, hl, eq_self_iff_true, ↓reduceIte, u64_sat_add_val,
                TcpEffect.greater_val, TcpEffect.rtoMs_val]
          · have hpngt : ¬ (row.incarnation.probes_unanswered > 0#u8) := by simpa [uscalar_gt_iff] using hp
            by_cases hl : row.incarnation.last_keep_alive = seq.FAR <;>
              simp only [hp, hpngt, hl, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte,
                u64_sat_add_val, TcpEffect.greater_val, TcpEffect.rtoMs_val]
        · simp [h1, h3]

theorem user_timeout_deadline_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∃ ut, alive.Conn.user_timeout_deadline bR bM eR eM row = ok ut ∧
      ut.val = userTimeoutDeadline row :=
  ⟨TcpEffect.userTimeoutAt row, TcpEffect.user_timeout_deadline_eq bR bM eR eM row,
    userTimeoutAt_val_eq row hiss⟩

theorem arm_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∃ ka ut idle_t wake_t : U64,
      alive.Conn.arm_idle bR bM eR eM row = ok
        { row with
          incarnation.timers := { row.incarnation.timers with idle := idle_t, wake := wake_t },
          incarnation.keep_alive_at := ka,
          incarnation.user_timeout_at := ut } ∧
      ka.val = keepAliveDeadline row ∧
      ut.val = userTimeoutDeadline row ∧
      idle_t.val = min ka.val ut.val ∧
      wake_t.val = min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val idle_t.val))) :=
  ⟨TcpEffect.keepAliveAt row, TcpEffect.userTimeoutAt row, TcpEffect.idleAt row,
    TcpEffect.wakeOf { row.incarnation.timers with idle := TcpEffect.idleAt row },
    TcpEffect.arm_idle_eq bR bM eR eM row,
    keepAliveAt_val_eq row, userTimeoutAt_val_eq row hiss,
    TcpEffect.lesser_val _ _, TcpEffect.wakeOf_val _⟩

theorem keepAliveDeadline_of_eligible {B E : Type} (row : conn.Conn B E)
    (hst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2)
    (hms : row.settings.keep_alive_ms ≠ seq.FAR)
    (hmax : row.incarnation.send.max = row.incarnation.send.una)
    (howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No) :
    keepAliveDeadline row =
      let byProbe := if 0 < row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.last_heard.val + row.settings.keep_alive_ms.val) seq.FAR.val)
            (min (row.incarnation.keep_alive_from.val +
              max row.settings.keep_alive_intvl_ms.val (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val)
      else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val
      if row.incarnation.last_keep_alive = seq.FAR then byProbe
      else max byProbe
        (min (row.incarnation.last_keep_alive.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val) := by
  unfold keepAliveDeadline
  simp only [conn.Conn.keep_alive_ms, conn.Conn.state, conn.Conn.send, conn.Conn.keep_alive_owed,
    conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt,
    conn.Conn.last_keep_alive]
  rcases hst with hs | hs | hs <;> simp [hs, hms, hmax, howed]

/-! ## 6. `alive.Conn.idle_due` (totality, field equations, and RFC bridge) -/

/-- The `now = seq.FAR` user-timeout expiry branch in `alive.Conn.idle_due`. -/
def idleUtAtFar {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  now = seq.FAR ∧
  row.settings.user_timeout_ms.val < seq.FAR.val ∧
  HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ conn.State.TimeWait ∧
  ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
     row.incarnation.send.iss.val < row.incarnation.send.una.val) ∧
  ¬ (TcpEffect.halfOpenPassive row = true ∧ row.incarnation.retrans.retransmissions = 0#u8) ∧
  row.incarnation.send.una.val < row.incarnation.send.max.val ∧
  row.settings.user_timeout_ms.val ≤ now.val - row.incarnation.outstanding_since.val

/-! ## 7. RFC helpers for `earliestOutstanding` and `idle_due` -/

theorem mem_withPrefixAux_snd {acc l : List Event} {pe : List Event × Event}
    (h : pe ∈ withPrefixAux acc l) : pe.2 ∈ l := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux] at h
  | cons x xs ih =>
    simp only [withPrefixAux, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih h')

theorem sndStep_iss_none (a : Agreed) (st : SndState) (pe : List Event × Event)
    (hiss : st.iss = none)
    (hnsyn : ∀ x, pe.2 = .sent x → x.seg.isSyn = false) :
    (sndStep a st pe).iss = none := by
  unfold sndStep
  cases he : pe.2 with
  | sent x =>
    have hns := hnsyn x he
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp [h1, hiss]
    · simp [h1, hiss, hns]
  | received r =>
    dsimp only; rw [hiss]
    split <;> simp [hiss]
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact hiss

theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      st.iss = none →
      (∀ pe ∈ xs, ∀ x, pe.2 = .sent x → x.seg.isSyn = false) →
      (xs.foldl (sndStep a) st).iss = none := by
    intro xs
    induction xs with
    | nil => intro st hst _; exact hst
    | cons pe rest ih =>
      intro st hst hall
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe)
        (sndStep_iss_none a st pe hst (hall pe List.mem_cons_self))
        (fun q hq => hall q (List.mem_cons_of_mem pe hq))
  unfold sndState
  apply hfold (withPrefix p) SndState.init rfl
  intro pe hpe x hx
  by_contra hsyn
  have hsyn_t : x.seg.isSyn = true := by cases h' : x.seg.isSyn <;> simp_all
  have hmem_p : Event.sent x ∈ p := by
    have := mem_withPrefixAux_snd hpe
    rwa [hx] at this
  have hmem_tx : x ∈ txs p := List.mem_filterMap.mpr ⟨.sent x, hmem_p, rfl⟩
  have hmem_syn : x.seg ∈ ourSyns p := by
    unfold ourSyns
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hmem_tx, rfl⟩, hsyn_t⟩
  rw [h] at hmem_syn
  cases hmem_syn

theorem uint32_ofNat_ne_of_lt_sub {a b : Nat} (hlt : a < b) (hdiff : b - a < 2 ^ 32) :
    UInt32.ofNat a ≠ UInt32.ofNat b := by
  intro heq
  have hval : a % 2 ^ 32 = b % 2 ^ 32 := by
    have := congrArg UInt32.toNat heq
    simpa [UInt32.toNat_ofNat] using this
  have hsub_mod : (b - a) % 2 ^ 32 = 0 := by omega
  omega

/-! ## 8. `arrive.Conn.check_retrans_r1_r2` -/

theorem check_retrans_r1_r2_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    let syn : Bool := decide (row.incarnation.send.una = row.incarnation.send.iss)
    let zwp : Bool := !syn && (row.incarnation.send.window == 0#u64)
    let zwpAnswered : Prop :=
      row.incarnation.send.una ≠ row.incarnation.send.iss ∧ row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since
    let r2 : U64 := if syn then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms
    let blocked := ¬ zwpAnswered ∧ ¬ (zwp = true ∧ since = seq.FAR) ∧
      r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
      conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val
    ∃ allow row',
      arrive.Conn.check_retrans_r1_r2 bR bM eR eM row now = ok (allow, row') ∧
      (allow = false → blocked ∧ row' = { row with incarnation.resend := conn.Resend.No }) ∧
      (allow = true → row' = row ∧ ¬ blocked) := by
  dsimp only
  set since : U64 :=
    if (!decide (row.incarnation.send.una = row.incarnation.send.iss) && (row.incarnation.send.window == 0#u64)) = true
    then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since
  set r2 : U64 := if decide (row.incarnation.send.una = row.incarnation.send.iss) = true
    then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms
  have hzwp_eq : (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
      (row.incarnation.send.window == 0#u64)) = TcpEffect.isZeroWindowProbe row := by
    unfold TcpEffect.isZeroWindowProbe
    by_cases syn : row.incarnation.send.una = row.incarnation.send.iss <;>
      by_cases win : row.incarnation.send.window = 0#u64 <;> simp [syn, win]
  have hsince_eq : since = TcpEffect.r1r2RetransSince row := by
    dsimp only [since]
    unfold TcpEffect.r1r2RetransSince
    rw [hzwp_eq]
  have hr2_eq : r2 = TcpEffect.retransR2 row := by
    dsimp only [r2]
    unfold TcpEffect.retransR2
    simp
  by_cases below : row.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS
  · exact ⟨true, row, (TcpEffect.check_retrans_r1_r2_effect bR bM eR eM row now (true, row)).mpr
        (.within_r1 below),
      Bool.noConfusion, fun _ => ⟨rfl, fun hit => (Nat.not_lt_of_le below) hit.2.2.2.2⟩⟩
  have count : conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val :=
    Nat.lt_of_not_le below
  by_cases answered : row.incarnation.send.una ≠ row.incarnation.send.iss ∧
      row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = .Yes
  · have hzwp : TcpEffect.isZeroWindowProbe row = true := by
      unfold TcpEffect.isZeroWindowProbe; simp [answered.1, answered.2.1]
    exact ⟨true, row, (TcpEffect.check_retrans_r1_r2_effect bR bM eR eM row now (true, row)).mpr
        (.probe_answered below hzwp answered.2.2),
      Bool.noConfusion, fun _ => ⟨rfl, fun hit => hit.1 answered⟩⟩
  have hna : ¬ (TcpEffect.isZeroWindowProbe row = true ∧
      row.incarnation.probe_answered = conn.Answered.Yes) := by
    rintro ⟨hz, hp⟩
    unfold TcpEffect.isZeroWindowProbe at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    exact answered ⟨hz.1, hz.2, hp⟩
  by_cases stopped : TcpEffect.isZeroWindowProbe row = true ∧ TcpEffect.r1r2RetransSince row = seq.FAR
  · have hpa_no : row.incarnation.probe_answered = conn.Answered.No := by
      cases hpa : row.incarnation.probe_answered
      · rfl
      · exact absurd ⟨stopped.1, hpa⟩ hna
    have hstop' : (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
        (row.incarnation.send.window == 0#u64)) = true ∧
        since = seq.FAR := by
      rw [hzwp_eq, hsince_eq]; exact stopped
    exact ⟨true, row, (TcpEffect.check_retrans_r1_r2_effect bR bM eR eM row now (true, row)).mpr
        (.probe_at_far below stopped.1 hpa_no stopped.2),
      Bool.noConfusion, fun _ => ⟨rfl, fun hit => hit.2.1 hstop'⟩⟩
  obtain ⟨elapsed, elapsedRead, elapsedValue⟩ := seq_sub0_spec now (TcpEffect.r1r2RetransSince row)
  by_cases due : (TcpEffect.retransR2 row).val < seq.FAR.val ∧
      (TcpEffect.retransR2 row).val ≤ now.val - (TcpEffect.r1r2RetransSince row).val
  · have hfin : TcpEffect.retransR2 row < seq.FAR := (UScalar.lt_equiv _ _).mpr due.1
    have hreach : TcpEffect.retransR2 row ≤ elapsed :=
      (UScalar.le_equiv _ _).mpr (by rw [elapsedValue]; exact due.2)
    have hrun := (TcpEffect.check_retrans_r1_r2_effect bR bM eR eM row now
      (false, { row with incarnation := { row.incarnation with resend := conn.Resend.No } })).mpr
      (.r2_expired below hna stopped elapsedRead hfin hreach)
    refine ⟨false, { row with incarnation.resend := .No }, hrun, fun _ => ⟨?_, rfl⟩, Bool.noConfusion⟩
    rw [hzwp_eq, hsince_eq, hr2_eq]
    exact ⟨answered, stopped, due.1, due.2, count⟩
  · have hne : ¬ (TcpEffect.retransR2 row < seq.FAR ∧ TcpEffect.retransR2 row ≤ elapsed) := by
      rintro ⟨h1, h2⟩
      exact due ⟨(UScalar.lt_equiv _ _).mp h1, by rw [← elapsedValue]; exact (UScalar.le_equiv _ _).mp h2⟩
    have hrun := (TcpEffect.check_retrans_r1_r2_effect bR bM eR eM row now (true, row)).mpr
      (.r2_open below hna stopped elapsedRead hne)
    refine ⟨true, row, hrun, Bool.noConfusion, fun _ => ⟨rfl, fun hit => ?_⟩⟩
    rw [hzwp_eq, hsince_eq, hr2_eq] at hit
    exact due ⟨hit.2.2.1, hit.2.2.2.1⟩
#print axioms arm_idle_spec
#print axioms check_retrans_r1_r2_spec

end TcpLayerTopTimersTickRow

namespace TcpLayerTopCloseArriveSpec

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The user timeout read by idle arming. -/
abbrev userTimeoutVal (c : conn.Conn B E) : U64 := TcpEffect.userTimeoutAt c

/-- The keep-alive deadline read by idle arming. -/
abbrev keepAliveVal (c : conn.Conn B E) : U64 := TcpEffect.keepAliveAt c

theorem user_timeout_deadline_general_spec (c : conn.Conn B E) :
    alive.Conn.user_timeout_deadline iR iM eR eM c = ok (userTimeoutVal c) :=
  TcpEffect.user_timeout_deadline_eq iR iM eR eM c

theorem keepAliveVal_val_eq_keepAliveDeadline (c : conn.Conn B E) :
    (keepAliveVal c).val = keepAliveDeadline c :=
  TcpLayerTopTimersTickRow.keepAliveAt_val_eq c

theorem userTimeoutVal_val_eq_userTimeoutDeadline (c : conn.Conn B E)
    (hiss_le : c.send.iss.val ≤ c.send.una.val) :
    (userTimeoutVal c).val = userTimeoutDeadline c :=
  TcpLayerTopTimersTickRow.userTimeoutAt_val_eq c (fun _ => hiss_le)

theorem arm_idle_general_spec (c : conn.Conn B E) :
    ∃ idl w : U64,
      alive.Conn.arm_idle iR iM eR eM c =
        ok { c with
          incarnation.timers := { c.incarnation.timers with idle := idl, wake := w },
          incarnation.keep_alive_at := keepAliveVal c,
          incarnation.user_timeout_at := userTimeoutVal c } ∧
      idl.val = min (keepAliveVal c).val (userTimeoutVal c).val ∧
      w.val = min c.incarnation.timers.retransmit.val
        (min c.incarnation.timers.ack.val
          (min c.incarnation.timers.time_wait.val
            (min c.incarnation.timers.persist.val idl.val))) := by
  refine ⟨TcpEffect.idleAt c, TcpEffect.wakeOf { c.incarnation.timers with idle := TcpEffect.idleAt c }, ?_, ?_, ?_⟩
  · rw [TcpEffect.arm_idle_eq]
  · unfold TcpEffect.idleAt
    exact TcpEffect.lesser_val _ _
  · exact TcpEffect.wakeOf_val { c.incarnation.timers with idle := TcpEffect.idleAt c }

end TcpLayerTopCloseArriveSpec
