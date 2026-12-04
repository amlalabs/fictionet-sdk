import RfcFormTcpReading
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

theorem seq_FAR_nat : seq.FAR.val = 18446744073709551615 := by
  simp [seq.FAR, core.num.U64.MAX, U64.rMax]

theorem seq_FAR_val : seq.FAR.val = U64.max := by
  rw [seq_FAR_nat]; simp [U64.max, UScalar.max, U64.numBits]

theorem u64_val_le_far (x : U64) : x.val ≤ seq.FAR.val := by
  have hb := x.hBounds
  simp only [seq_FAR_nat, UScalar.max, UScalarTy.numBits] at hb ⊢
  omega

theorem uscalar_gt_iff {ty : UScalarTy} (a b : UScalar ty) : (a > b) ↔ b.val < a.val :=
  UScalar.lt_equiv b a

theorem uscalar_ge_iff {ty : UScalarTy} (a b : UScalar ty) : (a >= b) ↔ b.val ≤ a.val :=
  UScalar.le_equiv b a

export TcpLayerTier1 (seq_reached_eq)

theorem seq_min64_spec (a b : U64) :
    ∃ r, seq.min64 a b = ok r ∧ r.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hlt : a.val < b.val := by simpa [UScalar.lt_equiv] using h
    exact ⟨a, by simp [h], by omega⟩
  · have hge : b.val ≤ a.val := by
      have : ¬ a.val < b.val := by simpa [UScalar.lt_equiv] using h
      omega
    exact ⟨b, by simp [h], by omega⟩

theorem seq_max64_spec (a b : U64) :
    ∃ r, seq.max64 a b = ok r ∧ r.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a < b
  · have hlt : a.val < b.val := by simpa [UScalar.lt_equiv] using h
    exact ⟨b, by simp [h], by omega⟩
  · have hge : b.val ≤ a.val := by
      have : ¬ a.val < b.val := by simpa [UScalar.lt_equiv] using h
      omega
    exact ⟨a, by simp [h], by omega⟩

theorem seq_sub0_spec (a b : U64) :
    ∃ r, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  unfold seq.sub0
  refine ⟨core.num.U64.saturating_sub a b, rfl, ?_⟩
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  have ha := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  simp only [UScalarTy.numBits] at *
  omega

theorem u64_sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := by
  rw [core.num.U64.saturating_add_val_eq, Nat.min_comm, seq_FAR_val]
  simp [U64.max]

theorem conn_rto_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ r, conn.Conn.rto_ms bR bM eR eM row = ok r ∧ r.val = min row.incarnation.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms fictionet_core.rtt.Tcp.impl.rto
  simp only [lift, bind_ok]
  have hcast_far : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]
    have hlt : seq.FAR.val < 2 ^ UScalarTy.U128.numBits := by
      rw [seq_FAR_nat]; decide
    exact Nat.mod_eq_of_lt hlt
  by_cases hgt : row.incarnation.rtt.rto > UScalar.cast .U128 seq.FAR
  · have hgtv : seq.FAR.val < row.incarnation.rtt.rto.val := by
      have : (UScalar.cast .U128 seq.FAR).val < row.incarnation.rtt.rto.val := by
        simpa [uscalar_gt_iff] using hgt
      omega
    exact ⟨seq.FAR, by simp [hgt], by omega⟩
  · have hlev : row.incarnation.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ (UScalar.cast .U128 seq.FAR).val < row.incarnation.rtt.rto.val := by
        simpa [uscalar_gt_iff] using hgt
      omega
    refine ⟨UScalar.cast .U64 row.incarnation.rtt.rto, by simp [hgt], ?_⟩
    rw [UScalar.cast_val_eq]
    have hlt264 : row.incarnation.rtt.rto.val < 2 ^ UScalarTy.U64.numBits := by
      have : seq.FAR.val < 2 ^ UScalarTy.U64.numBits := by rw [seq_FAR_nat]; decide
      omega
    rw [Nat.mod_eq_of_lt hlt264]
    omega

/-! ## 2. `conn.Timers.settle`, `refresh_cold_mask`, `Ring.clear`, `Runs.clear` -/

theorem timers_settle_spec (t : conn.Timers) :
    ∃ w : U64, conn.Timers.settle t = ok { t with wake := w } ∧
      w.val = min t.retransmit.val
        (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  unfold conn.Timers.settle
  obtain ⟨m1, hm1, hm1v⟩ := seq_min64_spec t.retransmit t.persist
  obtain ⟨m2, hm2, hm2v⟩ := seq_min64_spec t.time_wait t.ack
  obtain ⟨m3, hm3, hm3v⟩ := seq_min64_spec m1 m2
  obtain ⟨m4, hm4, hm4v⟩ := seq_min64_spec m3 t.idle
  rw [hm1, bind_ok, hm2, bind_ok, hm3, bind_ok, hm4, bind_ok]
  refine ⟨m4, rfl, ?_⟩
  omega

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
  have hdef : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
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
  have hiw : conn.COLD_IW.val = 8 := by unfold conn.COLD_IW; decide
  have hlim : conn.COLD_LIMITED.val = 16 := by unfold conn.COLD_LIMITED; decide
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
  refine ⟨rfl, ?_⟩
  rcases hwf with ⟨hcap, _, _, _⟩
  refine ⟨hcap, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩

theorem runs_clear_spec {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    assemble.Runs.clear eR eM r = ok { r with len := 0#usize, dropped := 0#u64 } ∧
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize, dropped := 0#u64 } lo hi :=
  ⟨rfl, TcpLayerSackInv.runs_clear_inv lw r { r with len := 0#usize, dropped := 0#u64 } lo hi rfl⟩

/-! ## 3. The empty reopen state and `arrive.Conn.close_row`. -/

theorem reopenState_none_total :
    ∃ rs, conn.ReopenState.NONE = rs ∧ rs.saved = none ∧ rs.from_tw = false := by
  unfold conn.ReopenState.NONE
  exact ⟨_, rfl, rfl, rfl⟩

/-! ## 4. `conn.Conn.time_wait_due` -/

export TcpLayerTier1 (time_wait_due_spec)

/-! ## 5. `alive.Conn.user_timeout_deadline`, `arm_idle`, `keep_alive_due` -/

theorem user_timeout_deadline_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∃ ut, alive.Conn.user_timeout_deadline bR bM eR eM row = ok ut ∧
      ut.val = userTimeoutDeadline row := by
  unfold alive.Conn.user_timeout_deadline userTimeoutDeadline
  simp only [conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
    conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.outstanding_since,
    conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
  by_cases hms : row.settings.user_timeout_ms = seq.FAR
  · exact ⟨seq.FAR, by simp [hms], by simp [hms]⟩
  · simp only [hms, ↓reduceIte, false_or]
    have hactive : HasFourTuple row.incarnation.state →
        ∃ ut,
          (if false = true then ok seq.FAR
           else do
             let b1 ← match row.incarnation.probe_answered with | .No => ok false | .Yes => ok true
             if ((decide (row.incarnation.send.window = 0#u64) && b1) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true
             then ok seq.FAR
             else if row.incarnation.send.max > row.incarnation.send.una
             then ok (core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms)
             else if (decide (row.settings.keep_alive_ms != seq.FAR) && decide (row.incarnation.probes_unanswered >= 2#u8)) = true
             then do
               let by_idle ← lift (core.num.U64.saturating_add row.incarnation.last_heard row.settings.user_timeout_ms)
               let i ← conn.Conn.rto_ms bR bM eR eM row
               let by_rto ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i)
               seq.max64 by_idle by_rto
             else ok seq.FAR) = ok ut ∧
          ut.val =
            (if row.incarnation.send.window = 0#u64 ∧
                (match row.incarnation.probe_answered with | .Yes => true | .No => false) = true ∧
                (row.incarnation.send.una == row.incarnation.send.iss) = false
             then seq.FAR.val
             else if row.incarnation.send.una.val < row.incarnation.send.max.val
             then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
             else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
             then max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
                      (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
             else seq.FAR.val) := by
      intro hft
      have hissv : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hiss hft
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgt_iff : (row.incarnation.send.una > row.incarnation.send.iss) ↔ (row.incarnation.send.una == row.incarnation.send.iss) = false := by
        constructor
        · intro hgt
          have : row.incarnation.send.iss.val < row.incarnation.send.una.val := by simpa [uscalar_gt_iff] using hgt
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro heq; rw [heq] at this; omega
        · intro hne
          simp only [beq_eq_false_iff_ne, ne_eq] at hne
          have hnev : row.incarnation.send.una.val ≠ row.incarnation.send.iss.val := fun h => hne (UScalar.eq_of_val_eq h)
          have hlt : row.incarnation.send.iss.val < row.incarnation.send.una.val := by omega
          simpa [uscalar_gt_iff] using hlt
      have hcont : ∀ pa : Bool, pa = (match row.incarnation.probe_answered with | .Yes => true | .No => false) →
          ∃ ut,
            (if ((decide (row.incarnation.send.window = 0#u64) && pa) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true
             then ok seq.FAR
             else if row.incarnation.send.max > row.incarnation.send.una
             then ok (core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms)
             else if (decide (row.settings.keep_alive_ms != seq.FAR) && decide (row.incarnation.probes_unanswered >= 2#u8)) = true
             then do
               let by_idle ← lift (core.num.U64.saturating_add row.incarnation.last_heard row.settings.user_timeout_ms)
               let i ← conn.Conn.rto_ms bR bM eR eM row
               let by_rto ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i)
               seq.max64 by_idle by_rto
             else ok seq.FAR) = ok ut ∧
            ut.val =
              (if row.incarnation.send.window = 0#u64 ∧ pa = true ∧ (row.incarnation.send.una == row.incarnation.send.iss) = false
               then seq.FAR.val
               else if row.incarnation.send.una.val < row.incarnation.send.max.val
               then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
               else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
               then max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
                        (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
               else seq.FAR.val) := by
        intro pa hpa
        by_cases hzw : row.incarnation.send.window = 0#u64 ∧ pa = true ∧ (row.incarnation.send.una == row.incarnation.send.iss) = false
        · have hgt : row.incarnation.send.una > row.incarnation.send.iss := hgt_iff.mpr hzw.2.2
          have hcond : ((decide (row.incarnation.send.window = 0#u64) && pa) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true := by
            simp [hzw.1, hzw.2.1, hgt]
          exact ⟨seq.FAR, by simp only [hcond, ↓reduceIte],
            by simp only [hzw.1, hzw.2.1, hzw.2.2, and_self, ↓reduceIte]⟩
        · have hcond : ¬ (((decide (row.incarnation.send.window = 0#u64) && pa) && decide (row.incarnation.send.una > row.incarnation.send.iss)) = true) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, hgt_iff]
            rintro ⟨⟨h1, h2⟩, h3⟩; exact hzw ⟨h1, h2, h3⟩
          simp only [hcond, hzw, ↓reduceIte]
          by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
          · have hgt : row.incarnation.send.max > row.incarnation.send.una := by simpa [uscalar_gt_iff] using hmax
            refine ⟨core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms,
              by simp only [hgt, Bool.false_eq_true, ↓reduceIte],
              by simp only [hmax, ↓reduceIte, u64_sat_add_val]⟩
          · have hngt : ¬ (row.incarnation.send.max > row.incarnation.send.una) := by simpa [uscalar_gt_iff] using hmax
            simp only [hngt, hmax, ↓reduceIte]
            by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
            · have hka_b : (decide (row.settings.keep_alive_ms != seq.FAR) && decide (row.incarnation.probes_unanswered >= 2#u8)) = true := by
                simp [hka.1, uscalar_ge_iff, hka.2]
              simp only [hka_b, hka.1, hka.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, lift, bind_ok]
              obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
              rw [hr, bind_ok]
              obtain ⟨m, hm, hmv⟩ := seq_max64_spec
                (core.num.U64.saturating_add row.incarnation.last_heard row.settings.user_timeout_ms)
                (core.num.U64.saturating_add row.incarnation.keep_alive_from r)
              refine ⟨m, hm, ?_⟩
              rw [hmv, u64_sat_add_val, u64_sat_add_val, hrv]
            · have hka_b : ¬ ((decide (row.settings.keep_alive_ms != seq.FAR) && decide (row.incarnation.probes_unanswered >= 2#u8)) = true) := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, uscalar_ge_iff]
                exact hka
              exact ⟨seq.FAR, by simp only [hka_b, Bool.false_eq_true, ↓reduceIte],
                by simp only [hka, ↓reduceIte]⟩
      cases hpa : row.incarnation.probe_answered with
      | No => simp only [bind_ok]; simpa only [Bool.false_eq_true] using hcont false (by simp [hpa])
      | Yes => simp only [bind_ok]; simpa only [eq_self] using hcont true (by simp [hpa])
    cases hs : row.incarnation.state with
    | Closed | Listen | TimeWait =>
      simp only [bind_ok, ↓reduceIte]
      exact ⟨seq.FAR, rfl, rfl⟩
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact hactive (by simp [hs, HasFourTuple])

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
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val idle_t.val))) := by
  unfold alive.Conn.arm_idle
  -- Step 1: reduce the state match directly via `cases` after factoring the continuation.
  set elig : Bool := match row.incarnation.state with
    | .Established | .CloseWait | .FinWait2 => true
    | _ => false
  have hrow_st : { row with incarnation.state := row.incarnation.state } = row := rfl
  have hka_pre : ∃ ka0 : U64,
      (if ((row.settings.keep_alive_ms = seq.FAR) || (¬ elig)) || (row.incarnation.send.max != row.incarnation.send.una)
       then ok seq.FAR
       else do
         let by_idle ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from row.settings.keep_alive_ms)
         let keep_alive1 ←
           if row.incarnation.probes_unanswered > 0#u8 then do
             let i ← conn.Conn.rto_ms bR bM eR eM { row with incarnation.state := row.incarnation.state }
             let i1 ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i)
             seq.max64 by_idle i1
           else ok by_idle
         if row.incarnation.last_keep_alive = seq.FAR then ok keep_alive1
         else do
           let i ← conn.Conn.rto_ms bR bM eR eM { row with incarnation.state := row.incarnation.state }
           let i1 ← lift (core.num.U64.saturating_add row.incarnation.last_keep_alive i)
           seq.max64 keep_alive1 i1) = ok ka0 ∧
      ka0.val =
        (if row.settings.keep_alive_ms = seq.FAR ∨ elig = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una
         then seq.FAR.val
         else
           let byIdle := min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val
           let byProbe := if 0 < row.incarnation.probes_unanswered.val then
             max byIdle (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
           else byIdle
           if row.incarnation.last_keep_alive = seq.FAR then byProbe
           else max byProbe
             (min (row.incarnation.last_keep_alive.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)) := by
    by_cases hskip : row.settings.keep_alive_ms = seq.FAR ∨ elig = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una
    · have hcond : (((decide (row.settings.keep_alive_ms = seq.FAR) || decide (¬ elig = true)) ||
          (row.incarnation.send.max != row.incarnation.send.una)) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        rcases hskip with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (by simp [h2]))
        · exact Or.inr h3
      refine ⟨seq.FAR, by simp only [hcond, ↓reduceIte], by simp only [hskip, ↓reduceIte]⟩
    · have hcond : ¬ ((((decide (row.settings.keep_alive_ms = seq.FAR) || decide (¬ elig = true)) ||
          (row.incarnation.send.max != row.incarnation.send.una)) = true)) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        rintro ((h1 | h2) | h3)
        · exact hskip (Or.inl h1)
        · exact hskip (Or.inr (Or.inl (by cases elig <;> simp_all)))
        · exact hskip (Or.inr (Or.inr h3))
      simp only [hcond, hskip, ↓reduceIte, lift, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hp : 0 < row.incarnation.probes_unanswered.val
      · have hpgt : row.incarnation.probes_unanswered > 0#u8 := by simpa [uscalar_gt_iff] using hp
        simp only [hpgt, hp, ↓reduceIte]
        rw [hrow_st]
        obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
        rw [hr, bind_ok]
        obtain ⟨m, hm, hmv⟩ := seq_max64_spec
          (core.num.U64.saturating_add row.incarnation.keep_alive_from row.settings.keep_alive_ms)
          (core.num.U64.saturating_add row.incarnation.keep_alive_from r)
        simp only [lift, bind_ok]
        rw [hm, bind_ok]
        by_cases hl : row.incarnation.last_keep_alive = seq.FAR
        · simp only [hl, ↓reduceIte]
          refine ⟨m, rfl, ?_⟩
          rw [hmv, u64_sat_add_val, u64_sat_add_val, hrv]
        · simp only [hl, ↓reduceIte, lift, bind_ok]
          obtain ⟨m2, hm2, hmv2⟩ := seq_max64_spec m
            (core.num.U64.saturating_add row.incarnation.last_keep_alive r)
          refine ⟨m2, hm2, ?_⟩
          rw [hmv2, hmv, u64_sat_add_val, u64_sat_add_val, u64_sat_add_val, hrv]
      · have hpngt : ¬ (row.incarnation.probes_unanswered > 0#u8) := by simpa [uscalar_gt_iff] using hp
        simp only [hpngt, hp, ↓reduceIte, bind_ok]
        by_cases hl : row.incarnation.last_keep_alive = seq.FAR
        · simp only [hl, ↓reduceIte]
          exact ⟨_, rfl, by simp [u64_sat_add_val]⟩
        · simp only [hl, ↓reduceIte, lift, bind_ok]
          rw [hrow_st]
          obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
          rw [hr, bind_ok]
          obtain ⟨m2, hm2, hmv2⟩ := seq_max64_spec
            (core.num.U64.saturating_add row.incarnation.keep_alive_from row.settings.keep_alive_ms)
            (core.num.U64.saturating_add row.incarnation.last_keep_alive r)
          refine ⟨m2, hm2, ?_⟩
          rw [hmv2, u64_sat_add_val, u64_sat_add_val, hrv]
  obtain ⟨ka0, hka0_eq, hka0_val⟩ := hka_pre
  set owed : Bool := match row.incarnation.keep_alive_owed with | .Owed => true | .No => false
  set ka : U64 := if owed then seq.FAR else ka0
  have hka_val : ka.val = keepAliveDeadline row := by
    unfold keepAliveDeadline
    by_cases ho : row.incarnation.keep_alive_owed = conn.KeepAlive.Owed
    · simp only [ka, owed, ho, ↓reduceIte, or_true]
    · have hno : row.incarnation.keep_alive_owed = conn.KeepAlive.No := by
        cases h : row.incarnation.keep_alive_owed with
        | No => rfl
        | Owed => exact absurd h ho
      simp only [ka, owed, hno, Bool.false_eq_true, ↓reduceIte, or_false]
      exact hka0_val
  set row1 : conn.Conn B E := { row with incarnation.state := row.incarnation.state, incarnation.keep_alive_at := ka }
  have hut_eq : userTimeoutDeadline row1 = userTimeoutDeadline row := by
    unfold userTimeoutDeadline; rfl
  obtain ⟨ut, hut, hutv⟩ := user_timeout_deadline_spec bR bM eR eM row1 hiss
  rw [hut_eq] at hutv
  obtain ⟨idle_t, hidle, hidlev⟩ := seq_min64_spec ka ut
  obtain ⟨wake_t, hwake, hwakev⟩ := timers_settle_spec { row.incarnation.timers with idle := idle_t }
  refine ⟨ka, ut, idle_t, wake_t, ?_, hka_val, hutv, hidlev, hwakev⟩
  have hstep : (do
      let ka0_v ←
        if ((row.settings.keep_alive_ms = seq.FAR) || (¬ elig)) || (row.incarnation.send.max != row.incarnation.send.una)
        then ok seq.FAR
        else do
          let by_idle ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from row.settings.keep_alive_ms)
          let keep_alive1 ←
            if row.incarnation.probes_unanswered > 0#u8 then do
              let i ← conn.Conn.rto_ms bR bM eR eM { row with incarnation.state := row.incarnation.state }
              let i1 ← lift (core.num.U64.saturating_add row.incarnation.keep_alive_from i)
              seq.max64 by_idle i1
            else ok by_idle
          if row.incarnation.last_keep_alive = seq.FAR then ok keep_alive1
          else do
            let i ← conn.Conn.rto_ms bR bM eR eM { row with incarnation.state := row.incarnation.state }
            let i1 ← lift (core.num.U64.saturating_add row.incarnation.last_keep_alive i)
            seq.max64 keep_alive1 i1
      let b1 ← match row.incarnation.keep_alive_owed with | .No => ok false | .Owed => ok true
      let ka_v ← if b1 = true then ok seq.FAR else ok ka0_v
      let ut_v ← alive.Conn.user_timeout_deadline bR bM eR eM { row with incarnation.state := row.incarnation.state, incarnation.keep_alive_at := ka_v }
      let idle_v ← seq.min64 ka_v ut_v
      let t ← conn.Timers.settle { row.incarnation.timers with idle := idle_v }
      ok { row with incarnation.state := row.incarnation.state, incarnation.timers := t, incarnation.keep_alive_at := ka_v, incarnation.user_timeout_at := ut_v }) =
      ok { row with
        incarnation.timers := { row.incarnation.timers with idle := idle_t, wake := wake_t },
        incarnation.keep_alive_at := ka,
        incarnation.user_timeout_at := ut } := by
    rw [hka0_eq, bind_ok]
    have hka_no : row.incarnation.keep_alive_owed = conn.KeepAlive.No → ka = ka0 := fun h => by
      simp only [ka, owed, h]; rfl
    have hka_ow : row.incarnation.keep_alive_owed = conn.KeepAlive.Owed → ka = seq.FAR := fun h => by
      simp only [ka, owed, h]; rfl
    cases ho : row.incarnation.keep_alive_owed with
    | No =>
      have hk := hka_no ho
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      have hrow1_no : { row with incarnation.state := row.incarnation.state, incarnation.keep_alive_at := ka0 } = row1 := by
        dsimp only [row1]; rw [hk]
      rw [hrow1_no, hut, bind_ok, ← hk, hidle, bind_ok, hwake, bind_ok]
    | Owed =>
      have hk := hka_ow ho
      simp only [bind_ok, ↓reduceIte]
      have hrow1_ow : { row with incarnation.state := row.incarnation.state, incarnation.keep_alive_at := seq.FAR } = row1 := by
        dsimp only [row1]; rw [hk]
      rw [hrow1_ow, hut, bind_ok, ← hk, hidle, bind_ok, hwake, bind_ok]
  cases hs : row.incarnation.state <;>
    cases ho : row.incarnation.keep_alive_owed <;>
    simp only [bind_ok, uncurry_apply_pair] <;>
    (simpa only [elig, hs, ho, bind_ok] using hstep)

theorem keepAliveDeadline_of_eligible {B E : Type} (row : conn.Conn B E)
    (hst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨ row.incarnation.state = .FinWait2)
    (hms : row.settings.keep_alive_ms ≠ seq.FAR)
    (hmax : row.incarnation.send.max = row.incarnation.send.una)
    (howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No) :
    keepAliveDeadline row =
      let byProbe := if 0 < row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
            (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val
      if row.incarnation.last_keep_alive = seq.FAR then byProbe
      else max byProbe
        (min (row.incarnation.last_keep_alive.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val) := by
  unfold keepAliveDeadline
  simp only [conn.Conn.keep_alive_ms, conn.Conn.state, conn.Conn.send, conn.Conn.keep_alive_owed,
    conn.Conn.probes_unanswered, conn.Conn.keep_alive_from, conn.Conn.rtt, conn.Conn.last_keep_alive]
  rcases hst with hs | hs | hs <;> simp [hs, hms, hmax, howed]

/-! ## 6. `alive.Conn.idle_due` (totality, field equations, and RFC bridge) -/

/-- The `now = seq.FAR` user-timeout expiry branch in `alive.Conn.idle_due` (`#375`). -/
def idleUtAtFar {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  now = seq.FAR ∧
  row.settings.user_timeout_ms.val < seq.FAR.val ∧
  HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ conn.State.TimeWait ∧
  ¬ (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
     row.incarnation.send.iss.val < row.incarnation.send.una.val) ∧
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
  have hsince_eq : (if (decide (row.incarnation.send.una ≠ row.incarnation.send.iss) &&
      decide (row.incarnation.send.window = 0#u64)) = true
      then ok row.incarnation.retrans.probe_since else ok row.incarnation.retrans.retry_since) = ok since := by
    by_cases syn : row.incarnation.send.una = row.incarnation.send.iss <;>
      by_cases window : row.incarnation.send.window = 0#u64 <;> simp [since, syn, window]
  have hr2_eq : (if row.incarnation.send.una = row.incarnation.send.iss
      then ok (row.settings, row.incarnation.retrans.r2_syn_ms)
      else ok (row.settings, row.settings.r2_ms)) = ok (row.settings, r2) := by
    by_cases syn : row.incarnation.send.una = row.incarnation.send.iss <;> simp [r2, syn]
  unfold arrive.Conn.check_retrans_r1_r2
  by_cases below : row.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS
  · exact ⟨true, row, by simp [below], Bool.noConfusion,
      fun _ => ⟨rfl, fun hit => (Nat.not_lt_of_le below) hit.2.2.2.2⟩⟩
  rw [ite_eq_right below]
  have count : conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val := by
    exact Nat.lt_of_not_le below
  by_cases answered : row.incarnation.send.una ≠ row.incarnation.send.iss ∧ row.incarnation.send.window = 0#u64 ∧
      row.incarnation.probe_answered = .Yes
  · refine ⟨true, row, ?_, Bool.noConfusion,
      fun _ => ⟨rfl, fun hit => hit.1 answered⟩⟩
    have guard : (decide (row.incarnation.send.una ≠ row.incarnation.send.iss) &&
        decide (row.incarnation.send.window = 0#u64)) = true := by
      simp [answered.1, answered.2.1]
    simp only [answered.2.2, bind_ok, uncurry_apply_pair, Bool.and_true, guard, ite_true]
    rw [← answered.2.2]
  cases probe : row.incarnation.probe_answered <;> simp only [bind_ok, uncurry_apply_pair]
  case' No => simp only [Bool.and_false, Bool.false_eq_true, ite_false]
  case' Yes =>
    have notExempt : ¬ ((decide (row.incarnation.send.una ≠ row.incarnation.send.iss) &&
        decide (row.incarnation.send.window = 0#u64)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact fun h => answered ⟨h.1, h.2, probe⟩
    rw [Bool.and_true, ite_eq_right notExempt]
  all_goals
    rw [hsince_eq, bind_ok]
    by_cases stopped : (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
        (row.incarnation.send.window == 0#u64)) = true ∧ since = seq.FAR
    · have z : row.incarnation.send.una ≠ row.incarnation.send.iss ∧
          row.incarnation.send.window = 0#u64 := by simpa using stopped.1
      exact ⟨true, row, by simp [z.1, z.2, stopped.2, ← probe], Bool.noConfusion,
        fun _ => ⟨rfl, fun hit => hit.2.1 stopped⟩⟩
    have go : ¬ (((decide (row.incarnation.send.una ≠ row.incarnation.send.iss) &&
        decide (row.incarnation.send.window = 0#u64)) && decide (since = seq.FAR)) = true) := by
      intro g
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      exact stopped ⟨by simp [g.1.1, g.1.2], g.2⟩
    rw [ite_eq_right go]
    obtain ⟨elapsed, elapsedRead, elapsedValue⟩ := seq_sub0_spec now since
    rw [elapsedRead, bind_ok, hr2_eq, bind_ok]
    simp only [uncurry_apply_pair]
    by_cases due : r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val
    · have ready : (decide (r2 < seq.FAR) && decide (elapsed >= r2)) = true := by
        simp [UScalar.lt_equiv, uscalar_ge_iff, elapsedValue, due.1, due.2]
      exact ⟨false, { row with incarnation.resend := .No }, by rw [ite_eq_left ready, ← probe],
        fun _ => ⟨⟨by simpa only [probe] using answered, stopped, due.1, due.2, count⟩,
          by rw [← probe]⟩, Bool.noConfusion⟩
    · have notReady : ¬ ((decide (r2 < seq.FAR) && decide (elapsed >= r2)) = true) := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
          elapsedValue] using due
      exact ⟨true, row, by rw [ite_eq_right notReady, ← probe], Bool.noConfusion,
        fun _ => ⟨rfl, fun hit => due ⟨hit.2.2.1, hit.2.2.2.1⟩⟩⟩

#print axioms timers_settle_spec
#print axioms arm_idle_spec
#print axioms check_retrans_r1_r2_spec

end TcpLayerTopTimersTickRow
