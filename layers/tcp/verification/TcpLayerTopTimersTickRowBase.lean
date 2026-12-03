import TcpLayerTopInv
import TcpLayerScoreboard
import TcpLayerTopCloseSpec

/-! # Phase 4 row-level timer helpers, part 1 (`TcpLayerTopTimersTickRowBase`)

Exact specifications of the row-level subroutines called by `output.Conn.tick` and
`output.Conn.plan_row` (`TcpLayerTopTimersTickRow` gathers all parts):
* `seq.reached`, `seq.min64`, `seq.max64`, `seq.sub0`, `conn.Conn.rto_ms`
* `conn.Timers.settle`, `conn.Conn.refresh_cold_mask` (with `COLD_DEFERRED` bit preserved)
* `ring.Ring.clear`, `assemble.Runs.clear`
* `arrive.Conn.close_row` (closing transition, flight cleared, empty reopen state)
* `conn.Conn.time_wait_due` (exact iff with `twAnchor + 2 * mslMs ≤ now`, incl. `FAR` corner)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow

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

private theorem cold_mask_shl_preserved (btx brx : Bool) (m : U8) :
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

theorem refresh_cold_mask_eval {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ i2 : U8,
      (UScalar.cast_fromBool .U8 (coldRx c)) <<< 1#i32 = ok i2 ∧
      conn.Conn.refresh_cold_mask bR bM eR eM c =
        ok { c with incarnation.cold_mask := ((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) |||
          (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) } ∧
      ((((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) |||
        (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))).val &&&
        conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ((((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) |||
        (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))) &&&
        ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
        c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED) := by
  unfold conn.Conn.refresh_cold_mask
  have hstep {α β : Type} {m : Result α} {a : α} {f : α → Result β} (hm : m = ok a) :
      Std.bind m f = f a := by rw [hm, bind_ok]
  rw [hstep (a := (c.incarnation.congestion.recovery, match c.incarnation.congestion.recovery with | .Fast => true | _ => false))
    (by cases c.incarnation.congestion.recovery <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false))
    (by cases c.incarnation.congestion.recovery <;> rfl)]
  rw [hstep (a := (c.settings.hop_limit, c.settings.hop_limit.isSome)) (by cases c.settings.hop_limit <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.incarnation.ecn.enabled, match c.incarnation.ecn.enabled with | .On => true | .Off => false))
    (by cases c.incarnation.ecn.enabled <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.incarnation.agreed.ecn, match c.incarnation.agreed.ecn with | .On => true | .Off => false))
    (by cases c.incarnation.agreed.ecn <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.incarnation.state, match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false))
    (by cases c.incarnation.state <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .On => true | .Off => false))
    (by cases c.incarnation.agreed.stamps <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.settings.algorithm, match c.settings.algorithm with | .Reno => true | .Cubic => false))
    (by cases c.settings.algorithm <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (match c.incarnation.agreed.ecn with | .On => true | .Off => false))
    (by cases c.incarnation.agreed.ecn <;> rfl)]
  rw [hstep (a := (match c.settings.algorithm with | .Reno => true | .Cubic => false))
    (by cases c.settings.algorithm <;> rfl)]
  have htx_eq :
      (((((((((((((((c.settings.tos != 0#u8) || c.settings.hop_limit.isSome) ||
        (match c.incarnation.ecn.enabled with | .On => true | .Off => false)) ||
        (match c.incarnation.agreed.ecn with | .On => true | .Off => false)) ||
        c.incarnation.ecn.timer_hold) || c.incarnation.ecn.ece_owed) || c.incarnation.ecn.cwr_owed) ||
        c.incarnation.send_cold.urgent_active) || (c.incarnation.send_cold.prev_loss_end != 0#u64)) ||
        (match c.incarnation.congestion.recovery with | .Fast => true | _ => false)) ||
        (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false)) ||
        (decide (¬ (match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false) = true) &&
          decide (c.incarnation.send.window = 0#u64))) ||
        decide (c.early.len > 0#usize)) ||
        (match c.incarnation.agreed.stamps with | .On => true | .Off => false)) ||
        decide (¬ (match c.settings.algorithm with | .Reno => true | .Cubic => false) = true)) = coldTx c := by
    have hst_not :
        decide (¬ (match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false) = true) =
        (match c.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) := by
      cases c.incarnation.state <;> rfl
    have halg_not :
        decide (¬ (match c.settings.algorithm with | .Reno => true | .Cubic => false) = true) =
        (match c.settings.algorithm with | .Reno => false | .Cubic => true) := by
      cases c.settings.algorithm <;> rfl
    have hwin_eq : decide (c.incarnation.send.window = 0#u64) = (c.incarnation.send.window == 0#u64) := by
      cases c.incarnation.send.window; simp [BEq.beq]; exact ⟨fun h => congrArg UScalar.bv h, fun h => by rw [h]; rfl⟩
    have hearly_eq : decide (c.early.len > 0#usize) = decide (0 < c.early.len.val) := by
      show decide ((0#usize).val < c.early.len.val) = decide (0 < c.early.len.val); rfl
    rw [hst_not, halg_not, hwin_eq, hearly_eq]
    unfold coldTx
    cases c.incarnation.agreed.stamps <;> cases c.incarnation.congestion.recovery <;>
      simp [Bool.or_assoc]
    congr 8
  have hrx_eq :
      (((((((((c.incarnation.send_cold.urgent_active || (c.incarnation.send_cold.prev_loss_end != 0#u64)) ||
        (match c.incarnation.congestion.recovery with | .Fast => true | _ => false)) ||
        decide (c.sacked.len > 0#usize)) || c.reopen.from_tw) || c.incarnation.retrans.r1_advised) ||
        c.incarnation.ecn.timer_hold) ||
        (match c.incarnation.agreed.ecn with | .On => true | .Off => false)) ||
        decide (¬ (match c.settings.algorithm with | .Reno => true | .Cubic => false) = true)) ||
        c.incarnation.recv_cold.urgent_signaled) = coldRx c := by
    have halg_not :
        decide (¬ (match c.settings.algorithm with | .Reno => true | .Cubic => false) = true) =
        (match c.settings.algorithm with | .Reno => false | .Cubic => true) := by
      cases c.settings.algorithm <;> rfl
    have hsack_eq : decide (c.sacked.len > 0#usize) = decide (0 < c.sacked.len.val) := by
      show decide ((0#usize).val < c.sacked.len.val) = decide (0 < c.sacked.len.val); rfl
    rw [halg_not, hsack_eq]; rfl
  obtain ⟨i2, hi2, hdef, hkept⟩ := cold_mask_shl_preserved (coldTx c) (coldRx c) c.incarnation.cold_mask
  simp only [htx_eq, hrx_eq, lift, bind_ok, hi2]
  exact ⟨i2, rfl, rfl, hdef, hkept⟩

/-- Refreshing the fast path flags retains the deferred and initial-window bits. -/
theorem refresh_cold_mask_stored_bits {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM row = ok { row with incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (mask.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
  obtain ⟨_, _, run, deferred, kept⟩ := refresh_cold_mask_eval bR bM eR eM row
  have iw :
      ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&& conn.COLD_IW.val =
        conn.COLD_IW.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED
    decide
  refine ⟨_, run, deferred, ?_⟩
  have same := congrArg (fun value : U8 => value.val &&& conn.COLD_IW.val) kept
  simpa only [UScalar.val_and, Nat.and_assoc, iw] using same

#print axioms refresh_cold_mask_stored_bits

/-- A cold-mask refresh keeps the `COLD_LIMITED` bit. -/
theorem refresh_cold_mask_lim_of {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U8)
    (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with incarnation.cold_mask := m }) :
    (m.val &&& conn.COLD_LIMITED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  obtain ⟨i2, _, run, _, kept⟩ := refresh_cold_mask_eval bR bM eR eM c
  rw [run] at h
  have same := congrArg conn.Conn.cold_mask (ok_inj h)
  have km : (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
      (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) :=
    (congrArg (· &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) same).symm.trans kept
  have kv := congrArg UScalar.val km
  rw [UScalar.val_and, UScalar.val_and] at kv
  have sixteen : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_LIMITED.val = conn.COLD_LIMITED.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
  rw [← sixteen, ← Nat.and_assoc, ← Nat.and_assoc, kv]

/-- A cold-mask refresh keeps the `COLD_IW` bit. -/
theorem refresh_cold_mask_iw_of {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U8)
    (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with incarnation.cold_mask := m }) :
    (m.val &&& conn.COLD_IW.val) = (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
  obtain ⟨i2, _, run, _, kept⟩ := refresh_cold_mask_eval bR bM eR eM c
  rw [run] at h
  have same := congrArg conn.Conn.cold_mask (ok_inj h)
  have km : (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
      (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) :=
    (congrArg (· &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) same).symm.trans kept
  have kv := congrArg UScalar.val km
  rw [UScalar.val_and, UScalar.val_and] at kv
  have eight : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_IW.val = conn.COLD_IW.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
  rw [← eight, ← Nat.and_assoc, ← Nat.and_assoc, kv]

theorem refresh_cold_mask_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM row = ok { row with incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, run, deferred, _⟩ := refresh_cold_mask_stored_bits bR bM eR eM row
  exact ⟨mask, run, deferred⟩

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
    ∃ rs, conn.ReopenState.NONE = rs ∧ rs.prev_max = seq.CYCLE ∧ rs.from_tw = false := by
  unfold conn.ReopenState.NONE
  exact ⟨_, rfl, rfl, rfl⟩

theorem close_row_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ rs row', conn.ReopenState.NONE = rs ∧
      arrive.Conn.close_row bR bM eR eM row = ok row' ∧
      row' = { row with
        incarnation.state := conn.State.Closed,
        owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
        incarnation.ack_owed := false,
        changed := true,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
        incarnation.timers := conn.Timers.NONE,
        incarnation.send := { row.incarnation.send with fin := conn.Fin.None },
        incarnation.retrans.first_handoff := .None,
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.tw_at_far := false,
        flight := TcpLayerTopCloseSpec.clearedFlight row.flight,
        reopen := rs } ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      rs.prev_max = seq.CYCLE ∧
      rs.from_tw = false ∧
      row'.incarnation.timers.wake = seq.FAR := by
  obtain ⟨rs, hrs_eq, htw, hftw⟩ := reopenState_none_total
  have hcm_zero : ((row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&&
      conn.COLD_DEFERRED.val) = 0 := by
    have hval : (row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW)).val =
        (row.incarnation.cold_mask.bv &&& ~~~ (conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)).toNat := rfl
    have hbv : (row.incarnation.cold_mask.bv &&& ~~~ (conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&&
        conn.COLD_DEFERRED.bv = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp
      intro _ _ h _
      exact h
    rw [hval]
    have hnat := congrArg BitVec.toNat hbv
    simpa [BitVec.toNat_and] using hnat
  refine ⟨rs, { row with
        incarnation.state := conn.State.Closed,
        owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
        incarnation.ack_owed := false,
        changed := true,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
        incarnation.timers := conn.Timers.NONE,
        incarnation.send := { row.incarnation.send with fin := conn.Fin.None },
        incarnation.retrans.first_handoff := .None,
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.tw_at_far := false,
        flight := TcpLayerTopCloseSpec.clearedFlight row.flight,
        reopen := rs }, hrs_eq, ?_, rfl, hcm_zero, htw, hftw, by simp [conn.Timers.NONE]⟩
  unfold arrive.Conn.close_row
  simp only [hrs_eq, TcpLayerTopCloseSpec.flight_clear_spec, lift, bind_ok]
  cases hr : row.reset <;> simp only [bind_ok] <;> rfl

/-! ## 4. `conn.Conn.time_wait_due` -/

export TcpLayerTier1 (time_wait_due_spec)

theorem time_wait_due_iff_rfc {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (a : Agreed) (p : List Event)
    (htw : row.incarnation.state = .TimeWait →
      row.incarnation.timers.time_wait.val = min (twAnchor a p + 2 * mslMs) seq.FAR.val ∧
      row.incarnation.tw_at_far = decide (twAnchor a p + 2 * mslMs = seq.FAR.val)) :
    ∃ b, conn.Conn.time_wait_due bR bM eR eM row now = ok b ∧
      (b = true ↔ row.incarnation.state = .TimeWait ∧ twAnchor a p + 2 * mslMs ≤ now.val) := by
  obtain ⟨b, hb, hiff⟩ := time_wait_due_spec bR bM eR eM row now
  refine ⟨b, hb, hiff.trans ?_⟩
  constructor
  · rintro ⟨hst, hcond⟩
    obtain ⟨ht, hfar⟩ := htw hst
    refine ⟨hst, ?_⟩
    rcases hcond with ⟨hle, hlt⟩ | ⟨rfl, htf⟩
    · omega
    · have : twAnchor a p + 2 * mslMs = seq.FAR.val := by
        rw [hfar] at htf; exact of_decide_eq_true htf
      omega
  · rintro ⟨hst, hle⟩
    obtain ⟨ht, hfar⟩ := htw hst
    refine ⟨hst, ?_⟩
    have hnow : now.val ≤ seq.FAR.val := u64_val_le_far now
    by_cases hlt : twAnchor a p + 2 * mslMs < seq.FAR.val
    · left; omega
    · right
      have heq : twAnchor a p + 2 * mslMs = seq.FAR.val := by omega
      have hne : now.val = seq.FAR.val := by omega
      exact ⟨UScalar.eq_of_val_eq hne, by rw [hfar]; simp [heq]⟩

#print axioms timers_settle_spec
#print axioms refresh_cold_mask_spec
#print axioms close_row_spec
#print axioms time_wait_due_iff_rfc

end TcpLayerTopTimersTickRow
