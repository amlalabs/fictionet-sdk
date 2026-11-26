import TcpLayerTopInv
import TcpLayerTier1
import TcpLayerScoreboard
import TcpLayerTopTimersUserTimeout
import TcpLayerTopTimersCloseRfc
import TcpLayerTopTimersAuxRfc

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersUserTimeout (userTimeoutExpiredAt_eq_true_of
  userTimeoutExpiredAt_eq_false_of_none_timeout
  userTimeoutExpiredAt_eq_false_of_none_outstanding
  userTimeoutExpiredAt_eq_false_of_probes_answered
  userTimeoutExpiredAt_eq_false_of_lt)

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

theorem seq_reached_eq (a now : U64) :
    seq.reached a now = ok (decide (a.val ≤ now.val ∧ a.val < seq.FAR.val)) := by
  unfold seq.reached
  by_cases h1 : a.val ≤ now.val <;> by_cases h2 : a.val < seq.FAR.val <;>
    simp [h1, h2, UScalar.le_equiv, UScalar.lt_equiv]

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
    ∃ r, conn.Conn.rto_ms bR bM eR eM row = ok r ∧ r.val = min row.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms fictionet_core.rtt.Tcp.impl.rto
  simp only [lift, bind_ok]
  have hcast_far : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]
    have hlt : seq.FAR.val < 2 ^ UScalarTy.U128.numBits := by
      rw [seq_FAR_nat]; decide
    exact Nat.mod_eq_of_lt hlt
  by_cases hgt : row.rtt.rto > UScalar.cast .U128 seq.FAR
  · have hgtv : seq.FAR.val < row.rtt.rto.val := by
      have : (UScalar.cast .U128 seq.FAR).val < row.rtt.rto.val := by
        simpa [uscalar_gt_iff] using hgt
      omega
    exact ⟨seq.FAR, by simp [hgt], by omega⟩
  · have hlev : row.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ (UScalar.cast .U128 seq.FAR).val < row.rtt.rto.val := by
        simpa [uscalar_gt_iff] using hgt
      omega
    refine ⟨UScalar.cast .U64 row.rtt.rto, by simp [hgt], ?_⟩
    rw [UScalar.cast_val_eq]
    have hlt264 : row.rtt.rto.val < 2 ^ UScalarTy.U64.numBits := by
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
      ((((UScalar.cast_fromBool .U8 btx ||| i2) ||| (m &&& (conn.COLD_DEFERRED ||| conn.COLD_IW))).val) &&&
        conn.COLD_DEFERRED.val) = (m.val &&& conn.COLD_DEFERRED.val) ∧
      (((UScalar.cast_fromBool .U8 btx ||| i2) ||| (m &&& (conn.COLD_DEFERRED ||| conn.COLD_IW))) &&&
        (conn.COLD_DEFERRED ||| conn.COLD_IW)) = m &&& (conn.COLD_DEFERRED ||| conn.COLD_IW) := by
  obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 brx) 1#i32
      (UScalar.size .U8) (by decide) (by decide) rfl)
  set i0 := UScalar.cast_fromBool .U8 btx
  set i5 : U8 := (i0 ||| i2) ||| (m &&& (conn.COLD_DEFERRED ||| conn.COLD_IW))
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
  have lowBits : ∀ n < 4, n &&& 4 = 0 ∧ n &&& 12 = 0 := by decide
  obtain ⟨deferred, kept⟩ := lowBits _ hi3_lt
  rw [UScalar.val_or] at deferred kept
  have hiw : conn.COLD_IW.val = 8 := by unfold conn.COLD_IW; decide
  have hkept : ((4 ||| 8) &&& 4 : Nat) = 4 := by decide
  refine ⟨i2, hi2, ?_, UScalar.eq_of_val_eq ?_⟩
  · change i5.val &&& conn.COLD_DEFERRED.val = m.val &&& conn.COLD_DEFERRED.val
    unfold i5
    simp only [UScalar.val_or, UScalar.val_and, hdef, hiw]
    rw [Nat.and_or_distrib_right, deferred, Nat.zero_or, Nat.and_assoc, hkept]
  · change (i5 &&& (conn.COLD_DEFERRED ||| conn.COLD_IW)).val =
      (m &&& (conn.COLD_DEFERRED ||| conn.COLD_IW)).val
    unfold i5
    simp only [UScalar.val_or, UScalar.val_and, hdef, hiw]
    change ((i0.val ||| i2.val) ||| (m.val &&& 12)) &&& 12 = m.val &&& 12
    rw [Nat.and_or_distrib_right, kept, Nat.zero_or, Nat.and_assoc, Nat.and_self]

theorem refresh_cold_mask_eval {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ i2 : U8,
      (UScalar.cast_fromBool .U8 (coldRx c)) <<< 1#i32 = ok i2 ∧
      conn.Conn.refresh_cold_mask bR bM eR eM c =
        ok { c with cold_mask := ((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) ||| (c.cold_mask &&& (conn.COLD_DEFERRED ||| conn.COLD_IW)) } ∧
      ((((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) ||| (c.cold_mask &&& (conn.COLD_DEFERRED ||| conn.COLD_IW))).val &&&
        conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ((((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) ||| (c.cold_mask &&& (conn.COLD_DEFERRED ||| conn.COLD_IW))) &&&
        (conn.COLD_DEFERRED ||| conn.COLD_IW)) = c.cold_mask &&& (conn.COLD_DEFERRED ||| conn.COLD_IW) := by
  unfold conn.Conn.refresh_cold_mask
  have hstep {α β : Type} {m : Result α} {a : α} {f : α → Result β} (hm : m = ok a) :
      Std.bind m f = f a := by rw [hm, bind_ok]
  rw [hstep (a := (c.congestion.recovery, match c.congestion.recovery with | .Fast => true | _ => false))
    (by cases c.congestion.recovery <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (match c.congestion.recovery with | .Timeout => true | _ => false))
    (by cases c.congestion.recovery <;> rfl)]
  rw [hstep (a := (c.hop_limit, c.hop_limit.isSome)) (by cases c.hop_limit <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.ecn.enabled, match c.ecn.enabled with | .On => true | .Off => false))
    (by cases c.ecn.enabled <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.agreed.ecn, match c.agreed.ecn with | .On => true | .Off => false))
    (by cases c.agreed.ecn <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.state, match c.state with | .Closed | .Listen | .SynSent => true | _ => false))
    (by cases c.state <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.agreed.stamps, match c.agreed.stamps with | .On => true | .Off => false))
    (by cases c.agreed.stamps <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.cc.algorithm, match c.cc.algorithm with | .Reno => true | .Cubic => false))
    (by cases c.cc.algorithm <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (match c.agreed.ecn with | .On => true | .Off => false))
    (by cases c.agreed.ecn <;> rfl)]
  rw [hstep (a := (match c.cc.algorithm with | .Reno => true | .Cubic => false))
    (by cases c.cc.algorithm <;> rfl)]
  have htx_eq :
      (((((((((((((((c.tos != 0#u8) || c.hop_limit.isSome) ||
        (match c.ecn.enabled with | .On => true | .Off => false)) ||
        (match c.agreed.ecn with | .On => true | .Off => false)) ||
        c.ecn.timer_hold) || c.ecn.ece_owed) || c.ecn.cwr_owed) ||
        c.send_cold.urgent_active) || (c.send_cold.prev_loss_end != 0#u64)) ||
        (match c.congestion.recovery with | .Fast => true | _ => false)) ||
        (match c.congestion.recovery with | .Timeout => true | _ => false)) ||
        (decide (¬ (match c.state with | .Closed | .Listen | .SynSent => true | _ => false) = true) &&
          decide (c.send.window = 0#u64))) ||
        decide (c.recv.early.len > 0#usize)) ||
        (match c.agreed.stamps with | .On => true | .Off => false)) ||
        decide (¬ (match c.cc.algorithm with | .Reno => true | .Cubic => false) = true)) = coldTx c := by
    have hst_not :
        decide (¬ (match c.state with | .Closed | .Listen | .SynSent => true | _ => false) = true) =
        (match c.state with | .Closed | .Listen | .SynSent => false | _ => true) := by
      cases c.state <;> rfl
    have halg_not :
        decide (¬ (match c.cc.algorithm with | .Reno => true | .Cubic => false) = true) =
        (match c.cc.algorithm with | .Reno => false | .Cubic => true) := by
      cases c.cc.algorithm <;> rfl
    have hwin_eq : decide (c.send.window = 0#u64) = (c.send.window == 0#u64) := by
      cases c.send.window; simp [BEq.beq]; exact ⟨fun h => congrArg UScalar.bv h, fun h => by rw [h]; rfl⟩
    have hearly_eq : decide (c.recv.early.len > 0#usize) = decide (0 < c.recv.early.len.val) := by
      show decide ((0#usize).val < c.recv.early.len.val) = decide (0 < c.recv.early.len.val); rfl
    rw [hst_not, halg_not, hwin_eq, hearly_eq]
    unfold coldTx
    cases c.agreed.stamps <;> cases c.congestion.recovery <;>
      simp [Bool.or_assoc]
    congr 8
  have hrx_eq :
      (((((((((c.send_cold.urgent_active || (c.send_cold.prev_loss_end != 0#u64)) ||
        (match c.congestion.recovery with | .Fast => true | _ => false)) ||
        decide (c.sacked.len > 0#usize)) || c.reopen.from_tw) || c.retrans.r1_advised) ||
        c.ecn.timer_hold) ||
        (match c.agreed.ecn with | .On => true | .Off => false)) ||
        decide (¬ (match c.cc.algorithm with | .Reno => true | .Cubic => false) = true)) ||
        c.recv_cold.urgent_signaled) = coldRx c := by
    have halg_not :
        decide (¬ (match c.cc.algorithm with | .Reno => true | .Cubic => false) = true) =
        (match c.cc.algorithm with | .Reno => false | .Cubic => true) := by
      cases c.cc.algorithm <;> rfl
    have hsack_eq : decide (c.sacked.len > 0#usize) = decide (0 < c.sacked.len.val) := by
      show decide ((0#usize).val < c.sacked.len.val) = decide (0 < c.sacked.len.val); rfl
    rw [halg_not, hsack_eq]; rfl
  obtain ⟨i2, hi2, hdef, hkept⟩ := cold_mask_shl_preserved (coldTx c) (coldRx c) c.cold_mask
  simp only [htx_eq, hrx_eq, lift, bind_ok, hi2]
  exact ⟨i2, rfl, rfl, hdef, hkept⟩

/-- Refreshing the fast path flags retains the two independent stored bits. -/
theorem refresh_cold_mask_stored_bits {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM row = ok { row with cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val) := by
  obtain ⟨_, _, run, deferred, kept⟩ := refresh_cold_mask_eval bR bM eR eM row
  have iw : (conn.COLD_DEFERRED ||| conn.COLD_IW).val &&& conn.COLD_IW.val = conn.COLD_IW.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW
    decide
  refine ⟨_, run, deferred, ?_⟩
  have same := congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) kept
  simpa only [UScalar.val_and, Nat.and_assoc, iw] using same

#print axioms refresh_cold_mask_stored_bits

theorem refresh_cold_mask_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM row = ok { row with cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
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
    assemble.Runs.clear eR eM r = ok { r with len := 0#usize } ∧
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize } lo hi :=
  ⟨rfl, TcpLayerSackInv.runs_clear_inv lw r { r with len := 0#usize } lo hi rfl⟩

/-! ## 3. `conn.TimeWaitSaved.NONE`, `conn.ReopenState.NONE`, and `arrive.Conn.close_row` -/

theorem timeWaitSaved_none_total :
    ∃ tws, conn.TimeWaitSaved.NONE = ok tws := by
  unfold conn.TimeWaitSaved.NONE
  have hc : ∃ c, congestion.Congestion.new conn.DEFAULT_MSS_V4 = ok c := by
    unfold congestion.Congestion.new congestion.initial_window congestion.LARGEST_WINDOW
    have hdm : conn.DEFAULT_MSS_V4 = 536#u64 := by unfold conn.DEFAULT_MSS_V4; rfl
    rw [hdm]
    have h1 : ¬ ((536#u64 : U64) > 2190#u64) := by decide
    have h2 : ¬ ((536#u64 : U64) > 1095#u64) := by decide
    simp only [h1, h2, ↓reduceIte]
    obtain ⟨iw, hiw, -⟩ := ok_of_spec (UScalar.mul_spec (x := 4#u64) (y := 536#u64)
      (by simp only [UScalar.max, UScalarTy.numBits]; decide))
    obtain ⟨lw, hlw, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec 65535#u64 14#i32
      (UScalar.size .U64) (by decide) (by decide) rfl)
    rw [hiw, bind_ok, hlw, bind_ok]
    exact ⟨_, rfl⟩
  have ht : ∃ t, fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT = ok t := by
    unfold fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT
    simp only [lift, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨t, ht⟩ := ht
  rw [hc, bind_ok, ht, bind_ok]
  exact ⟨_, rfl⟩

theorem reopenState_none_total :
    ∃ rs, conn.ReopenState.NONE = ok rs ∧ rs.tw_at_far = false ∧ rs.from_tw = false := by
  obtain ⟨tws, htws⟩ := timeWaitSaved_none_total
  unfold conn.ReopenState.NONE
  rw [htws, bind_ok]
  exact ⟨_, rfl, rfl, rfl⟩

theorem close_row_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ rs row', conn.ReopenState.NONE = ok rs ∧
      arrive.Conn.close_row bR bM eR eM row = ok row' ∧
      row' = { row with
        state := conn.State.Closed,
        owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
        ack_owed := false,
        changed := true,
        keep_alive_owed := conn.KeepAlive.No,
        cold_mask := row.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
        timers := conn.Timers.NONE,
        send := { row.send with fin := conn.Fin.None },
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        reopen := rs } ∧
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      rs.tw_at_far = false ∧
      rs.from_tw = false ∧
      row'.timers.wake = seq.FAR := by
  obtain ⟨rs, hrs_eq, htw, hftw⟩ := reopenState_none_total
  have hcm_zero : ((row.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&&
      conn.COLD_DEFERRED.val) = 0 := by
    have hval : (row.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW)).val =
        (row.cold_mask.bv &&& ~~~ (conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)).toNat := rfl
    have hbv : (row.cold_mask.bv &&& ~~~ (conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&&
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
        state := conn.State.Closed,
        owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
        ack_owed := false,
        changed := true,
        keep_alive_owed := conn.KeepAlive.No,
        cold_mask := row.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
        timers := conn.Timers.NONE,
        send := { row.send with fin := conn.Fin.None },
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        reopen := rs }, hrs_eq, ?_, rfl, hcm_zero, htw, hftw, by simp [conn.Timers.NONE]⟩
  unfold arrive.Conn.close_row
  rw [hrs_eq, bind_ok]
  simp only [lift, bind_ok]
  cases hr : row.reset <;> simp only [bind_ok] <;> rfl

/-! ## 4. `conn.Conn.time_wait_due` -/

theorem time_wait_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    ∃ b, conn.Conn.time_wait_due bR bM eR eM row now = ok b ∧
      (b = true ↔ row.state = conn.State.TimeWait ∧
        ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
         (now = seq.FAR ∧ row.reopen.tw_at_far = true))) := by
  unfold conn.Conn.time_wait_due
  cases hs : row.state with
  | TimeWait =>
    simp only [bind_ok, ↓reduceIte, seq_reached_eq]
    by_cases h1 : row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val
    · refine ⟨true, by simp [h1], by simp [h1]⟩
    · refine ⟨(now = seq.FAR) && row.reopen.tw_at_far, by simp [h1], ?_⟩
      simp [h1]
  | Closed | Listen | SynSent | SynReceived | Established
  | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    exact ⟨false, by simp, by simp⟩

theorem time_wait_due_iff_rfc {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (a : Agreed) (p : List Event)
    (htw : row.state = .TimeWait →
      row.timers.time_wait.val = min (twAnchor a p + 2 * mslMs) seq.FAR.val ∧
      row.reopen.tw_at_far = decide (twAnchor a p + 2 * mslMs = seq.FAR.val)) :
    ∃ b, conn.Conn.time_wait_due bR bM eR eM row now = ok b ∧
      (b = true ↔ row.state = .TimeWait ∧ twAnchor a p + 2 * mslMs ≤ now.val) := by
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

/-! ## 5. `alive.Conn.user_timeout_deadline`, `arm_idle`, `keep_alive_due` -/

theorem user_timeout_deadline_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) :
    ∃ ut, alive.Conn.user_timeout_deadline bR bM eR eM row = ok ut ∧
      ut.val = userTimeoutDeadline row := by
  unfold alive.Conn.user_timeout_deadline userTimeoutDeadline
  by_cases hms : row.user_timeout_ms = seq.FAR
  · exact ⟨seq.FAR, by simp [hms], by simp [hms]⟩
  · simp only [hms, ↓reduceIte, false_or]
    have hactive : HasFourTuple row.state →
        ∃ ut,
          (if false = true then ok seq.FAR
           else do
             let b1 ← match row.probe_answered with | .No => ok false | .Yes => ok true
             if ((decide (row.send.window = 0#u64) && b1) && decide (row.send.una > row.send.iss)) = true
             then ok seq.FAR
             else if row.send.max > row.send.una
             then ok (core.num.U64.saturating_add row.outstanding_since row.user_timeout_ms)
             else if (decide (row.keep_alive_ms != seq.FAR) && decide (row.probes_unanswered >= 2#u8)) = true
             then do
               let by_idle ← lift (core.num.U64.saturating_add row.last_heard row.user_timeout_ms)
               let i ← conn.Conn.rto_ms bR bM eR eM row
               let by_rto ← lift (core.num.U64.saturating_add row.keep_alive_from i)
               seq.max64 by_idle by_rto
             else ok seq.FAR) = ok ut ∧
          ut.val =
            (if row.send.window = 0#u64 ∧
                (match row.probe_answered with | .Yes => true | .No => false) = true ∧
                (row.send.una == row.send.iss) = false
             then seq.FAR.val
             else if row.send.una.val < row.send.max.val
             then min (row.outstanding_since.val + row.user_timeout_ms.val) seq.FAR.val
             else if row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val
             then max (min (row.last_heard.val + row.user_timeout_ms.val) seq.FAR.val)
                      (min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
             else seq.FAR.val) := by
      intro hft
      have hissv : row.send.iss.val ≤ row.send.una.val := hiss hft
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgt_iff : (row.send.una > row.send.iss) ↔ (row.send.una == row.send.iss) = false := by
        constructor
        · intro hgt
          have : row.send.iss.val < row.send.una.val := by simpa [uscalar_gt_iff] using hgt
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro heq; rw [heq] at this; omega
        · intro hne
          simp only [beq_eq_false_iff_ne, ne_eq] at hne
          have hnev : row.send.una.val ≠ row.send.iss.val := fun h => hne (UScalar.eq_of_val_eq h)
          have hlt : row.send.iss.val < row.send.una.val := by omega
          simpa [uscalar_gt_iff] using hlt
      have hcont : ∀ pa : Bool, pa = (match row.probe_answered with | .Yes => true | .No => false) →
          ∃ ut,
            (if ((decide (row.send.window = 0#u64) && pa) && decide (row.send.una > row.send.iss)) = true
             then ok seq.FAR
             else if row.send.max > row.send.una
             then ok (core.num.U64.saturating_add row.outstanding_since row.user_timeout_ms)
             else if (decide (row.keep_alive_ms != seq.FAR) && decide (row.probes_unanswered >= 2#u8)) = true
             then do
               let by_idle ← lift (core.num.U64.saturating_add row.last_heard row.user_timeout_ms)
               let i ← conn.Conn.rto_ms bR bM eR eM row
               let by_rto ← lift (core.num.U64.saturating_add row.keep_alive_from i)
               seq.max64 by_idle by_rto
             else ok seq.FAR) = ok ut ∧
            ut.val =
              (if row.send.window = 0#u64 ∧ pa = true ∧ (row.send.una == row.send.iss) = false
               then seq.FAR.val
               else if row.send.una.val < row.send.max.val
               then min (row.outstanding_since.val + row.user_timeout_ms.val) seq.FAR.val
               else if row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val
               then max (min (row.last_heard.val + row.user_timeout_ms.val) seq.FAR.val)
                        (min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
               else seq.FAR.val) := by
        intro pa hpa
        by_cases hzw : row.send.window = 0#u64 ∧ pa = true ∧ (row.send.una == row.send.iss) = false
        · have hgt : row.send.una > row.send.iss := hgt_iff.mpr hzw.2.2
          have hcond : ((decide (row.send.window = 0#u64) && pa) && decide (row.send.una > row.send.iss)) = true := by
            simp [hzw.1, hzw.2.1, hgt]
          exact ⟨seq.FAR, by simp only [hcond, ↓reduceIte],
            by simp only [hzw.1, hzw.2.1, hzw.2.2, and_self, ↓reduceIte]⟩
        · have hcond : ¬ (((decide (row.send.window = 0#u64) && pa) && decide (row.send.una > row.send.iss)) = true) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, hgt_iff]
            rintro ⟨⟨h1, h2⟩, h3⟩; exact hzw ⟨h1, h2, h3⟩
          simp only [hcond, hzw, ↓reduceIte]
          by_cases hmax : row.send.una.val < row.send.max.val
          · have hgt : row.send.max > row.send.una := by simpa [uscalar_gt_iff] using hmax
            refine ⟨core.num.U64.saturating_add row.outstanding_since row.user_timeout_ms,
              by simp only [hgt, Bool.false_eq_true, ↓reduceIte],
              by simp only [hmax, ↓reduceIte, u64_sat_add_val]⟩
          · have hngt : ¬ (row.send.max > row.send.una) := by simpa [uscalar_gt_iff] using hmax
            simp only [hngt, hmax, ↓reduceIte]
            by_cases hka : row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val
            · have hka_b : (decide (row.keep_alive_ms != seq.FAR) && decide (row.probes_unanswered >= 2#u8)) = true := by
                simp [hka.1, uscalar_ge_iff, hka.2]
              simp only [hka_b, hka.1, hka.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, lift, bind_ok]
              obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
              rw [hr, bind_ok]
              obtain ⟨m, hm, hmv⟩ := seq_max64_spec
                (core.num.U64.saturating_add row.last_heard row.user_timeout_ms)
                (core.num.U64.saturating_add row.keep_alive_from r)
              refine ⟨m, hm, ?_⟩
              rw [hmv, u64_sat_add_val, u64_sat_add_val, hrv]
            · have hka_b : ¬ ((decide (row.keep_alive_ms != seq.FAR) && decide (row.probes_unanswered >= 2#u8)) = true) := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, uscalar_ge_iff]
                exact hka
              exact ⟨seq.FAR, by simp only [hka_b, Bool.false_eq_true, ↓reduceIte],
                by simp only [hka, ↓reduceIte]⟩
      cases hpa : row.probe_answered with
      | No => simp only [bind_ok]; simpa only [Bool.false_eq_true] using hcont false (by simp [hpa])
      | Yes => simp only [bind_ok]; simpa only [eq_self] using hcont true (by simp [hpa])
    cases hs : row.state with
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
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) :
    ∃ ka ut idle_t wake_t : U64,
      alive.Conn.arm_idle bR bM eR eM row = ok
        { row with
          timers := { row.timers with idle := idle_t, wake := wake_t },
          keep_alive_at := ka,
          user_timeout_at := ut } ∧
      ka.val = keepAliveDeadline row ∧
      ut.val = userTimeoutDeadline row ∧
      idle_t.val = min ka.val ut.val ∧
      wake_t.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min row.timers.persist.val idle_t.val))) := by
  unfold alive.Conn.arm_idle
  -- Step 1: reduce the state match directly via `cases` after factoring the continuation.
  set elig : Bool := match row.state with
    | .Established | .CloseWait | .FinWait2 => true
    | _ => false
  have hrow_st : { row with state := row.state } = row := rfl
  have hka_pre : ∃ ka0 : U64,
      (if ((row.keep_alive_ms = seq.FAR) || (¬ elig)) || (row.send.max != row.send.una)
       then ok seq.FAR
       else do
         let by_idle ← lift (core.num.U64.saturating_add row.keep_alive_from row.keep_alive_ms)
         if row.probes_unanswered > 0#u8 then
           let i ← conn.Conn.rto_ms bR bM eR eM { row with state := row.state }
           let i1 ← lift (core.num.U64.saturating_add row.keep_alive_from i)
           seq.max64 by_idle i1
         else ok by_idle) = ok ka0 ∧
      ka0.val =
        (if row.keep_alive_ms = seq.FAR ∨ elig = false ∨ row.send.max ≠ row.send.una
         then seq.FAR.val
         else
           let byIdle := min (row.keep_alive_from.val + row.keep_alive_ms.val) seq.FAR.val
           if 0 < row.probes_unanswered.val then
             max byIdle (min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
           else byIdle) := by
    by_cases hskip : row.keep_alive_ms = seq.FAR ∨ elig = false ∨ row.send.max ≠ row.send.una
    · have hcond : (((decide (row.keep_alive_ms = seq.FAR) || decide (¬ elig = true)) ||
          (row.send.max != row.send.una)) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        rcases hskip with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (by simp [h2]))
        · exact Or.inr h3
      refine ⟨seq.FAR, by simp only [hcond, ↓reduceIte], by simp only [hskip, ↓reduceIte]⟩
    · have hcond : ¬ ((((decide (row.keep_alive_ms = seq.FAR) || decide (¬ elig = true)) ||
          (row.send.max != row.send.una)) = true)) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        rintro ((h1 | h2) | h3)
        · exact hskip (Or.inl h1)
        · exact hskip (Or.inr (Or.inl (by cases elig <;> simp_all)))
        · exact hskip (Or.inr (Or.inr h3))
      simp only [hcond, hskip, ↓reduceIte, lift, bind_ok]
      by_cases hp : 0 < row.probes_unanswered.val
      · have hpgt : row.probes_unanswered > 0#u8 := by simpa [uscalar_gt_iff] using hp
        simp only [hpgt, hp, ↓reduceIte]
        rw [hrow_st]
        obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
        rw [hr, bind_ok]
        obtain ⟨m, hm, hmv⟩ := seq_max64_spec
          (core.num.U64.saturating_add row.keep_alive_from row.keep_alive_ms)
          (core.num.U64.saturating_add row.keep_alive_from r)
        refine ⟨m, hm, ?_⟩
        rw [hmv, u64_sat_add_val, u64_sat_add_val, hrv]
      · have hpngt : ¬ (row.probes_unanswered > 0#u8) := by simpa [uscalar_gt_iff] using hp
        refine ⟨core.num.U64.saturating_add row.keep_alive_from row.keep_alive_ms,
          by simp [hpngt], by simp [hp, u64_sat_add_val]⟩
  obtain ⟨ka0, hka0_eq, hka0_val⟩ := hka_pre
  set owed : Bool := match row.keep_alive_owed with | .Owed => true | .No => false
  set ka : U64 := if owed then seq.FAR else ka0
  have hka_val : ka.val = keepAliveDeadline row := by
    unfold keepAliveDeadline
    by_cases ho : row.keep_alive_owed = conn.KeepAlive.Owed
    · simp only [ka, owed, ho, ↓reduceIte, or_true]
    · have hno : row.keep_alive_owed = conn.KeepAlive.No := by
        cases h : row.keep_alive_owed with
        | No => rfl
        | Owed => exact absurd h ho
      simp only [ka, owed, hno, Bool.false_eq_true, ↓reduceIte, or_false]
      exact hka0_val
  set row1 : conn.Conn B E := { row with state := row.state, keep_alive_at := ka }
  have hut_eq : userTimeoutDeadline row1 = userTimeoutDeadline row := by
    unfold userTimeoutDeadline; rfl
  obtain ⟨ut, hut, hutv⟩ := user_timeout_deadline_spec bR bM eR eM row1 hiss
  rw [hut_eq] at hutv
  obtain ⟨idle_t, hidle, hidlev⟩ := seq_min64_spec ka ut
  obtain ⟨wake_t, hwake, hwakev⟩ := timers_settle_spec { row.timers with idle := idle_t }
  refine ⟨ka, ut, idle_t, wake_t, ?_, hka_val, hutv, hidlev, hwakev⟩
  have hstep : (do
      let ka0_v ←
        if ((row.keep_alive_ms = seq.FAR) || (¬ elig)) || (row.send.max != row.send.una)
        then ok seq.FAR
        else do
          let by_idle ← lift (core.num.U64.saturating_add row.keep_alive_from row.keep_alive_ms)
          if row.probes_unanswered > 0#u8 then
            let i ← conn.Conn.rto_ms bR bM eR eM { row with state := row.state }
            let i1 ← lift (core.num.U64.saturating_add row.keep_alive_from i)
            seq.max64 by_idle i1
          else ok by_idle
      let b1 ← match row.keep_alive_owed with | .No => ok false | .Owed => ok true
      let ka_v ← if b1 = true then ok seq.FAR else ok ka0_v
      let ut_v ← alive.Conn.user_timeout_deadline bR bM eR eM { row with state := row.state, keep_alive_at := ka_v }
      let idle_v ← seq.min64 ka_v ut_v
      let t ← conn.Timers.settle { row.timers with idle := idle_v }
      ok { row with state := row.state, timers := t, keep_alive_at := ka_v, user_timeout_at := ut_v }) =
      ok { row with
        timers := { row.timers with idle := idle_t, wake := wake_t },
        keep_alive_at := ka,
        user_timeout_at := ut } := by
    rw [hka0_eq, bind_ok]
    have hka_no : row.keep_alive_owed = conn.KeepAlive.No → ka = ka0 := fun h => by
      simp only [ka, owed, h]; rfl
    have hka_ow : row.keep_alive_owed = conn.KeepAlive.Owed → ka = seq.FAR := fun h => by
      simp only [ka, owed, h]; rfl
    cases ho : row.keep_alive_owed with
    | No =>
      have hk := hka_no ho
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      have hrow1_no : { row with state := row.state, keep_alive_owed := conn.KeepAlive.No, keep_alive_at := ka0 } = row1 := by
        dsimp only [row1]; rw [← ho, hk]
      rw [hrow1_no, hut, bind_ok, ← hk, hidle, bind_ok, hwake, bind_ok]
    | Owed =>
      have hk := hka_ow ho
      simp only [bind_ok, ↓reduceIte]
      have hrow1_ow : { row with state := row.state, keep_alive_owed := conn.KeepAlive.Owed, keep_alive_at := seq.FAR } = row1 := by
        dsimp only [row1]; rw [← ho, hk]
      rw [hrow1_ow, hut, bind_ok, ← hk, hidle, bind_ok, hwake, bind_ok]
  cases hs : row.state <;> simp only [bind_ok] <;>
    (have hstep' := hstep; simp only [elig, hs] at hstep'; exact hstep')

private theorem userTimeoutDeadline_of_hasFourTuple {B E : Type} (row : conn.Conn B E)
    (hft : HasFourTuple row.state) (hntw : row.state ≠ conn.State.TimeWait) :
    userTimeoutDeadline row =
      if row.user_timeout_ms = seq.FAR then seq.FAR.val
      else if row.send.window = 0#u64 ∧
          (match row.probe_answered with | .Yes => true | .No => false) = true ∧
          (row.send.una == row.send.iss) = false
      then seq.FAR.val
      else if row.send.una.val < row.send.max.val
      then min (row.outstanding_since.val + row.user_timeout_ms.val) seq.FAR.val
      else if row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val
      then max (min (row.last_heard.val + row.user_timeout_ms.val) seq.FAR.val)
               (min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
  unfold userTimeoutDeadline
  cases hs : row.state with
  | Closed | Listen => simp [hs, HasFourTuple] at hft
  | TimeWait => exact absurd hs hntw
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [Bool.false_eq_true, or_false]; rfl

private theorem keepAliveDeadline_of_eligible {B E : Type} (row : conn.Conn B E)
    (hst : row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2)
    (hms : row.keep_alive_ms ≠ seq.FAR)
    (hmax : row.send.max = row.send.una)
    (howed : row.keep_alive_owed = conn.KeepAlive.No) :
    keepAliveDeadline row =
      if 0 < row.probes_unanswered.val then
        max (min (row.keep_alive_from.val + row.keep_alive_ms.val) seq.FAR.val)
            (min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else min (row.keep_alive_from.val + row.keep_alive_ms.val) seq.FAR.val := by
  unfold keepAliveDeadline
  rcases hst with hs | hs | hs <;> simp [hs, hms, hmax, howed]

/-- After `arm_idle` on an `idle = .On` row satisfying `slot_wf` bounds, any armed
`timers.idle ≠ FAR` satisfies `IdleEligibleOrUserTimeoutActive` and lies strictly
above some timestamp `t_arm ≤ row.now`. -/
theorem arm_idle_notBefore {B E : Type} (row row' : conn.Conn B E)
    (ka ut idle_t wake_t : U64)
    (hrow' : row' = { row with
      timers := { row.timers with idle := idle_t, wake := wake_t },
      keep_alive_at := ka,
      user_timeout_at := ut })
    (hidle_on : row.idle = conn.Idle.On)
    (hka_val : ka.val = keepAliveDeadline row)
    (hut_val : ut.val = userTimeoutDeadline row)
    (hidle_val : idle_t.val = min ka.val ut.val)
    (hka_ms : row.keep_alive_ms = seq.FAR ∨ (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : row.user_timeout_ms = seq.FAR ∨ (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hft_bounds : HasFourTuple row.state →
      row.send.iss.val ≤ row.send.una.val ∧
      row.keep_alive_from.val ≤ row.now.val ∧
      row.outstanding_since.val ≤ row.now.val ∧
      row.last_heard.val ≤ row.now.val ∧
      1000 ≤ row.rtt.rto.val) :
    (row'.user_timeout_at ≠ seq.FAR →
      row'.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row'.state ∧
      (row'.send.una.val < row'.send.max.val ∨
        (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))) ∧
    (row'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive row' ∧
      ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.timers.idle.val) := by
  subst hrow'
  have hut_valid : ut ≠ seq.FAR →
      row.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row.state ∧
      row.state ≠ conn.State.TimeWait ∧
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧ row.send.una ≠ row.send.iss) ∧
      (row.send.una.val < row.send.max.val ∨
        (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val)) := by
    intro hne
    have hlt : ut.val < seq.FAR.val := by
      have hle := u64_val_le_far ut
      have hnv : ut.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    rw [hut_val] at hlt
    by_cases hms : row.user_timeout_ms = seq.FAR
    · unfold userTimeoutDeadline at hlt; simp [hms] at hlt
    have hft : HasFourTuple row.state := by
      unfold userTimeoutDeadline at hlt
      cases hs : row.state <;> simp [hs, HasFourTuple] at hlt ⊢
    have hntw : row.state ≠ conn.State.TimeWait := by
      intro h; unfold userTimeoutDeadline at hlt; simp [h] at hlt
    rw [userTimeoutDeadline_of_hasFourTuple row hft hntw] at hlt
    simp only [hms, ↓reduceIte] at hlt
    have hnz : ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧ row.send.una ≠ row.send.iss) := by
      rintro ⟨hw, hp, hsyn⟩
      have hsyn_f : (row.send.una == row.send.iss) = false := by
        simp [beq_eq_false_iff_ne, hsyn]
      simp [hw, hp, hsyn_f] at hlt
    by_cases hcond : row.send.window = 0#u64 ∧
        (match row.probe_answered with | .Yes => true | .No => false) = true ∧
        (row.send.una == row.send.iss) = false
    · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte] at hlt; omega
    simp only [hcond, ↓reduceIte] at hlt
    refine ⟨hms, hft, hntw, hnz, ?_⟩
    by_cases hmax : row.send.una.val < row.send.max.val
    · exact Or.inl hmax
    · simp only [hmax, ↓reduceIte] at hlt
      by_cases hka2 : row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val
      · exact Or.inr hka2
      · simp only [hka2, ↓reduceIte] at hlt; omega
  refine ⟨fun h => let ⟨h1, h2, _, _, h4⟩ := hut_valid h; ⟨h1, h2, h4⟩, ?_⟩
  intro hidle_ne
  have hidle_lt : idle_t.val < seq.FAR.val := by
    have hle := u64_val_le_far idle_t
    have hnv : idle_t.val ≠ seq.FAR.val := fun h => hidle_ne (UScalar.eq_of_val_eq h)
    omega
  rw [hidle_val] at hidle_lt
  have hka_or_ut : ka.val < seq.FAR.val ∨ ut.val < seq.FAR.val := by omega
  -- Helper: if `ka.val < FAR`, then keep-alive is eligible and `keep_alive_from < ka.val`.
  have hka_info : ka.val < seq.FAR.val →
      ka ≠ seq.FAR ∧ row.keep_alive_ms ≠ seq.FAR ∧ row.keep_alive_owed = conn.KeepAlive.No ∧
      (row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2) ∧
      row.send.max = row.send.una ∧ row.keep_alive_from.val ≤ row.now.val ∧
      row.keep_alive_from.val < ka.val := by
    intro hlt
    have hne : ka ≠ seq.FAR := fun h => by rw [h] at hlt; omega
    have hlt' := hlt
    rw [hka_val] at hlt'
    by_cases hms : row.keep_alive_ms = seq.FAR
    · unfold keepAliveDeadline at hlt'; simp [hms] at hlt'
    have hst : row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2 := by
      unfold keepAliveDeadline at hlt'
      cases hs : row.state <;> simp [hs] at hlt' ⊢
    have hft : HasFourTuple row.state := by
      rcases hst with h | h | h <;> rw [h] <;> trivial
    have hmax : row.send.max = row.send.una := by
      by_contra hneq; unfold keepAliveDeadline at hlt'; simp [hneq] at hlt'
    have howed : row.keep_alive_owed = conn.KeepAlive.No := by
      unfold keepAliveDeadline at hlt'
      cases ho : row.keep_alive_owed <;> simp [ho] at hlt' ⊢
    have hms_pos : 1 ≤ row.keep_alive_ms.val := by
      rcases hka_ms with h | ⟨h1, _⟩
      · exact absurd h hms
      · exact h1
    have hka_eq := keepAliveDeadline_of_eligible row hst hms hmax howed
    rw [hka_eq] at hlt'
    have hpos_ka : row.keep_alive_from.val < ka.val := by
      rw [hka_val, hka_eq]
      by_cases hp : 0 < row.probes_unanswered.val
      · simp only [hp, ↓reduceIte] at hlt' ⊢; omega
      · simp only [hp, ↓reduceIte] at hlt' ⊢; omega
    exact ⟨hne, hms, howed, hst, hmax, (hft_bounds hft).2.1, hpos_ka⟩
  have hut_info : ut.val < seq.FAR.val →
      ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < ut.val := by
    intro hlt
    have hne : ut ≠ seq.FAR := fun h => by rw [h] at hlt; omega
    obtain ⟨hms, hft, hntw, _, hdisj⟩ := hut_valid hne
    have hms_pos : 1 ≤ row.user_timeout_ms.val := by
      rcases hut_ms with h | ⟨h1, _⟩
      · exact absurd h hms
      · exact h1
    obtain ⟨_, hka_le, hout_le, hlh_le, _⟩ := hft_bounds hft
    have hlt' := hlt
    rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw] at hlt'
    simp only [hms, ↓reduceIte] at hlt'
    by_cases hcond : row.send.window = 0#u64 ∧
        (match row.probe_answered with | .Yes => true | .No => false) = true ∧
        (row.send.una == row.send.iss) = false
    · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte] at hlt'; omega
    simp only [hcond, ↓reduceIte] at hlt'
    by_cases hmax : row.send.una.val < row.send.max.val
    · simp only [hmax, ↓reduceIte] at hlt'
      refine ⟨row.outstanding_since.val, hout_le, ?_⟩
      rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw]
      simp only [hms, hcond, hmax, ↓reduceIte]
      omega
    · simp only [hmax, ↓reduceIte] at hlt'
      have hka2 : row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val := by
        rcases hdisj with h | h
        · exact absurd h hmax
        · exact h
      simp only [hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hlt'
      refine ⟨row.last_heard.val, hlh_le, ?_⟩
      rw [hut_val, userTimeoutDeadline_of_hasFourTuple row hft hntw]
      simp only [hms, hcond, hmax, hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      omega
  constructor
  · refine ⟨hidle_on, ?_⟩
    rcases hka_or_ut with hka_lt | hut_lt
    · obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hka_info hka_lt
      exact Or.inl ⟨h1, h2, h3, h4, h5⟩
    · have hne : ut ≠ seq.FAR := fun h => by rw [h] at hut_lt; omega
      obtain ⟨h1, h2, _, h3, h4⟩ := hut_valid hne
      exact Or.inr ⟨hne, h1, h2, h3, h4⟩
  · dsimp only
    by_cases hle : ka.val ≤ ut.val
    · have hidle_eq : idle_t.val = ka.val := by rw [hidle_val, Nat.min_eq_left hle]
      have hka_lt : ka.val < seq.FAR.val := by rwa [Nat.min_eq_left hle] at hidle_lt
      obtain ⟨_, _, _, _, _, h1, h2⟩ := hka_info hka_lt
      exact ⟨row.keep_alive_from.val, h1, by rw [hidle_eq]; exact h2⟩
    · have hle' : ut.val ≤ ka.val := Nat.le_of_not_le hle
      have hidle_eq : idle_t.val = ut.val := by rw [hidle_val, Nat.min_eq_right hle']
      have hut_lt : ut.val < seq.FAR.val := by rwa [Nat.min_eq_right hle'] at hidle_lt
      obtain ⟨t_arm, h1, h2⟩ := hut_info hut_lt
      exact ⟨t_arm, h1, by rw [hidle_eq]; exact h2⟩

theorem keep_alive_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    let eligible : Bool := match row.state with
      | .Established | .CloseWait | .FinWait2 => true
      | _ => false
    alive.Conn.keep_alive_due bR bM eR eM row now =
      ok (if eligible && (row.send.max = row.send.una)
          then { row with keep_alive_owed := conn.KeepAlive.Owed }
          else { row with keep_alive_from := now }) := by
  dsimp only
  unfold alive.Conn.keep_alive_due
  cases hs : row.state <;> by_cases h : row.send.max = row.send.una <;> simp [hs, h]

/-! ## 6. `alive.Conn.idle_due` (totality, field equations, and RFC bridge) -/

/-- The `now = seq.FAR` user-timeout expiry branch in `alive.Conn.idle_due` (`#375`). -/
def idleUtAtFar {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  now = seq.FAR ∧
  row.user_timeout_ms.val < seq.FAR.val ∧
  HasFourTuple row.state ∧ row.state ≠ conn.State.TimeWait ∧
  ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧
     row.send.iss.val < row.send.una.val) ∧
  row.send.una.val < row.send.max.val ∧
  row.user_timeout_ms.val ≤ now.val - row.outstanding_since.val

/-- Exact specification of `alive.Conn.idle_due` when `NotBeforeInv.idle_deadlines_exact`
holds on `row` (making the dead `window = 0 ∧ probe_answered = Yes ∧ una > iss` branch
unreachable). -/
theorem idle_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (hidle_exact :
      row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row)) :
    ∃ closed row',
      alive.Conn.idle_due bR bM eR eM row now = ok (closed, row') ∧
      (closed = true →
        ((row.idle = conn.Idle.On ∧
          row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val ∧
          row.user_timeout_at.val = userTimeoutDeadline row ∧
          row.user_timeout_ms ≠ seq.FAR ∧
          HasFourTuple row.state ∧
          row.state ≠ conn.State.TimeWait ∧
          ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧
             row.send.una ≠ row.send.iss)) ∨
         idleUtAtFar row now) ∧
        (∃ rs, conn.ReopenState.NONE = ok rs ∧
          row' = { row with
            state := conn.State.Closed,
            owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
            ack_owed := false,
            changed := true,
            keep_alive_owed := conn.KeepAlive.No,
            cold_mask := row.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
            timers := conn.Timers.NONE,
            send := { row.send with
              buffer := { row.send.buffer with start := 0#usize, len := 0#usize },
              fin := conn.Fin.None },
            recv := { row.recv with
              buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
              early := { row.recv.early with len := 0#usize } },
            sacked := { row.sacked with len := 0#usize },
            reports := { row.reports with
              close := if row.send.una.val < row.send.max.val
                then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
              pending := true },
            keep_alive_at := seq.FAR,
            user_timeout_at := seq.FAR,
            reopen := rs })) ∧
      (closed = false →
        (¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
         ¬ idleUtAtFar row now) ∧
        ((¬ (row.timers.idle.val ≤ now.val ∧ row.timers.idle.val < seq.FAR.val) ∧ row' = row) ∨
         (row.idle = conn.Idle.On ∧
          ∃ row1 ka ut idle_t wake_t,
            (row1 = row ∨
             (row.keep_alive_at.val ≤ now.val ∧ row.keep_alive_at.val < seq.FAR.val ∧
              ((row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2) ∧
                row.send.max = row.send.una ∧
                row1 = { row with keep_alive_owed := conn.KeepAlive.Owed } ∨
               row1 = { row with keep_alive_from := now }))) ∧
            row' = { row1 with
              timers := { row1.timers with idle := idle_t, wake := wake_t },
              keep_alive_at := ka,
              user_timeout_at := ut } ∧
            ka.val = keepAliveDeadline row1 ∧
            ut.val = userTimeoutDeadline row1 ∧
            idle_t.val = min ka.val ut.val ∧
            wake_t.val = min row1.timers.retransmit.val
              (min row1.timers.ack.val (min row1.timers.time_wait.val
                (min row1.timers.persist.val idle_t.val)))))) := by
  unfold alive.Conn.idle_due
  set pa : Bool := match row.probe_answered with | .No => false | .Yes => true
  set inact : Bool := match row.state with | .Closed | .Listen | .TimeWait => true | _ => false
  have hbind_ok : ∀ {α β : Type _} (m : Result α) (v : α) (f : α → Result β),
      m = ok v → (do let x ← m; f x) = f v := fun _ _ _ hm => by rw [hm, bind_ok]
  rw [hbind_ok _ pa _ (by cases h : row.probe_answered <;> simp [pa, h])]
  rw [hbind_ok _ (row.state, inact) _ (by cases h : row.state <;> simp [inact, h])]
  simp only [uncurry_apply_pair]
  obtain ⟨el, hel, helv⟩ := seq_sub0_spec now row.outstanding_since
  rw [hel, bind_ok, seq_reached_eq, bind_ok, seq_reached_eq, bind_ok]
  have hrow_st : { row with state := row.state } = row := rfl
  have hb_iff : pa = true ↔ row.probe_answered = conn.Answered.Yes := by
    cases h : row.probe_answered <;> simp [pa, h]
  have hb1_iff : ¬ (inact = true) ↔ HasFourTuple row.state ∧ row.state ≠ conn.State.TimeWait := by
    cases h : row.state <;> simp [inact, h, HasFourTuple]
  have hutFar_iff :
      ((((((decide (now = seq.FAR) && decide (row.user_timeout_ms < seq.FAR)) &&
          decide (¬ inact = true)) &&
          decide (¬ (((decide (row.send.window = 0#u64) && pa) &&
            decide (row.send.una > row.send.iss)) = true))) &&
          decide (row.send.max > row.send.una)) &&
          decide (el ≥ row.user_timeout_ms)) = true) ↔ idleUtAtFar row now := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, idleUtAtFar, UScalar.lt_equiv, uscalar_gt_iff,
      uscalar_ge_iff, helv, hb_iff, hb1_iff]
    tauto
  have hclose : ((row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row now) →
      ∃ closed row',
        (if ((decide (row.send.window = 0#u64) && pa) && decide (row.send.una > row.send.iss)) = true then (do
          let b4 ← seq.reached row.keep_alive_at now
          let self1 ← (if b4 then alive.Conn.keep_alive_due bR bM eR eM
              { row with state := row.state, outstanding_since := now } now
            else ok { row with state := row.state, outstanding_since := now })
          let self2 ← alive.Conn.arm_idle bR bM eR eM self1
          ok (false, self2))
        else (do
          let cr ← (if row.send.max > row.send.una then ok conn.CloseReport.UserTimeout
            else ok conn.CloseReport.Aborted)
          let r ← ring.Ring.clear bR bM row.send.buffer
          let r1 ← ring.Ring.clear bR bM row.recv.buffer
          let r2 ← assemble.Runs.clear eR eM row.recv.early
          let r3 ← assemble.Runs.clear eR eM row.sacked
          let self1 ← arrive.Conn.close_row bR bM eR eM
            { row with
              state := row.state
              send := { row.send with buffer := r }
              recv := { row.recv with buffer := r1, early := r2 }
              reports := { row.reports with close := cr, pending := true }
              sacked := r3 }
          ok (true, self1))) = ok (closed, row') ∧
        (closed = true →
          ((row.idle = conn.Idle.On ∧
            row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val ∧
            row.user_timeout_at.val = userTimeoutDeadline row ∧
            row.user_timeout_ms ≠ seq.FAR ∧
            HasFourTuple row.state ∧
            row.state ≠ conn.State.TimeWait ∧
            ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧
               row.send.una ≠ row.send.iss)) ∨
           idleUtAtFar row now) ∧
          (∃ rs, conn.ReopenState.NONE = ok rs ∧
            row' = { row with
              state := conn.State.Closed,
              owes := match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
              ack_owed := false,
              changed := true,
              keep_alive_owed := conn.KeepAlive.No,
              cold_mask := row.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
              timers := conn.Timers.NONE,
              send := { row.send with
                buffer := { row.send.buffer with start := 0#usize, len := 0#usize },
                fin := conn.Fin.None },
              recv := { row.recv with
                buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
                early := { row.recv.early with len := 0#usize } },
              sacked := { row.sacked with len := 0#usize },
              reports := { row.reports with
                close := if row.send.una.val < row.send.max.val
                  then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
                pending := true },
              keep_alive_at := seq.FAR,
              user_timeout_at := seq.FAR,
              reopen := rs })) ∧
        (closed = false → False) := by
    intro htrig
    have hpost_and_dead :
        ((row.idle = conn.Idle.On ∧
          row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val ∧
          row.user_timeout_at.val = userTimeoutDeadline row ∧
          row.user_timeout_ms ≠ seq.FAR ∧
          HasFourTuple row.state ∧
          row.state ≠ conn.State.TimeWait ∧
          ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧
             row.send.una ≠ row.send.iss)) ∨
         idleUtAtFar row now) ∧
        ¬ (((decide (row.send.window = 0#u64) && pa) && decide (row.send.una > row.send.iss)) = true) := by
      rcases htrig with hut_r | hfar
      · have hidle_on : row.idle = conn.Idle.On := by
          cases ho : row.idle with
          | On => rfl
          | Off =>
            obtain ⟨_, hut⟩ := hidle_exact.2.1 ho
            rw [hut] at hut_r; omega
        obtain ⟨_, hut_eq⟩ := hidle_exact.2.2 hidle_on
        have hut_lt : userTimeoutDeadline row < seq.FAR.val := by rw [← hut_eq]; exact hut_r.2
        have hms_ne : row.user_timeout_ms ≠ seq.FAR := by
          intro h; unfold userTimeoutDeadline at hut_lt; simp [h] at hut_lt
        have hft : HasFourTuple row.state := by
          unfold userTimeoutDeadline at hut_lt
          cases hs' : row.state <;> simp [hs', HasFourTuple] at hut_lt ⊢
        have hntw : row.state ≠ conn.State.TimeWait := by
          intro h; unfold userTimeoutDeadline at hut_lt; simp [h] at hut_lt
        have hnz : ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧
            row.send.una ≠ row.send.iss) := by
          rintro ⟨hw, hp, hsyn⟩
          rw [userTimeoutDeadline_of_hasFourTuple row hft hntw] at hut_lt
          have hsyn_f : (row.send.una == row.send.iss) = false := by
            simp [beq_eq_false_iff_ne, hsyn]
          simp [hms_ne, hw, hp, hsyn_f] at hut_lt
        refine ⟨Or.inl ⟨hidle_on, hut_r.1, hut_r.2, hut_eq, hms_ne, hft, hntw, hnz⟩, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, hb_iff, uscalar_gt_iff]
        rintro ⟨⟨hw, hp⟩, hlt⟩
        exact hnz ⟨hw, hp, fun heq => by rw [heq] at hlt; omega⟩
      · refine ⟨Or.inr hfar, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, hb_iff, uscalar_gt_iff]
        rintro ⟨⟨hw, hp⟩, hlt⟩
        exact hfar.2.2.2.2.1 ⟨hw, hp, hlt⟩
    obtain ⟨hpost, hdead⟩ := hpost_and_dead
    set cr : conn.CloseReport :=
      if row.send.una.val < row.send.max.val
      then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted
    have hcr_eq : (if row.send.max > row.send.una
        then ok conn.CloseReport.UserTimeout else ok conn.CloseReport.Aborted) = ok cr := by
      by_cases h : row.send.una.val < row.send.max.val
      · have hgt : row.send.max > row.send.una := by simpa [uscalar_gt_iff] using h
        simp [cr, h, hgt]
      · have hngt : ¬ (row.send.max > row.send.una) := by simpa [uscalar_gt_iff] using h
        simp [cr, h, hngt]
    set rowMid : conn.Conn B E :=
      { row with
        send := { row.send with buffer := { row.send.buffer with start := 0#usize, len := 0#usize } },
        recv := { row.recv with
          buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
          early := { row.recv.early with len := 0#usize } },
        reports := { row.reports with close := cr, pending := true },
        sacked := { row.sacked with len := 0#usize } }
    obtain ⟨rs, row', hrs_eq, hcl_eq, hrow'_eq, _, _, _, _⟩ := close_row_spec bR bM eR eM rowMid
    refine ⟨true, row', ?_, (fun _ => ⟨hpost, rs, hrs_eq, hrow'_eq⟩), (fun h => by cases h)⟩
    simp only [hdead, Bool.false_eq_true, ↓reduceIte, hcr_eq, bind_ok,
      ring.Ring.clear, assemble.Runs.clear]
    exact by change (do let self1 ← arrive.Conn.close_row bR bM eR eM rowMid; ok (true, self1)) = ok (true, row')
             rw [hcl_eq, bind_ok]
  by_cases hidle_r : row.timers.idle.val ≤ now.val ∧ row.timers.idle.val < seq.FAR.val
  · simp only [decide_eq_true hidle_r, ↓reduceIte]
    by_cases hut_any : (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
        idleUtAtFar row now
    · have hcond_t : (decide (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ||
          ((((((decide (now = seq.FAR) && decide (row.user_timeout_ms < seq.FAR)) &&
            decide (¬ inact = true)) &&
            decide (¬ (((decide (row.send.window = 0#u64) && pa) &&
              decide (row.send.una > row.send.iss)) = true))) &&
            decide (row.send.max > row.send.una)) &&
            decide (el ≥ row.user_timeout_ms)))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
      simp only [hcond_t, ↓reduceIte]
      obtain ⟨cl, r', h1, h2, h3⟩ := hclose hut_any
      exact ⟨cl, r', h1, h2, fun hf => False.elim (h3 hf)⟩
    · have hcond_f : ¬ ((decide (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ||
          ((((((decide (now = seq.FAR) && decide (row.user_timeout_ms < seq.FAR)) &&
            decide (¬ inact = true)) &&
            decide (¬ (((decide (row.send.window = 0#u64) && pa) &&
              decide (row.send.una > row.send.iss)) = true))) &&
            decide (row.send.max > row.send.una)) &&
            decide (el ≥ row.user_timeout_ms)))) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
      simp only [hcond_f, ↓reduceIte]
      have hidle_on : row.idle = conn.Idle.On := by
        cases ho : row.idle with
        | On => rfl
        | Off =>
          obtain ⟨hka, hut⟩ := hidle_exact.2.1 ho
          have := hidle_exact.1
          rw [hka, hut] at this
          omega
      have hut_nr : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) :=
        fun h => hut_any (Or.inl h)
      have hfar_nr : ¬ idleUtAtFar row now := fun h => hut_any (Or.inr h)
      rw [seq_reached_eq, bind_ok]
      by_cases hka_r : row.keep_alive_at.val ≤ now.val ∧ row.keep_alive_at.val < seq.FAR.val
      · simp only [decide_eq_true hka_r, ↓reduceIte, hrow_st, keep_alive_due_spec, bind_ok]
        set elig : Bool := match row.state with | .Established | .CloseWait | .FinWait2 => true | _ => false
        set row1 : conn.Conn B E :=
          if elig && (row.send.max = row.send.una)
          then { row with keep_alive_owed := conn.KeepAlive.Owed }
          else { row with keep_alive_from := now }
        have hiss1 : HasFourTuple row1.state → row1.send.iss.val ≤ row1.send.una.val := by
          dsimp only [row1]; split <;> exact hiss
        obtain ⟨ka, ut, idle_t, wake_t, harm, hka1, hut1, hidle1, hwake1⟩ :=
          arm_idle_spec bR bM eR eM row1 hiss1
        rw [harm, bind_ok]
        refine ⟨false, _, rfl, (fun h => by cases h),
          (fun _ => ⟨⟨hut_nr, hfar_nr⟩, Or.inr ⟨hidle_on, row1, ka, ut, idle_t, wake_t, ?_, rfl, hka1, hut1, hidle1, hwake1⟩⟩)⟩
        right
        refine ⟨hka_r.1, hka_r.2, ?_⟩
        by_cases hcond : elig = true ∧ row.send.max = row.send.una
        · left
          have hst : row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2 := by
            dsimp only [elig] at hcond
            cases hs' : row.state <;> simp [hs'] at hcond ⊢
          refine ⟨hst, hcond.2, ?_⟩
          simp [row1, hcond.1, hcond.2]
        · right
          have hcond_f' : (elig && decide (row.send.max = row.send.una)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases he : elig = true
            · right; exact fun h => hcond ⟨he, h⟩
            · left; exact Bool.eq_false_iff.mpr he
          simp [row1, hcond_f']
      · simp only [decide_eq_false hka_r, Bool.false_eq_true, ↓reduceIte, hrow_st, bind_ok]
        obtain ⟨ka, ut, idle_t, wake_t, harm, hka1, hut1, hidle1, hwake1⟩ :=
          arm_idle_spec bR bM eR eM row hiss
        rw [harm, bind_ok]
        exact ⟨false, _, rfl, (fun h => by cases h), (fun _ =>
          ⟨⟨hut_nr, hfar_nr⟩, Or.inr ⟨hidle_on, row, ka, ut, idle_t, wake_t, Or.inl rfl, rfl, hka1, hut1, hidle1, hwake1⟩⟩)⟩
  · simp only [decide_eq_false hidle_r, Bool.false_eq_true, ↓reduceIte]
    by_cases hut_any : (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
        idleUtAtFar row now
    · have hcond_t : (decide (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ||
          ((((((decide (now = seq.FAR) && decide (row.user_timeout_ms < seq.FAR)) &&
            decide (¬ inact = true)) &&
            decide (¬ (((decide (row.send.window = 0#u64) && pa) &&
              decide (row.send.una > row.send.iss)) = true))) &&
            decide (row.send.max > row.send.una)) &&
            decide (el ≥ row.user_timeout_ms)))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
      simp only [hcond_t, ↓reduceIte]
      obtain ⟨cl, r', h1, h2, h3⟩ := hclose hut_any
      exact ⟨cl, r', h1, h2, fun hf => False.elim (h3 hf)⟩
    · have hcond_f : ¬ ((decide (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ||
          ((((((decide (now = seq.FAR) && decide (row.user_timeout_ms < seq.FAR)) &&
            decide (¬ inact = true)) &&
            decide (¬ (((decide (row.send.window = 0#u64) && pa) &&
              decide (row.send.una > row.send.iss)) = true))) &&
            decide (row.send.max > row.send.una)) &&
            decide (el ≥ row.user_timeout_ms)))) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
      simp only [hcond_f, ↓reduceIte, hrow_st]
      exact ⟨false, row, rfl, (fun h => by cases h), (fun _ =>
        ⟨⟨fun h => hut_any (Or.inl h), fun h => hut_any (Or.inr h)⟩, Or.inl ⟨hidle_r, rfl⟩⟩)⟩

/-! ## 7. RFC helpers for `earliestOutstanding` and `idle_due` -/

private theorem mem_withPrefixAux_snd {acc l : List Event} {pe : List Event × Event}
    (h : pe ∈ withPrefixAux acc l) : pe.2 ∈ l := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux] at h
  | cons x xs ih =>
    simp only [withPrefixAux, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih h')

private theorem sndStep_iss_none (a : Agreed) (st : SndState) (pe : List Event × Event)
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

private theorem uint32_ofNat_ne_of_lt_sub {a b : Nat} (hlt : a < b) (hdiff : b - a < 2 ^ 32) :
    UInt32.ofNat a ≠ UInt32.ofNat b := by
  intro heq
  have hval : a % 2 ^ 32 = b % 2 ^ 32 := by
    have := congrArg UInt32.toNat heq
    simpa [UInt32.toNat_ofNat] using this
  have hsub_mod : (b - a) % 2 ^ 32 = 0 := by omega
  omega

theorem earliestOutstanding_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826) :
    earliestOutstanding inc.agreed inc.proto =
      if row.send.una.val < row.send.max.val
      then some (UInt32.ofNat row.send.una.val) else none := by
  unfold earliestOutstanding
  by_cases hlt : row.send.una.val < row.send.max.val
  · simp only [hlt, ↓reduceIte]
    have hss := hrm.snd_sync hft (by omega)
    have hne : UInt32.ofNat row.send.una.val ≠ UInt32.ofNat row.send.max.val :=
      uint32_ofNat_ne_of_lt_sub hlt (by omega)
    rw [hss.1, hss.2.1, hss.2.2.1]
    simp [hne]
  · simp only [hlt, ↓reduceIte]
    have heq : row.send.una.val = row.send.max.val := by omega
    by_cases him : row.send.iss.val < row.send.max.val
    · have hss := hrm.snd_sync hft him
      rw [hss.1, hss.2.1, hss.2.2.1, heq]
      simp
    · have hmeq : row.send.max.val = row.send.iss.val := by omega
      have hnosyn := hrm.unsent_syn_no_syns hft hmeq
      have hiss_n := sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnosyn
      rw [hiss_n]; simp

/-- When `idle_due` returns `closed = false` (so `user_timeout_at` was not reached),
`userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false` (provided
`now < FAR` or `outstanding_since + user_timeout_ms ≠ FAR`). -/
theorem userTimeoutExpiredAt_eq_false_of_not_reached {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hidle_off : row.idle = conn.Idle.Off ↔
      (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR))
    (hut_exact : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (hout_sync : row.idle = conn.Idle.On → row.send.una.val < row.send.max.val →
      row.outstanding_since = row.retrans.una_since)
    (hnr : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val))
    (hfar_guard : now = seq.FAR → row.user_timeout_ms ≠ seq.FAR →
      row.send.una.val < row.send.max.val →
      row.outstanding_since.val + row.user_timeout_ms.val ≠ seq.FAR.val) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false := by
  by_cases hms : row.user_timeout_ms = seq.FAR
  · apply userTimeoutExpiredAt_eq_false_of_none_timeout
    have hset := hrm.settings_sync.2.2.2.2.1
    rw [hms] at hset; simpa using hset
  by_cases hmax : row.send.una.val < row.send.max.val
  · by_cases hpa : probesAnswered inc.agreed inc.proto = true
    · exact userTimeoutExpiredAt_eq_false_of_probes_answered _ _ _ hpa
    · have hpa_f : probesAnswered inc.agreed inc.proto = false := by
        cases h' : probesAnswered inc.agreed inc.proto <;> simp_all
      have hidle_on : row.idle = conn.Idle.On := by
        cases ho : row.idle with
        | On => rfl
        | Off => exact absurd (hidle_off.mp ho).2 hms
      have hnot_zw : ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) := by
        intro hzw
        have := ((hrm.alive_sync hft).2.2 hnot_tw).mp hzw
        rw [hpa_f] at this; cases this
      have hut_eq : row.user_timeout_at.val =
          min (row.outstanding_since.val + row.user_timeout_ms.val) seq.FAR.val := by
        rw [hut_exact hidle_on, userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
        have hnz : ¬ (row.send.window = 0#u64 ∧
            (match row.probe_answered with | .Yes => true | .No => false) = true ∧
            (row.send.una == row.send.iss) = false) := by
          rintro ⟨hw, hp, _⟩
          have hp' : row.probe_answered = conn.Answered.Yes := by
            cases h' : row.probe_answered <;> simp [h'] at hp ⊢
          exact hnot_zw ⟨hw, hp'⟩
        simp only [hms, hnz, hmax, ↓reduceIte]
      have hlt : now.val < row.outstanding_since.val + row.user_timeout_ms.val := by
        have hnow_le : now.val ≤ seq.FAR.val := u64_val_le_far now
        by_cases hlt_far : row.outstanding_since.val + row.user_timeout_ms.val < seq.FAR.val
        · rw [hut_eq] at hnr; omega
        · by_cases hnow_eq : now = seq.FAR
          · have hneq := hfar_guard hnow_eq hms hmax
            omega
          · have hnow_lt : now.val < seq.FAR.val := by
              have : now.val ≠ seq.FAR.val := fun h => hnow_eq (UScalar.eq_of_val_eq h)
              omega
            omega
      have hset := hrm.settings_sync.2.2.2.2.1
      simp only [hms, ↓reduceIte] at hset
      have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
      simp only [hmax, ↓reduceIte] at heo
      have hst := (hrm.retrans_sync hft hmax).1
      have hos := hout_sync hidle_on hmax
      rw [← hos] at hst
      exact userTimeoutExpiredAt_eq_false_of_lt inc.agreed (entries inc.log) now.val
        row.user_timeout_ms.val row.outstanding_since.val (UInt32.ofNat row.send.una.val)
        hset heo hst hlt
  · apply userTimeoutExpiredAt_eq_false_of_none_outstanding
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    exact heo

/-- When `idle_due` returns `closed = true`, both `CloseOk` and `TimerCloseCond`
hold for `.idleUserTimeout` (if `una < max`) or `.idleKeepAlive` (if `una = max`). -/
theorem idle_due_true_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hidle_on : row.idle = conn.Idle.On)
    (hut_le : row.user_timeout_at.val ≤ now.val)
    (hut_lt : row.user_timeout_at.val < seq.FAR.val)
    (hut_eq : row.user_timeout_at.val = userTimeoutDeadline row)
    (hms_ne : row.user_timeout_ms ≠ seq.FAR)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hout_sync : row.idle = conn.Idle.On → row.send.una.val < row.send.max.val →
      row.outstanding_since = row.retrans.una_since)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val
      (if row.send.una.val < row.send.max.val
       then TimerCloseKind.idleUserTimeout else TimerCloseKind.idleKeepAlive) := by
  have htw_f : timeWait inc.agreed inc.proto = false := by
    have hst := (hrm.state_sync hft).1
    cases hs : row.state <;> simp [hs, HasFourTuple] at hft hnot_tw hst <;> exact hst
  refine ⟨htw_f, ?_⟩
  have hut_dl : userTimeoutDeadline row < seq.FAR.val := by rw [← hut_eq]; exact hut_lt
  rw [userTimeoutDeadline_of_hasFourTuple row hft hnot_tw] at hut_dl
  simp only [hms_ne, ↓reduceIte] at hut_dl
  have hnz_cond : ¬ (row.send.window = 0#u64 ∧
      (match row.probe_answered with | .Yes => true | .No => false) = true ∧
      (row.send.una == row.send.iss) = false) := by
    intro h; simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceIte] at hut_dl; omega
  simp only [hnz_cond, ↓reduceIte] at hut_dl
  by_cases hmax : row.send.una.val < row.send.max.val
  · simp only [hmax, ↓reduceIte] at hut_dl ⊢
    have hpa_f : probesAnswered inc.agreed inc.proto = false := by
      by_cases hsyn : row.send.una = row.send.iss
      · exact hsyn_no_pa hsyn
      · cases hpa : probesAnswered inc.agreed inc.proto with
        | false => rfl
        | true =>
          obtain ⟨hw, hp⟩ := ((hrm.alive_sync hft).2.2 hnot_tw).mpr hpa
          have hsyn_f : (row.send.una == row.send.iss) = false := by
            simp [beq_eq_false_iff_ne, hsyn]
          exact absurd ⟨hw, by rw [hp], hsyn_f⟩ hnz_cond
    have hset := hrm.settings_sync.2.2.2.2.1
    simp only [hms_ne, ↓reduceIte] at hset
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    have hst := (hrm.retrans_sync hft hmax).1
    have hos := hout_sync hidle_on hmax
    rw [← hos] at hst
    have hle : row.outstanding_since.val + row.user_timeout_ms.val ≤ now.val := by
      have : row.user_timeout_at.val =
          min (row.outstanding_since.val + row.user_timeout_ms.val) seq.FAR.val := by
        rw [hut_eq, userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
        simp only [hms_ne, hnz_cond, hmax, ↓reduceIte]
      omega
    exact userTimeoutExpiredAt_eq_true_of inc.agreed (entries inc.log) now.val
      row.user_timeout_ms.val row.outstanding_since.val (UInt32.ofNat row.send.una.val)
      hpa_f hset heo hst hle
  · simp only [hmax, ↓reduceIte] at hut_dl ⊢
    have hka2 : row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val := by
      by_contra hc; simp only [hc, ↓reduceIte] at hut_dl; omega
    have heo := earliestOutstanding_of_row hrm hft hiss huna hdiff
    simp only [hmax, ↓reduceIte] at heo
    have hka_on : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true := by
      have hset := hrm.settings_sync.2.2.2.2.2.1
      rw [hset]; simp [hka2.1]
    have hprobes : 2 ≤ keepAlivesUnanswered inc.agreed inc.proto := by
      have := (hrm.alive_sync hft).1
      omega
    refine ⟨heo, hka_on, hprobes, ?_⟩
    intro tk htk
    have htk_le : tk ≤ row.keep_alive_from.val :=
      ((hrm.alive_sync hft).2.1 hidle_on).2.2 tk htk
    have hrto_le : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
        (row.rtt.rto.val : Rat) := (hrm.rto_sync hft).1
    have hby_rto : min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val ≤
        row.user_timeout_at.val := by
      rw [hut_eq, userTimeoutDeadline_of_hasFourTuple row hft hnot_tw]
      simp only [hms_ne, hnz_cond, hmax, hka2.1, hka2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact le_max_right _ _
    have hsum_le : row.keep_alive_from.val + row.rtt.rto.val ≤ now.val := by omega
    have hnat_rat : ((tk : Rat) + (row.rtt.rto.val : Rat)) ≤ (now.val : Rat) := by
      exact_mod_cast (show tk + row.rtt.rto.val ≤ now.val by omega)
    linarith

/-! ## 8. `arrive.Conn.check_retrans_r1_r2` -/

theorem check_retrans_r1_r2_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.una_since
    let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.retrans.r2_ms
    let elapsed : Nat := now.val - since.val
    ∃ allow row',
      arrive.Conn.check_retrans_r1_r2 bR bM eR eM row now = ok (allow, row') ∧
      (allow = false →
        ¬ zwpAnswered ∧ since ≠ seq.FAR ∧ r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧
        row' = { row with resend := conn.Resend.No }) ∧
      (allow = true →
        (zwpAnswered ∨ since = seq.FAR ∨ elapsed < row.retrans.r1_ms.val) ∧ row' = row ∨
        (¬ zwpAnswered ∧ since ≠ seq.FAR ∧
         ¬ (r2.val < seq.FAR.val ∧ r2.val ≤ elapsed) ∧
         row.retrans.r1_ms.val ≤ elapsed ∧
         ∃ mask : U8,
           (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
           row' = { row with
             cold_mask := mask,
             retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
             reports :=
               match row.retrans.r1_advised, row.reports.enabled with
               | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
               | _, _ => row.reports })) := by
  dsimp only
  have hrow_pa : ∀ (a : conn.Answered), a = row.probe_answered →
      { row with probe_answered := a } = row := fun a ha => by rw [ha]
  have hrow_no_pa : ∀ (a : conn.Answered), a = row.probe_answered →
      { row with resend := conn.Resend.No, probe_answered := a } =
      { row with resend := conn.Resend.No } := fun a ha => by rw [ha]
  set since : U64 :=
    if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
    then row.retrans.probe_since else row.retrans.una_since
  set r2 : U64 := if decide (row.send.una = row.send.iss) = true
    then row.retrans.r2_syn_ms else row.retrans.r2_ms
  have hsince_eq : (if (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = true
      then ok row.retrans.probe_since else ok row.retrans.una_since) = ok since := by
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2 : row.send.window = 0#u64 <;>
      simp [since, h1, h2]
  have hr2_eq : (if row.send.una = row.send.iss
      then ok row.retrans.r2_syn_ms else ok row.retrans.r2_ms) = ok r2 := by
    by_cases h1 : row.send.una = row.send.iss <;> simp [r2, h1]
  by_cases hza : row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.probe_answered = conn.Answered.Yes
  · refine ⟨true, row, ?_, (fun h => by cases h), (fun _ => Or.inl ⟨Or.inl hza, rfl⟩)⟩
    unfold arrive.Conn.check_retrans_r1_r2
    rw [hza.2.2]
    simp only [bind_ok, uncurry_apply_pair, Bool.and_true]
    have hc : (decide (¬row.send.una = row.send.iss) && decide (row.send.window = 0#u64)) = true := by
      simp [hza.1, hza.2.1]
    simp only [hc, ↓reduceIte, hrow_pa _ hza.2.2.symm]
  · by_cases hfar : since = seq.FAR
    · refine ⟨true, row, ?_, (fun h => by cases h),
        (fun _ => Or.inl ⟨Or.inr (Or.inl hfar), rfl⟩)⟩
      unfold arrive.Conn.check_retrans_r1_r2
      cases hpa : row.probe_answered
      · simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hsince_eq, bind_ok]
        simp only [hfar, ↓reduceIte, hrow_pa _ hpa.symm]
      · have hnc : ¬ ((decide (¬row.send.una = row.send.iss) && decide (row.send.window = 0#u64)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rintro ⟨h1, h2⟩; exact hza ⟨h1, h2, hpa⟩
        simp only [bind_ok, uncurry_apply_pair, Bool.and_true]
        rw [ite_eq_right hnc, hsince_eq, bind_ok]
        simp only [hfar, ↓reduceIte, hrow_pa _ hpa.symm]
    · obtain ⟨el, hel, helv⟩ := seq_sub0_spec now since
      by_cases hr2_hit : r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val
      · have hr2_b : (decide (r2 < seq.FAR) && decide (el >= r2)) = true := by
          simp [UScalar.lt_equiv, uscalar_ge_iff, helv, hr2_hit.1, hr2_hit.2]
        refine ⟨false, { row with resend := conn.Resend.No }, ?_,
          (fun _ => ⟨hza, hfar, hr2_hit.1, hr2_hit.2, rfl⟩), (fun h => by cases h)⟩
        unfold arrive.Conn.check_retrans_r1_r2
        cases hpa : row.probe_answered
        · simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hsince_eq, bind_ok]
          simp only [hfar, ↓reduceIte]
          rw [hel, bind_ok, hr2_eq, bind_ok]
          simp only [hr2_b, ↓reduceIte, hrow_no_pa _ hpa.symm]
        · have hnc : ¬ ((decide (¬row.send.una = row.send.iss) && decide (row.send.window = 0#u64)) = true) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            rintro ⟨h1, h2⟩; exact hza ⟨h1, h2, hpa⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.and_true]
          rw [ite_eq_right hnc, hsince_eq, bind_ok]
          simp only [hfar, ↓reduceIte]
          rw [hel, bind_ok, hr2_eq, bind_ok]
          simp only [hr2_b, ↓reduceIte, hrow_no_pa _ hpa.symm]
      · have hr2_b : ¬ ((decide (r2 < seq.FAR) && decide (el >= r2)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff, helv]
          exact hr2_hit
        by_cases hr1_hit : row.retrans.r1_ms.val ≤ now.val - since.val
        · have hr1_b : el >= row.retrans.r1_ms := by
            simpa [uscalar_ge_iff, helv] using hr1_hit
          set rep' : conn.Reports :=
            match row.retrans.r1_advised, row.reports.enabled with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports
          set rowMid : conn.Conn B E :=
            { row with
              retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
              reports := rep' }
          obtain ⟨mask, hmask, hcm_eq⟩ := refresh_cold_mask_spec bR bM eR eM rowMid
          refine ⟨true, { rowMid with cold_mask := mask }, ?_, (fun h => by cases h),
            (fun _ => Or.inr ⟨hza, hfar, hr2_hit, hr1_hit, mask, hcm_eq, rfl⟩)⟩
          unfold arrive.Conn.check_retrans_r1_r2
          cases hpa : row.probe_answered
          · simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hsince_eq, bind_ok]
            simp only [hfar, ↓reduceIte]
            rw [hel, bind_ok, hr2_eq, bind_ok, ite_eq_right hr2_b, ite_eq_left hr1_b]
            cases hadv : row.retrans.r1_advised with
            | true =>
              simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
              have hmid : { row with
                  probe_answered := conn.Answered.No,
                  retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
                  reports := row.reports } = rowMid := by
                dsimp only [rowMid, rep']; rw [hadv, ← hpa]
              rw [hmid, hmask, bind_ok]
              congr 2; dsimp only [rowMid]; rw [hpa]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases he : row.reports.enabled with
              | Off =>
                simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                have hmid : { row with
                    probe_answered := conn.Answered.No,
                    retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
                    reports := { row.reports with enabled := conn.ReportSwitch.Off, r1 := row.reports.r1, pending := row.reports.pending } } = rowMid := by
                  dsimp only [rowMid, rep']; rw [hadv, he, ← hpa]
                  congr 1; cases hrp : row.reports; simp only [hrp] at he; subst he; rfl
                rw [hmid, hmask, bind_ok]
                congr 2; dsimp only [rowMid]; rw [hpa]
              | On =>
                simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                have hmid : { row with
                    probe_answered := conn.Answered.No,
                    retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
                    reports := { row.reports with enabled := conn.ReportSwitch.On, r1 := true, pending := true } } = rowMid := by
                  dsimp only [rowMid, rep']; rw [hadv, he, ← hpa]
                rw [hmid, hmask, bind_ok]
                congr 2; dsimp only [rowMid]; rw [hpa]
          · have hnc : ¬ ((decide (¬row.send.una = row.send.iss) && decide (row.send.window = 0#u64)) = true) := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              rintro ⟨h1, h2⟩; exact hza ⟨h1, h2, hpa⟩
            simp only [bind_ok, uncurry_apply_pair, Bool.and_true]
            rw [ite_eq_right hnc, hsince_eq, bind_ok]
            simp only [hfar, ↓reduceIte]
            rw [hel, bind_ok, hr2_eq, bind_ok, ite_eq_right hr2_b, ite_eq_left hr1_b]
            cases hadv : row.retrans.r1_advised with
            | true =>
              simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
              have hmid : { row with
                  probe_answered := conn.Answered.Yes,
                  retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
                  reports := row.reports } = rowMid := by
                dsimp only [rowMid, rep']; rw [hadv, ← hpa]
              rw [hmid, hmask, bind_ok]
              congr 2; dsimp only [rowMid]; rw [hpa]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases he : row.reports.enabled with
              | Off =>
                simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                have hmid : { row with
                    probe_answered := conn.Answered.Yes,
                    retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
                    reports := { row.reports with enabled := conn.ReportSwitch.Off, r1 := row.reports.r1, pending := row.reports.pending } } = rowMid := by
                  dsimp only [rowMid, rep']; rw [hadv, he, ← hpa]
                  congr 1; cases hrp : row.reports; simp only [hrp] at he; subst he; rfl
                rw [hmid, hmask, bind_ok]
                congr 2; dsimp only [rowMid]; rw [hpa]
              | On =>
                simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                have hmid : { row with
                    probe_answered := conn.Answered.Yes,
                    retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
                    reports := { row.reports with enabled := conn.ReportSwitch.On, r1 := true, pending := true } } = rowMid := by
                  dsimp only [rowMid, rep']; rw [hadv, he, ← hpa]
                rw [hmid, hmask, bind_ok]
                congr 2; dsimp only [rowMid]; rw [hpa]
        · have hr1_b : ¬ (el >= row.retrans.r1_ms) := by
            simpa [uscalar_ge_iff, helv] using hr1_hit
          refine ⟨true, row, ?_, (fun h => by cases h),
            (fun _ => Or.inl ⟨Or.inr (Or.inr (by omega)), rfl⟩)⟩
          unfold arrive.Conn.check_retrans_r1_r2
          cases hpa : row.probe_answered
          · simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hsince_eq, bind_ok]
            simp only [hfar, ↓reduceIte]
            rw [hel, bind_ok, hr2_eq, bind_ok, ite_eq_right hr2_b, ite_eq_right hr1_b, hrow_pa _ hpa.symm]
          · have hnc : ¬ ((decide (¬row.send.una = row.send.iss) && decide (row.send.window = 0#u64)) = true) := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              rintro ⟨h1, h2⟩; exact hza ⟨h1, h2, hpa⟩
            simp only [bind_ok, uncurry_apply_pair, Bool.and_true]
            rw [ite_eq_right hnc, hsince_eq, bind_ok]
            simp only [hfar, ↓reduceIte]
            rw [hel, bind_ok, hr2_eq, bind_ok, ite_eq_right hr2_b, ite_eq_right hr1_b, hrow_pa _ hpa.symm]

#print axioms timers_settle_spec
#print axioms refresh_cold_mask_spec
#print axioms close_row_spec
#print axioms time_wait_due_iff_rfc
#print axioms arm_idle_spec
#print axioms arm_idle_notBefore
#print axioms idle_due_spec
#print axioms userTimeoutExpiredAt_eq_false_of_not_reached
#print axioms idle_due_true_rfc
#print axioms check_retrans_r1_r2_spec

end TcpLayerTopTimersTickRow
