import FictionetLayerTcp.Groups.arrive_Conn_init_recovery_budget
import Library
import TcpLayer.Effect.Seq.Max64

/-! # `Conn::init_recovery_budget`, the one place proofs read it

`Conn::init_recovery_budget self flight una next` sets up the initial per-round
segment budget for a loss episode:

- Excludes unacknowledged SYN (`una = iss ∧ una < next`) and sent FIN
  (`una ≤ pos < next`) octets from `flight` via `seq::sub0` to get
  `data_flight`.
- Estimates in-flight segments rounded up by `largest_flight_segment` when
  positive (or `0` when it is `0`), halves that estimate, and floors the budget
  at `1` via `seq::max64`.
- Writes `ep_seg_budget`, resets `ep_seg_sent := 0`, and sets
  `ep_partial := PartialAck.NotYet`.

`init_recovery_budget_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.init_recovery_budget`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The FIN octet count excluded from `flight`: `1` when a sent FIN lies in
`[una, next)`, `0` otherwise. -/
def initRecoveryFinLen (fin : conn.Fin) (una next : U64) : U64 :=
  match fin with
  | .Sent pos => if (pos >= una) && (pos < next) then 1#u64 else 0#u64
  | _ => 0#u64

/-- The SYN octet count excluded from `flight`: `1` when `una = iss` and
`una < next`, `0` otherwise. -/
def initRecoverySynLen (iss una next : U64) : U64 :=
  UScalar.cast_fromBool .U64 ((una = iss) && (next > una))

/-- Bytes in flight excluding any unacknowledged SYN and FIN octets. -/
def initRecoveryDataFlight (self : conn.Conn B E) (flight una next : U64) : U64 :=
  core.num.U64.saturating_sub flight
    (core.num.U64.saturating_add (initRecoverySynLen self.incarnation.send.iss una next)
      (initRecoveryFinLen self.incarnation.send.fin una next))

/-- Estimated data segments in flight, rounded up by `largest_flight_segment`
when positive, or `0` when `largest_flight_segment = 0`. -/
def initRecoveryEstSegs (self : conn.Conn B E) (flight una next : U64) : U64 :=
  if self.incarnation.send_cold.largest_flight_segment > 0#u64 then
    let num := core.num.U64.saturating_add (initRecoveryDataFlight self flight una next)
      (core.num.U64.saturating_sub self.incarnation.send_cold.largest_flight_segment 1#u64)
    ⟨BitVec.ofNat 64 (num.val / self.incarnation.send_cold.largest_flight_segment.val)⟩
  else 0#u64

/-- Initial recovery episode segment budget: at least `1` and at most half the
estimated data segments in flight. -/
def initRecoveryBudget (self : conn.Conn B E) (flight una next : U64) : U64 :=
  greater ⟨BitVec.ofNat 64 ((initRecoveryEstSegs self flight una next).val / 2)⟩ 1#u64

/-- The connection after `init_recovery_budget`: updates `ep_seg_budget`,
resets `ep_seg_sent := 0`, and sets `ep_partial := PartialAck.NotYet`. -/
abbrev initRecoveryBudgetConn (self : conn.Conn B E) (flight una next : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        send_cold :=
          { self.incarnation.send_cold with
            ep_seg_budget := initRecoveryBudget self flight una next,
            ep_seg_sent := 0#u64,
            ep_partial := conn.PartialAck.NotYet } } }

private theorem initRecoveryFinLen_le (fin : conn.Fin) (una next : U64) :
    (initRecoveryFinLen fin una next).val ≤ 1 := by
  unfold initRecoveryFinLen
  cases fin with
  | None | Queued => exact Nat.zero_le 1
  | Sent pos =>
    by_cases h : ((pos >= una) && (pos < next)) = true <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte] <;> decide

private theorem initRecoverySynLen_le (iss una next : U64) :
    (initRecoverySynLen iss una next).val ≤ 1 := by
  unfold initRecoverySynLen
  cases ((una = iss) && (next > una)) <;> decide

private theorem u64_div_eq (x y : U64) (hy : y.val ≠ 0) :
    x / y = ok (⟨BitVec.ofNat 64 (x.val / y.val)⟩ : U64) := by
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := x) (y := y) hy
  rw [hq]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hqv]
  change _ = (BitVec.ofNat 64 (x.val / y.val)).toNat
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.bv.isLt)).symm

/-- `initRecoveryFinLen` as a natural number. -/
theorem initRecoveryFinLen_val (fin : conn.Fin) (una next : U64) :
    (initRecoveryFinLen fin una next).val =
      match fin with
      | .Sent pos => if una.val ≤ pos.val ∧ pos.val < next.val then 1 else 0
      | _ => 0 := by
  unfold initRecoveryFinLen
  cases fin with
  | None | Queued => rfl
  | Sent pos =>
    by_cases h : ((pos >= una) && (pos < next)) = true
    · have hv : una.val ≤ pos.val ∧ pos.val < next.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1, h.2⟩
      simp only [h, ↓reduceIte, hv]
      rfl
    · have hv : ¬ (una.val ≤ pos.val ∧ pos.val < next.val) := by
        intro hv
        apply h
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hv.1, hv.2⟩
      simp only [h, ↓reduceIte, hv]
      rfl

/-- `initRecoverySynLen` as a natural number. -/
theorem initRecoverySynLen_val (iss una next : U64) :
    (initRecoverySynLen iss una next).val =
      if una.val = iss.val ∧ una.val < next.val then 1 else 0 := by
  unfold initRecoverySynLen
  cases hb : ((una = iss) && (next > una))
  · have hv : ¬ (una.val = iss.val ∧ una.val < next.val) := by
      intro hv
      have hb' : ((una = iss) && (next > una)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨UScalar.eq_of_val_eq hv.1, hv.2⟩
      rw [hb] at hb'
      cases hb'
    simp only [hv, ↓reduceIte]
    decide
  · have hv : una.val = iss.val ∧ una.val < next.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨congrArg UScalar.val hb.1, hb.2⟩
    rw [ite_eq_left hv]
    decide

/-- `initRecoveryDataFlight` as a natural number. -/
theorem initRecoveryDataFlight_val (self : conn.Conn B E) (flight una next : U64) :
    (initRecoveryDataFlight self flight una next).val =
      flight.val -
        ((initRecoverySynLen self.incarnation.send.iss una next).val +
          (initRecoveryFinLen self.incarnation.send.fin una next).val) := by
  unfold initRecoveryDataFlight
  rw [Library.u64_saturating_sub_val, Library.u64_saturating_add_val, U64.max_eq]
  have hsyn := initRecoverySynLen_le self.incarnation.send.iss una next
  have hfin := initRecoveryFinLen_le self.incarnation.send.fin una next
  omega

/-- `initRecoveryEstSegs` as a natural number. -/
theorem initRecoveryEstSegs_val (self : conn.Conn B E) (flight una next : U64) :
    (initRecoveryEstSegs self flight una next).val =
      if 0 < self.incarnation.send_cold.largest_flight_segment.val then
        min U64.max
          ((initRecoveryDataFlight self flight una next).val +
            (self.incarnation.send_cold.largest_flight_segment.val - 1)) /
          self.incarnation.send_cold.largest_flight_segment.val
      else 0 := by
  unfold initRecoveryEstSegs
  by_cases hpos : self.incarnation.send_cold.largest_flight_segment > 0#u64
  · have hpos' : 0 < self.incarnation.send_cold.largest_flight_segment.val := hpos
    simp only [hpos, ↓reduceIte, hpos']
    change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]
    have hlt := (core.num.U64.saturating_add (initRecoveryDataFlight self flight una next)
      (core.num.U64.saturating_sub self.incarnation.send_cold.largest_flight_segment 1#u64)).bv.isLt
    have hmod :
        (core.num.U64.saturating_add (initRecoveryDataFlight self flight una next)
          (core.num.U64.saturating_sub self.incarnation.send_cold.largest_flight_segment 1#u64)).val /
          self.incarnation.send_cold.largest_flight_segment.val < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [Nat.mod_eq_of_lt hmod, Library.u64_saturating_add_val, Library.u64_saturating_sub_val]
    rfl
  · have hnot : ¬ (0 < self.incarnation.send_cold.largest_flight_segment.val) := hpos
    simp only [hpos, ↓reduceIte, hnot]
    rfl

/-- `initRecoveryBudget` as a natural number. -/
theorem initRecoveryBudget_val (self : conn.Conn B E) (flight una next : U64) :
    (initRecoveryBudget self flight una next).val =
      max ((initRecoveryEstSegs self flight una next).val / 2) 1 := by
  unfold initRecoveryBudget
  rw [greater_val]
  have hdiv : (⟨BitVec.ofNat 64 ((initRecoveryEstSegs self flight una next).val / 2)⟩ : U64).val =
      (initRecoveryEstSegs self flight una next).val / 2 := by
    change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]
    have hlt := (initRecoveryEstSegs self flight una next).bv.isLt
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)
  rw [hdiv]
  rfl

/-- The effect lemma of `Conn::init_recovery_budget`. -/
theorem init_recovery_budget_eq (self : conn.Conn B E) (flight una next : U64) :
    arrive.Conn.init_recovery_budget iR iM eR eM self flight una next =
      ok (initRecoveryBudgetConn self flight una next) := by
  have hsyn :
      UScalar.cast_fromBool .U64 ((una = self.incarnation.send.iss) && (next > una)) =
        initRecoverySynLen self.incarnation.send.iss una next :=
    rfl
  have hadd :
      initRecoverySynLen self.incarnation.send.iss una next +
        initRecoveryFinLen self.incarnation.send.fin una next =
        ok (core.num.U64.saturating_add
          (initRecoverySynLen self.incarnation.send.iss una next)
          (initRecoveryFinLen self.incarnation.send.fin una next)) := by
    rw [Library.add_iff, Library.u64_saturating_add_val, U64.max_eq]
    have hs := initRecoverySynLen_le self.incarnation.send.iss una next
    have hf := initRecoveryFinLen_le self.incarnation.send.fin una next
    omega
  have hsub0 :
      seq.sub0 flight
        (core.num.U64.saturating_add
          (initRecoverySynLen self.incarnation.send.iss una next)
          (initRecoveryFinLen self.incarnation.send.fin una next)) =
        ok (initRecoveryDataFlight self flight una next) :=
    rfl
  have hest :
      (if self.incarnation.send_cold.largest_flight_segment > 0#u64 then do
         let i1 ← self.incarnation.send_cold.largest_flight_segment - 1#u64
         core.num.U64.saturating_add
           (initRecoveryDataFlight self flight una next) i1 /
             self.incarnation.send_cold.largest_flight_segment
       else ok 0#u64) =
        ok (initRecoveryEstSegs self flight una next) := by
    unfold initRecoveryEstSegs
    by_cases hpos : self.incarnation.send_cold.largest_flight_segment > 0#u64
    · have hpos' : 0 < self.incarnation.send_cold.largest_flight_segment.val := hpos
      have hsub :
          self.incarnation.send_cold.largest_flight_segment - 1#u64 =
            ok (core.num.U64.saturating_sub
              self.incarnation.send_cold.largest_flight_segment 1#u64) := by
        rw [Library.sub_iff, Library.u64_saturating_sub_val]
        have h1 : (1#u64).val = 1 := rfl
        rw [h1]
        omega
      have hdiv := u64_div_eq
        (core.num.U64.saturating_add (initRecoveryDataFlight self flight una next)
          (core.num.U64.saturating_sub self.incarnation.send_cold.largest_flight_segment 1#u64))
        self.incarnation.send_cold.largest_flight_segment (Nat.ne_of_gt hpos')
      simp only [hpos, ↓reduceIte, hsub, bind_ok, hdiv]
    · simp only [hpos, ↓reduceIte]
  have hhalf :
      initRecoveryEstSegs self flight una next / 2#u64 =
        ok ⟨BitVec.ofNat 64 ((initRecoveryEstSegs self flight una next).val / 2)⟩ := by
    have h2 : (2#u64).val = 2 := rfl
    simpa only [h2] using u64_div_eq (initRecoveryEstSegs self flight una next) 2#u64 (by decide)
  unfold arrive.Conn.init_recovery_budget
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = ok (self.incarnation.send.fin,
      initRecoveryFinLen self.incarnation.send.fin una next))).trans ?_
  · unfold initRecoveryFinLen
    cases self.incarnation.send.fin with
    | None | Queued => rfl
    | Sent pos =>
      change (do
        let i ← if (pos >= una) && (pos < next) then ok 1#u64 else ok 0#u64
        ok (conn.Fin.Sent pos, i)) =
        ok (conn.Fin.Sent pos, if (pos >= una) && (pos < next) then 1#u64 else 0#u64)
      by_cases h : ((pos >= una) && (pos < next)) = true
      · simp only [h, ↓reduceIte, bind_ok]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok]
  simp only [bind_ok, uncurry_apply_pair, lift]
  rw [hsyn]
  simp only [hadd, bind_ok, hsub0, hest, hhalf, max64_eq]
  rfl

end TcpEffect
