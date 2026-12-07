import FictionetLayerTcp.Groups.output_shift_for_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `output::shift_for`, the one place proofs read it

`shift_for` computes the RFC 7323 window-scale shift for a receive buffer
`capacity`: the smallest `s ≤ 14` with `capacity ≤ 65535 <<< s` (or `14` when
even `65535 <<< 14 < capacity`).

`shift_for_effect` states the run of `shift_for` via `Loop.LoopFirst` over
`[0, 14)` (proved with `Loop.loopSearch_iff`, with no hand-written loop
induction), `shift_for_eq` gives its closed form `shiftForValue`, and
`shift_for_loop_eq` exposes the loop entry point from any `shift ≤ 14`.
This is the only file that unfolds `output.shift_for` and `output.shift_for_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Pure specification of `shift_for` running up to `fuel` rounds from `s`. -/
def shiftForGo (capacity : Nat) : Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s =>
    if 65535 * 2 ^ s < capacity then shiftForGo capacity fuel (s + 1) else s

/-- Pure specification of `shift_for` starting at `0` for `14` rounds. -/
def shiftForNat (capacity : Nat) : Nat :=
  shiftForGo capacity 14 0

theorem shiftForGo_le (capacity fuel s : Nat) :
    shiftForGo capacity fuel s ≤ s + fuel := by
  induction fuel generalizing s with
  | zero => simp [shiftForGo]
  | succ fuel ih =>
    unfold shiftForGo
    split
    · have h := ih (s + 1); omega
    · omega

private theorem lt_u8_of_le14 {n : Nat} (h : n ≤ 14) : n < 2 ^ UScalarTy.U8.numBits := by
  simp only [UScalarTy.numBits]
  omega

private theorem lt_usize_of_le14 {n : Nat} (h : n ≤ 14) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h14 : 14 < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> (simp only [UScalarTy.numBits, e]; decide)
  omega

/-- The `U8` window-scale shift `shift_for` answers for `capacity`. -/
def shiftForValue (capacity : Usize) : U8 :=
  UScalar.ofNatCore (shiftForNat capacity.val)
    (lt_u8_of_le14 (shiftForGo_le capacity.val 14 0))

theorem shiftForValue_val (capacity : Usize) :
    (shiftForValue capacity).val = shiftForNat capacity.val :=
  UScalar.ofNatCore_val_eq _

/-- One skipped round of `shift_for_loop`. -/
inductive ShiftForSkip (capacity index : Usize) : Prop
  | step (shifted : Usize) (shift_ok : (65535#usize <<< UScalar.cast .U8 index) = ok shifted)
      (below : shifted.val < capacity.val) : ShiftForSkip capacity index

/-- One stopping round of `shift_for_loop`. -/
inductive ShiftForHit (capacity index : Usize) (answer : U8) : Prop
  | step (shifted : Usize) (shift_ok : (65535#usize <<< UScalar.cast .U8 index) = ok shifted)
      (reached : ¬ shifted.val < capacity.val) (answer_eq : answer = UScalar.cast .U8 index) :
      ShiftForHit capacity index answer

/-- What a run of `shift_for` answers, as a `Loop.LoopFirst` over `[0, 14)`. -/
abbrev ShiftForRun (capacity : Usize) (r : U8) : Prop :=
  Loop.LoopFirst 14#usize (ShiftForSkip capacity) (ShiftForHit capacity) 14#u8 0#usize r

private theorem cast_u8_val (j : Usize) (hj : j.val ≤ 14) :
    (UScalar.cast .U8 j).val = j.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

private theorem shift_bits_ok (j : Usize) (hj : j.val ≤ 14) :
    ∃ w : Usize, (65535#usize <<< UScalar.cast .U8 j) = ok w ∧
      w.val = 65535 * 2 ^ j.val := by
  have hnb : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e
    · rw [e]
    · rw [e]; decide
  have hcast : (UScalar.cast .U8 j).val = j.val := cast_u8_val j hj
  obtain ⟨w, hw, hwv, _⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec (x := 65535#usize) (y := UScalar.cast .U8 j)
      (UScalar.size .Usize) (by simp only [UScalarTy.numBits]; omega) rfl)
  refine ⟨w, hw, ?_⟩
  have hpow : 65535 * 2 ^ j.val < UScalar.size .Usize := by
    have h1 : 2 ^ j.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hj
    have h2 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hnb
    rw [UScalar.size_def]
    simp only [UScalarTy.numBits]
    omega
  have h65535 : (65535#usize : Usize).val = 65535 := by decide
  rw [hwv, h65535, hcast, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]

private theorem shift_for_loop_at14 (capacity : Usize) :
    output.shift_for_loop capacity 14#u8 = ok 14#u8 := by
  unfold output.shift_for_loop
  have hnb : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e
    · rw [e]
    · rw [e]; decide
  have h14 : (14#u8 : U8).val = 14 := by decide
  obtain ⟨w, hw, _, _⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec (x := 65535#usize) (y := 14#u8)
      (UScalar.size .Usize) (by simp only [UScalarTy.numBits]; omega) rfl)
  rw [hw, bind_ok]
  simp

private def shiftForWrap (capacity : Usize) (i : Usize) : Result U8 :=
  if i.val < 14 then output.shift_for_loop capacity (UScalar.cast .U8 i) else ok 14#u8

private theorem shiftForWrap_iff (capacity : Usize) :
    ∀ start r, shiftForWrap capacity start = ok r ↔
      Loop.LoopFirst 14#usize (ShiftForSkip capacity) (ShiftForHit capacity) 14#u8 start r := by
  refine Loop.loopSearch_iff (shiftForWrap capacity) 14#usize
    (ShiftForSkip capacity) (ShiftForHit capacity) 14#u8 ?_ ?_
  · intro i r hge
    have hge' : ¬ i.val < 14 := by simpa using hge
    simp only [shiftForWrap, hge', ↓reduceIte, Result.ok.injEq]
    exact eq_comm
  · intro i i1 r hlt hi1
    have hlt' : i.val < 14 := by simpa using hlt
    have hi1v : i1.val = i.val + 1 := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hi1, Result.ok.injEq] at hz
      subst hz
      simpa using hzv
    have hcast : (UScalar.cast .U8 i).val = i.val := cast_u8_val i (by omega)
    have h14v : (14#u8 : U8).val = 14 := by decide
    have hlt8 : UScalar.cast .U8 i < 14#u8 :=
      (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨w, hw, _⟩ := shift_bits_ok i (by omega)
    have hwrap : shiftForWrap capacity i = output.shift_for_loop capacity (UScalar.cast .U8 i) := by
      simp [shiftForWrap, hlt']
    rw [hwrap]
    conv_lhs => unfold output.shift_for_loop
    rw [hw, bind_ok]
    simp only [hlt8, decide_true, Bool.true_and]
    by_cases hwc : w < capacity
    · have hwcv : w.val < capacity.val := by simpa using hwc
      simp only [hwc, decide_true, ↓reduceIte]
      obtain ⟨s1, hs1, hs1v⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := UScalar.cast .U8 i) (y := 1#u8) (by scalar_tac))
      rw [hs1, bind_ok]
      have hs1_eq : s1 = UScalar.cast .U8 i1 := by
        apply UScalar.eq_of_val_eq
        have hcast1 : (UScalar.cast .U8 i1).val = i1.val := cast_u8_val i1 (by omega)
        have hs1v' : s1.val = (UScalar.cast .U8 i).val + 1 := by simpa using hs1v
        omega
      have hnext : output.shift_for_loop capacity s1 = shiftForWrap capacity i1 := by
        rw [hs1_eq]
        by_cases h14 : i1.val < 14
        · simp [shiftForWrap, h14]
        · have heq14 : i1.val = 14 := by omega
          have hcast14 : UScalar.cast .U8 i1 = 14#u8 := by
            apply UScalar.eq_of_val_eq
            rw [cast_u8_val i1 (by omega)]
            simpa using heq14
          simp only [shiftForWrap, h14, ↓reduceIte, hcast14]
          exact shift_for_loop_at14 capacity
      rw [hnext]
      constructor
      · intro hrest
        exact Or.inr ⟨⟨w, hw, hwcv⟩, hrest⟩
      · rintro (⟨w', hw', hge', _⟩ | ⟨_, hrest⟩)
        · rw [hw, Result.ok.injEq] at hw'
          subst hw'
          exact absurd hwcv hge'
        · exact hrest
    · have hwcv : ¬ w.val < capacity.val := fun h =>
        hwc ((UScalar.lt_equiv _ _).mpr h)
      simp only [hwc, decide_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq]
      constructor
      · intro hr
        exact Or.inl ⟨w, hw, hwcv, hr.symm⟩
      · rintro (⟨_, _, _, hr⟩ | ⟨⟨w', hw', hltw⟩, _⟩)
        · exact hr.symm
        · rw [hw, Result.ok.injEq] at hw'
          subst hw'
          exact absurd hltw hwcv

/-- The effect lemma of `shift_for`, the only proof that unfolds it. -/
theorem shift_for_effect (capacity : Usize) (r : U8) :
    output.shift_for capacity = ok r ↔ ShiftForRun capacity r := by
  unfold output.shift_for ShiftForRun
  have hz : (0#usize : Usize).val = 0 := rfl
  have hcast0 : UScalar.cast .U8 0#usize = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [cast_u8_val 0#usize (by omega), hz]
    rfl
  have h0 : output.shift_for_loop capacity 0#u8 = shiftForWrap capacity 0#usize := by
    have hlt0 : (0#usize : Usize).val < 14 := by omega
    simp only [shiftForWrap, hlt0, ↓reduceIte, hcast0]
  rw [h0]
  exact shiftForWrap_iff capacity 0#usize r

private theorem loopFirst_step {capacity : Usize} {start next : Usize} {res : U8}
    (hnext : next.val = start.val + 1) (hskip : ShiftForSkip capacity start)
    (hrest : Loop.LoopFirst 14#usize (ShiftForSkip capacity) (ShiftForHit capacity) 14#u8 next res) :
    Loop.LoopFirst 14#usize (ShiftForSkip capacity) (ShiftForHit capacity) 14#u8 start res := by
  match hrest with
  | .none (all := hall) =>
    refine .none (fun j hge hlt => ?_)
    by_cases hjeq : j.val = start.val
    · rw [UScalar.eq_of_val_eq hjeq]
      exact hskip
    · exact hall j (by omega) hlt
  | .hit (i := i) (from_start := hige) (below := hilt) (before := hbef) (at_i := hati) =>
    refine .hit (i := i) (by omega) hilt (fun j hjge hjlt => ?_) hati
    by_cases hjeq : j.val = start.val
    · rw [UScalar.eq_of_val_eq hjeq]
      exact hskip
    · exact hbef j (by omega) hjlt

private theorem shiftForGo_loopFirst (capacity : Usize) :
    ∀ fuel (start : Usize) (hs : start.val + fuel = 14),
    Loop.LoopFirst 14#usize (ShiftForSkip capacity) (ShiftForHit capacity) 14#u8 start
      (UScalar.ofNatCore (shiftForGo capacity.val fuel start.val)
        (lt_u8_of_le14
          (Nat.le_trans (shiftForGo_le capacity.val fuel start.val) (Nat.le_of_eq hs)))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro start hs
    have hs14 : start.val = 14 := by omega
    have h14eq : UScalar.ofNatCore (shiftForGo capacity.val 0 start.val)
        (lt_u8_of_le14 (by simp [shiftForGo]; omega)) = 14#u8 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.ofNatCore_val_eq]
      simp [shiftForGo, hs14]
    rw [h14eq]
    exact .none (fun j hge hlt => by
      have hj2 : j.val < 14 := by simpa using hlt
      omega)
  | succ fuel ih =>
    intro start hs
    obtain ⟨w, hw, hwv⟩ := shift_bits_ok start (by omega)
    by_cases hcap : 65535 * 2 ^ start.val < capacity.val
    · have hgo : shiftForGo capacity.val (fuel + 1) start.val =
          shiftForGo capacity.val fuel (start.val + 1) := by
        simp [shiftForGo, hcap]
      let next : Usize := UScalar.ofNatCore (start.val + 1) (lt_usize_of_le14 (by omega))
      have hnextv : next.val = start.val + 1 := UScalar.ofNatCore_val_eq _
      have hsub := ih next (by omega)
      have hcast : UScalar.ofNatCore (shiftForGo capacity.val (fuel + 1) start.val)
          (lt_u8_of_le14 (by have := shiftForGo_le capacity.val (fuel + 1) start.val; omega)) =
          UScalar.ofNatCore (shiftForGo capacity.val fuel next.val)
          (lt_u8_of_le14 (by have := shiftForGo_le capacity.val fuel next.val; omega)) := by
        apply UScalar.eq_of_val_eq
        simp [UScalar.ofNatCore_val_eq, hgo, hnextv]
      rw [hcast]
      exact loopFirst_step hnextv ⟨w, hw, by omega⟩ hsub
    · have hgo : shiftForGo capacity.val (fuel + 1) start.val = start.val := by
        simp [shiftForGo, hcap]
      have hcast : UScalar.ofNatCore (shiftForGo capacity.val (fuel + 1) start.val)
          (lt_u8_of_le14 (by have := shiftForGo_le capacity.val (fuel + 1) start.val; omega)) =
          UScalar.cast .U8 start := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.ofNatCore_val_eq, cast_u8_val start (by omega), hgo]
      exact .hit (i := start) (le_refl _) (by simpa using (by omega : start.val < 14))
        (fun j h1 h2 => absurd h2 (by omega))
        ⟨w, hw, by omega, hcast⟩

/-- Closed-form equation for `shift_for_loop` from any `shift ≤ 14`. -/
theorem shift_for_loop_eq (capacity : Usize) (shift : U8) (hsh : shift.val ≤ 14) :
    output.shift_for_loop capacity shift =
      ok (UScalar.ofNatCore (shiftForGo capacity.val (14 - shift.val) shift.val)
        (lt_u8_of_le14 (by have := shiftForGo_le capacity.val (14 - shift.val) shift.val; omega))) := by
  by_cases hlt : shift.val < 14
  · let start : Usize := UScalar.ofNatCore shift.val (lt_usize_of_le14 hsh)
    have hstartv : start.val = shift.val := UScalar.ofNatCore_val_eq _
    have hcast : UScalar.cast .U8 start = shift := by
      apply UScalar.eq_of_val_eq
      rw [cast_u8_val start (by omega), hstartv]
    have hwrap : shiftForWrap capacity start = output.shift_for_loop capacity shift := by
      simp [shiftForWrap, hstartv, hlt, hcast]
    rw [← hwrap]
    have hval : UScalar.ofNatCore (shiftForGo capacity.val (14 - start.val) start.val)
        (lt_u8_of_le14 (by have := shiftForGo_le capacity.val (14 - start.val) start.val; omega)) =
        UScalar.ofNatCore (shiftForGo capacity.val (14 - shift.val) shift.val)
        (lt_u8_of_le14 (by have := shiftForGo_le capacity.val (14 - shift.val) shift.val; omega)) := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.ofNatCore_val_eq, hstartv]
    rw [← hval]
    exact (shiftForWrap_iff capacity start _).mpr
      (shiftForGo_loopFirst capacity (14 - start.val) start (by omega))
  · have h14 : shift = 14#u8 := UScalar.eq_of_val_eq (by change shift.val = 14; omega)
    subst h14
    rw [shift_for_loop_at14]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    apply Eq.symm
    refine Eq.trans (UScalar.ofNatCore_val_eq _) ?_
    have h14v : (14#u8 : U8).val = 14 := by decide
    rw [h14v]
    rfl

/-- Closed-form equation for `shift_for`. -/
theorem shift_for_eq (capacity : Usize) :
    output.shift_for capacity = ok (shiftForValue capacity) := by
  exact (shift_for_effect capacity (shiftForValue capacity)).mpr
    (shiftForGo_loopFirst capacity 14 0#usize rfl)

end TcpEffect
