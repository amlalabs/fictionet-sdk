import FictionetLayerLink
import Library

/-! # `Link::trim_neighbours`, the one place proofs read it

Effect relation characterizing the trailing-empty trimming loop in
`Link.trim_neighbours`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Pure inductive effect relation of `Link.trim_neighbours_loop`. -/
inductive TrimNeighboursLoopRun (rows : Slice Neighbour) : Usize → Usize → Prop
  | zero : TrimNeighboursLoopRun rows 0#usize 0#usize
  | stopNonEmpty {i iPrev : Usize} {last : Neighbour}
      (nz : i ≠ 0#usize)
      (sub : i - 1#usize = ok iPrev)
      (read : Slice.index_usize rows iPrev = ok last)
      (nonEmpty : last.kept ≠ .Empty) :
      TrimNeighboursLoopRun rows i i
  | stopCooldown {i iPrev : Usize} {last : Neighbour}
      (nz : i ≠ 0#usize)
      (sub : i - 1#usize = ok iPrev)
      (read : Slice.index_usize rows iPrev = ok last)
      (empty : last.kept = .Empty)
      (remembers : last.failed.until ≠ 0#u64) :
      TrimNeighboursLoopRun rows i i
  | step {i iPrev iFinal : Usize} {last : Neighbour}
      (nz : i ≠ 0#usize)
      (sub : i - 1#usize = ok iPrev)
      (read : Slice.index_usize rows iPrev = ok last)
      (empty : last.kept = .Empty)
      (forgotten : last.failed.until = 0#u64)
      (rest : TrimNeighboursLoopRun rows iPrev iFinal) :
      TrimNeighboursLoopRun rows i iFinal

/-- Pure effect relation of `Link::trim_neighbours`. -/
inductive TrimNeighboursRun {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU → Prop
  | ok {rows : Slice Neighbour} {used' : Usize}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (loop : TrimNeighboursLoopRun rows s.neighbours_used used') :
      TrimNeighboursRun mem s { s with neighbours_used := used' }

private theorem trim_loop_of_run {rows : Slice Neighbour} {i iFinal : Usize}
    (r : TrimNeighboursLoopRun rows i iFinal) :
    Link.trim_neighbours_loop i rows = ok iFinal := by
  induction r with
  | zero =>
    conv_lhs => rw [Link.trim_neighbours_loop]
    simp
  | @stopNonEmpty i iPrev last nz sub read nonEmpty =>
    conv_lhs => rw [Link.trim_neighbours_loop]
    simp only [bne_iff_ne, ne_eq, nz, not_false_eq_true, ↓reduceIte, sub, Std.bind_ok, read]
    cases hk : last.kept with
    | Empty => exact absurd hk nonEmpty
    | Wanted | Unresolved => simp
    | Resolved => simp
  | stopCooldown nz sub read empty remembers =>
    conv_lhs => rw [Link.trim_neighbours_loop]
    simp only [bne_iff_ne, ne_eq, nz, not_false_eq_true, ↓reduceIte, sub, Std.bind_ok, read, empty,
      remembers]
  | step nz sub read empty forgotten _ ih =>
    conv_lhs => rw [Link.trim_neighbours_loop]
    simp only [bne_iff_ne, ne_eq, nz, not_false_eq_true, ↓reduceIte, sub, Std.bind_ok, read, empty,
      forgotten, not_true_eq_false]
    exact ih

private theorem trim_loop_to_run_aux (rows : Slice Neighbour) :
    ∀ (fuel : Nat) (i iFinal : Usize),
      i.val ≤ fuel →
      Link.trim_neighbours_loop i rows = ok iFinal →
      TrimNeighboursLoopRun rows i iFinal := by
  intro fuel
  induction fuel with
  | zero =>
    intro i iFinal hfuel h
    have hi : i = 0#usize := UScalar.eq_of_val_eq (by change i.val = 0; omega)
    subst hi
    conv_lhs at h => rw [Link.trim_neighbours_loop]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .zero
  | succ k ih =>
    intro i iFinal hfuel h
    conv_lhs at h => rw [Link.trim_neighbours_loop]
    by_cases hnz : i = 0#usize
    · subst hnz
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h
      exact .zero
    · simp only [bne_iff_ne, ne_eq, hnz, not_false_eq_true, ↓reduceIte] at h
      obtain ⟨iPrev, hsub, h⟩ := Library.bind_ok_inv h
      obtain ⟨last, hread, h⟩ := Library.bind_ok_inv h
      obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
      cases hk : last.kept with
      | Empty =>
        rw [hk, ok.injEq] at hb
        subst hb
        simp only [↓reduceIte] at h
        by_cases hu : last.failed.until = 0#u64
        · simp only [hu, not_true_eq_false, ↓reduceIte] at h
          have hiPos : 0 < i.val := Nat.pos_of_ne_zero fun hz => hnz (UScalar.eq_of_val_eq hz)
          obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
          rw [hv, ok.injEq] at hsub
          subst hsub
          have hv_le : v.val ≤ k := by
            have h1 : (1#usize : Usize).val = 1 := rfl
            omega
          exact .step hnz hv hread hk hu (ih v iFinal hv_le h)
        · simp only [hu, not_false_eq_true, ↓reduceIte, ok.injEq] at h
          subst h
          exact .stopCooldown hnz hsub hread hk hu
      | Wanted | Unresolved =>
        rw [hk, ok.injEq] at hb
        subst hb
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        subst h
        exact .stopNonEmpty hnz hsub hread (fun hc => by rw [hk] at hc; cases hc)
      | Resolved =>
        rw [hk, ok.injEq] at hb
        subst hb
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        subst h
        exact .stopNonEmpty hnz hsub hread (fun hc => by rw [hk] at hc; cases hc)

theorem trim_neighbours_effect {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.trim_neighbours mem s = ok s' ↔ TrimNeighboursRun mem s s' := by
  constructor
  · intro h
    unfold Link.trim_neighbours at h
    obtain ⟨rows, asRef, h⟩ := Library.bind_ok_inv h
    obtain ⟨used', hloop, h⟩ := Library.bind_ok_inv h
    cases Result.ok_injective h
    exact .ok asRef (trim_loop_to_run_aux rows s.neighbours_used.val s.neighbours_used used' le_rfl hloop)
  · rintro ⟨asRef, hloop⟩
    unfold Link.trim_neighbours
    rw [asRef, Std.bind_ok, trim_loop_of_run hloop, Std.bind_ok]

end LinkEffect
