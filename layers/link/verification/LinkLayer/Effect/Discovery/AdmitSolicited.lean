import Library
import FictionetLayerLink

/-! # `discovery::Link::admit_solicited`, the one place proofs read it

`admit_solicited` prunes the owed ring if full and returns whether room remains
for a solicited Neighbor Advertisement. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The prune step of `admit_solicited`. -/
inductive AdmitPrune (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (cap : Usize) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | pruned {s1 : Link M A N O N6 R6 D6 Ow OU}
      (full : s.owed_len = cap)
      (run : discovery.Link.prune_owed mem s now = ok s1) :
      AdmitPrune s now cap s1
  | spare (notFull : s.owed_len ≠ cap) :
      AdmitPrune s now cap s

/-- The effect relation of `discovery::Link::admit_solicited`. -/
inductive AdmitSolicitedRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Bool → Link M A N O N6 R6 D6 Ow OU → Prop
  | run {slice0 slice1 : Slice Owed} {s1 : Link M A N O N6 R6 D6 Ow OU}
      (read0 : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok slice0)
      (prune : AdmitPrune mem s now (Slice.len slice0) s1)
      (read1 : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s1.owed = ok slice1) :
      AdmitSolicitedRun s now (decide (s1.owed_len < Slice.len slice1)) s1

theorem admit_solicited_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (admitted : Bool) (s1 : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.admit_solicited mem s now = ok (admitted, s1) ↔
      AdmitSolicitedRun mem s now admitted s1 := by
  constructor
  · intro h
    unfold discovery.Link.admit_solicited at h
    obtain ⟨sl0, hsl0, h⟩ := Library.bind_ok_inv h
    obtain ⟨s', hs', h⟩ := Library.bind_ok_inv h
    obtain ⟨sl1, hsl1, h⟩ := Library.bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hpr : AdmitPrune mem s now (Slice.len sl0) s' := by
      by_cases hfull : s.owed_len = Slice.len sl0
      · rw [ite_eq_left hfull] at hs'
        exact .pruned hfull hs'
      · rw [ite_eq_right hfull, ok.injEq] at hs'
        subst hs'
        exact .spare hfull
    exact .run hsl0 hpr hsl1
  · intro h
    cases h with
    | @run sl0 sl1 _ hsl0 hpr hsl1 =>
      unfold discovery.Link.admit_solicited
      rw [hsl0, Std.bind_ok]
      have hite : (if s.owed_len = Slice.len sl0 then discovery.Link.prune_owed mem s now else ok s) = ok s1 := by
        cases hpr with
        | pruned full run => rw [ite_eq_left full]; exact run
        | spare notFull => rw [ite_eq_right notFull]
      simp only [hite, Std.bind_ok, hsl1]

end LinkEffect
