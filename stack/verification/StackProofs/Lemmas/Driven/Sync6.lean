import StackProofs.Effect.Stack.Sync6
import Library

/-! # `sync6` as the driven steps read it

`Stack::sync6` (`stack/src/lib.rs:717`) answers `false` and changes nothing
when the link's Neighbor Discovery generation is the one IP was configured
at; otherwise it runs `configure6` and answers `true`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

/-- `sync6` answering `false` changed nothing. -/
theorem sync6_false {st st' : Stack R MB} (run : Stack.sync6 st = ok (false, st')) : st' = st := by
  rw [StackEffect.sync6_eq] at run
  by_cases hg : st.link.nd.generation = st.generation
  · simp only [hg, ↓reduceIte] at run
    exact (Library.ok_pair_inj run).2.symm
  · simp only [hg, ↓reduceIte] at run
    obtain ⟨c, -, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1

/-- `sync6` answering `true` found Neighbor Discovery moved, and ran
`configure6`. -/
theorem sync6_true {st st' : Stack R MB} (run : Stack.sync6 st = ok (true, st')) :
    st.link.nd.generation ≠ st.generation ∧ Stack.configure6 st = ok st' := by
  rw [StackEffect.sync6_eq] at run
  by_cases hg : st.link.nd.generation = st.generation
  · simp only [hg, ↓reduceIte] at run
    cases (Library.ok_pair_inj run).1
  · simp only [hg, ↓reduceIte] at run
    obtain ⟨c, hc, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact ⟨hg, hc⟩

/-- `sync6` answers `false` exactly when the link's Neighbor Discovery
generation is the one IP was configured at. -/
theorem sync6_false_iff {st : Stack R MB} :
    Stack.sync6 st = ok (false, st) ↔ st.link.nd.generation = st.generation := by
  rw [StackEffect.sync6_eq]
  by_cases hg : st.link.nd.generation = st.generation
  · simp [hg]
  · simp only [hg, ↓reduceIte, iff_false]
    intro run
    obtain ⟨c, -, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1

/-- `sync6` returns from any stack whose `configure6` returns. -/
theorem sync6_returns {st : Stack R MB} (c6 : ∃ r, Stack.configure6 st = ok r) :
    ∃ r, Stack.sync6 st = ok r := by
  by_cases hg : st.link.nd.generation = st.generation
  · exact ⟨_, sync6_false_iff.mpr hg⟩
  · obtain ⟨r, hr⟩ := c6
    refine ⟨(true, r), ?_⟩
    rw [StackEffect.sync6_eq]
    simp [hg, hr]

end StackDriven
