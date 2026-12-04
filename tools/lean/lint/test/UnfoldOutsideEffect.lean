import FictionetLintTest

/-! A translated function unfolded outside `Effect/`: this file must fail to build. -/

example : FictionetLintTest.double 2 = 4 := by
  unfold FictionetLintTest.double
  rfl
-- error: fragile proof (unfold): the translated function FictionetLintTest.double is unfolded (unfold) outside Effect/; use its @[step] effect lemma

example : FictionetLintTest.double 2 = 4 := by
  simp only [FictionetLintTest.double]
-- error: fragile proof (unfold): the translated function FictionetLintTest.double is unfolded (simp) outside Effect/; use its @[step] effect lemma

example (n : Nat) : FictionetLintTest.double n = n + n := by
  rw [FictionetLintTest.double]
-- error: fragile proof (unfold): the translated function FictionetLintTest.double is unfolded (rw) outside Effect/; use its @[step] effect lemma
