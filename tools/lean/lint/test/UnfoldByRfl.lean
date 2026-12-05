import FictionetLintTest

/-! A translated function unfolded by evaluation (`rfl`, `decide`) outside
`Effect/`: this file must fail to build. -/

example : FictionetLintTest.double 2 = 4 := rfl
-- error: fragile proof (unfold): the translated function FictionetLintTest.double is unfolded (rfl) outside Effect/; use its @[step] effect lemma

example : FictionetLintTest.double 2 = 4 := by rfl
-- error: fragile proof (unfold): the translated function FictionetLintTest.double is unfolded (rfl) outside Effect/; use its @[step] effect lemma

example : FictionetLintTest.double 2 = 4 := by decide
-- error: fragile proof (unfold): the translated function FictionetLintTest.double is unfolded (rfl) outside Effect/; use its @[step] effect lemma

example : FictionetLintTest.double 3 = 6 := Eq.refl _
-- error: fragile proof (unfold): the translated function FictionetLintTest.double is unfolded (rfl) outside Effect/; use its @[step] effect lemma
