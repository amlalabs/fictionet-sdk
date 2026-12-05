import FictionetLintTest

/-! An Aeneas loop named outside `Effect/`: this file must fail to build. -/

example : FictionetLintTest.count_loop 3 = 3 := rfl
-- error: fragile proof (unfold): the translated function FictionetLintTest.count_loop is unfolded (rfl) outside Effect/; use its @[step] effect lemma
-- error: fragile proof (loop): the Aeneas loop FictionetLintTest.count_loop is named outside Effect/; use its function's effect lemma
