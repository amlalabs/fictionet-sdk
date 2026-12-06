import FictionetLintTest

/-! `rfl` and `decide` on goals that close with every translated function
kept opaque: a translated constant on both sides is not unfolded, so this file
must build. -/

example (p : FictionetLintTest.Pair) :
    { p with left := FictionetLintTest.far }.left = FictionetLintTest.far := rfl

example (p : FictionetLintTest.Pair) :
    { p with left := FictionetLintTest.far }.left = FictionetLintTest.far := by rfl

example (n : Nat) : FictionetLintTest.double n = FictionetLintTest.double n := Eq.refl _

example : (FictionetLintTest.far, 1).1 = FictionetLintTest.far ∧ True := ⟨rfl, trivial⟩
