import FictionetLintTest

/-! An effect file may unfold translated functions and name their loops: this file builds. -/

theorem double_eq (n : Nat) : FictionetLintTest.double n = n + n := by
  unfold FictionetLintTest.double
  rfl

theorem count_loop_eq (n : Nat) : FictionetLintTest.count_loop n = n := rfl
