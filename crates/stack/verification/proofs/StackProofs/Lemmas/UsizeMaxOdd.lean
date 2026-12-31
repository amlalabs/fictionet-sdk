import Aeneas

/-! # `usize::MAX` is odd -/

open Aeneas Aeneas.Std

set_option autoImplicit false

theorem usize_max_odd : Usize.max % 2 = 1 := by
  rw [Usize.max_def]
  cases System.Platform.numBits_eq <;> simp [Usize.numBits, *]
