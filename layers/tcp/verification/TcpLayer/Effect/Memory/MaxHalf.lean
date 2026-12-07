import FictionetLayerTcp.Groups.memory_MAX_HALF

/-! # `memory::MAX_HALF`, the one place proofs read it

`MAX_HALF` is half of `usize::MAX`, rounded down: the largest buffer and
owed-reset table a host accepts. `max_half_eq` states it as `maxHalf`, whose
value is `Usize.max / 2` (`maxHalf_val`). It is the only proof that unfolds
`memory.MAX_HALF`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Half of `usize::MAX`, rounded down. -/
def maxHalf : Usize :=
  UScalar.ofNatCore (Usize.max / 2) (by
    have bound := Nat.div_le_self Usize.max 2
    have top := (core.num.Usize.MAX : Usize).hBounds
    have value : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
    exact Nat.lt_of_le_of_lt bound (value ▸ top))

theorem maxHalf_val : maxHalf.val = Usize.max / 2 := by
  simp only [maxHalf, UScalar.ofNatCore_val_eq]

/-- The effect lemma of `memory::MAX_HALF`. -/
theorem max_half_eq : memory.MAX_HALF = ok maxHalf := by
  unfold memory.MAX_HALF
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide)
  rw [hz]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  have h2 : (2#usize).val = 2 := by decide
  have hmax : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  rw [hzv, maxHalf_val, h2, hmax]

end TcpEffect
