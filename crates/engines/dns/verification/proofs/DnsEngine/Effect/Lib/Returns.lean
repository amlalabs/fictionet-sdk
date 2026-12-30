import DnsEngine.Effect.Lib.Bind

/-! # Steps of a computation that returns -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.Lib

/-- What holds after the rest of a computation, from what its first step gave. -/
theorem after_run {α β : Type _} {m : Result α} {f : α → Result β} {x : α} {P : β → Prop}
    (first : m = ok x) (rest : f x ⦃ P ⦄) : (m >>= f) ⦃ P ⦄ := by
  simpa [first] using rest

/-- A part of a slice can be written when it is inside. -/
theorem part_returns {α : Type} {s : Slice α} {first count last : Usize}
    (sum : last.val = first.val + count.val) (room : first.val + count.val ≤ s.val.length) :
    ∃ out, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start := first, «end» := last } = ok out := by
  obtain ⟨out, run, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := first, «end» := last } s (by scalar_tac) (by scalar_tac))
  exact ⟨out, run⟩

end DnsEffect.Lib
