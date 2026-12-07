import FictionetLayerTcp.Groups.memory_runs_for
import Library

/-! # `memory::runs_for`, the one place proofs read it

`runs_for bytes` is the number of out-of-order runs a receive window of
`bytes` can hold: one per two minimum segments (`2 * 536`) of the window,
plus one. `runs_for_eq` states the call as `runsFor bytes`; it is the only
proof that unfolds `memory.runs_for`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One run per `2 * 536` bytes of the window, plus one. -/
def runsFor (bytes : Usize) : Usize :=
  UScalar.ofNatCore (bytes.val / 1072 + 1) (by
    have bound : bytes.val / 1072 + 1 ≤ Usize.max := by scalar_tac
    have top := (core.num.Usize.MAX : Usize).hBounds
    have value : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
    exact Nat.lt_of_le_of_lt bound (value ▸ top))

theorem runsFor_val (bytes : Usize) : (runsFor bytes).val = bytes.val / 1072 + 1 := by
  simp only [runsFor, UScalar.ofNatCore_val_eq]

/-- The effect lemma of `memory::runs_for`. -/
theorem runs_for_eq (bytes : Usize) : memory.runs_for bytes = ok (runsFor bytes) := by
  unfold memory.runs_for
  obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := 2#usize) (y := 536#usize) (by scalar_tac))
  have hm' : m.val = 1072 := by rw [hmv]; simp
  rw [hm, bind_ok]
  obtain ⟨d, hd, hdv⟩ := UScalar.div_spec (x := bytes) (y := m) (by omega)
  rw [hd, bind_ok, Library.add_iff, runsFor_val, hdv, hm']
  simp

end TcpEffect
