module

public import FictionetLayerTcp
import all FictionetLayerTcp.Groups.seq_CYCLE
import all FictionetLayerTcp.Groups.seq_FAR
import all FictionetLayerTcp.Groups.seq_HALF
import all FictionetLayerTcp.Groups.seq_LIMIT

@[expose] public section

/-! # The constants of `seq.rs`: the sequence space bounds

Each constant has two lemmas: `C_eq` states its value as the translation
writes it, and `C_val` its value as a number. These are the only proofs that
unfold the constants; a change to a value in the Rust code changes this file
and the proofs that use the number.
-/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem seq.CYCLE_eq : seq.CYCLE = 4294967296#u64 := by unfold seq.CYCLE; rfl

theorem seq.CYCLE_val : seq.CYCLE.val = 4294967296 := by rw [seq.CYCLE_eq]; rfl

theorem seq.HALF_eq : seq.HALF = 2147483648#u64 := by unfold seq.HALF; rfl

theorem seq.HALF_val : seq.HALF.val = 2147483648 := by rw [seq.HALF_eq]; rfl

theorem seq.LIMIT_eq : seq.LIMIT = 4611686018427387904#u64 := by unfold seq.LIMIT; rfl

theorem seq.LIMIT_val : seq.LIMIT.val = 4611686018427387904 := by rw [seq.LIMIT_eq]; rfl

theorem seq.FAR_eq : seq.FAR = core.num.U64.MAX := by unfold seq.FAR; rfl

theorem seq.FAR_val : seq.FAR.val = 18446744073709551615 := by rw [seq.FAR_eq]; rfl

/-- `FAR` is the largest `u64`, stated with `U64.max` for proofs that bound by it. -/
theorem seq.FAR_val_max : seq.FAR.val = U64.max := by
  rw [seq.FAR_val]; simp [U64.max, U64.numBits]

end fictionet_layer_tcp
