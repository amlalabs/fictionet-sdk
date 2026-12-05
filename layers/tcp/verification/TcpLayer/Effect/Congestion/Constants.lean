import FictionetLayerTcp

/-! # The constants of `congestion.rs`: the CUBIC time cap

Each constant has two lemmas: `C_eq` states its value as the translation
writes it, and `C_val` its value as a number. These are the only proofs that
unfold the constants; a change to a value in the Rust code changes this file
and the proofs that use the number.
-/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem congestion.CUBIC_DELTA_MAX_MS_eq : congestion.CUBIC_DELTA_MAX_MS = 2000000#u64 := by unfold congestion.CUBIC_DELTA_MAX_MS; rfl

theorem congestion.CUBIC_DELTA_MAX_MS_val : congestion.CUBIC_DELTA_MAX_MS.val = 2000000 := by rw [congestion.CUBIC_DELTA_MAX_MS_eq]; rfl

end fictionet_layer_tcp
