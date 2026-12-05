import FictionetLayerTcp

/-! # The constants of `output.rs`: the silly-window override delay

Each constant has two lemmas: `C_eq` states its value as the translation
writes it, and `C_val` its value as a number. These are the only proofs that
unfold the constants; a change to a value in the Rust code changes this file
and the proofs that use the number.
-/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem output.SWS_OVERRIDE_MS_eq : output.SWS_OVERRIDE_MS = 1000#u64 := by unfold output.SWS_OVERRIDE_MS; rfl

theorem output.SWS_OVERRIDE_MS_val : output.SWS_OVERRIDE_MS.val = 1000 := by rw [output.SWS_OVERRIDE_MS_eq]; rfl

end fictionet_layer_tcp
