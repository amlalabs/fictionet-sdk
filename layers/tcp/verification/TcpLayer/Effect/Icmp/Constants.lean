import FictionetLayerTcp

/-! # The constants of `icmp.rs`: the smallest path MTU each IP version allows

Each constant has two lemmas: `C_eq` states its value as the translation
writes it, and `C_val` its value as a number. These are the only proofs that
unfold the constants; a change to a value in the Rust code changes this file
and the proofs that use the number.
-/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem icmp.MTU_MIN_V4_eq : icmp.MTU_MIN_V4 = 68#u32 := by unfold icmp.MTU_MIN_V4; rfl

theorem icmp.MTU_MIN_V4_val : icmp.MTU_MIN_V4.val = 68 := by rw [icmp.MTU_MIN_V4_eq]; rfl

theorem icmp.MTU_MIN_V6_eq : icmp.MTU_MIN_V6 = 1280#u32 := by unfold icmp.MTU_MIN_V6; rfl

theorem icmp.MTU_MIN_V6_val : icmp.MTU_MIN_V6.val = 1280 := by rw [icmp.MTU_MIN_V6_eq]; rfl

end fictionet_layer_tcp
