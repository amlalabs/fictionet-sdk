import FictionetLayerTcp

/-! # The constants of `lib.rs`: the host's deferral bits, the plan answer that asks for another plan, the protocol number and the ISN clock rate

Each constant has two lemmas: `C_eq` states its value as the translation
writes it, and `C_val` its value as a number. These are the only proofs that
unfold the constants; a change to a value in the Rust code changes this file
and the proofs that use the number.
-/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem DEFERRED_ROWS_eq : DEFERRED_ROWS = 1#u8 := by unfold DEFERRED_ROWS; rfl

theorem DEFERRED_ROWS_val : DEFERRED_ROWS.val = 1 := by rw [DEFERRED_ROWS_eq]; rfl

theorem DEFERRED_OWED_eq : DEFERRED_OWED = 2#u8 := by unfold DEFERRED_OWED; rfl

theorem DEFERRED_OWED_val : DEFERRED_OWED.val = 2 := by rw [DEFERRED_OWED_eq]; rfl

theorem FLOW_WAYS_eq : FLOW_WAYS = 4#usize := by unfold FLOW_WAYS; rfl

theorem FLOW_WAYS_val : FLOW_WAYS.val = 4 := by rw [FLOW_WAYS_eq]; rfl

theorem PLAN_AGAIN_eq : PLAN_AGAIN = 2#u8 := by unfold PLAN_AGAIN; rfl

theorem PLAN_AGAIN_val : PLAN_AGAIN.val = 2 := by rw [PLAN_AGAIN_eq]; rfl

theorem PROTOCOL_eq : PROTOCOL = 6#u8 := by unfold PROTOCOL; rfl

theorem PROTOCOL_val : PROTOCOL.val = 6 := by rw [PROTOCOL_eq]; rfl

theorem ISN_TICK_MICROS_eq : ISN_TICK_MICROS = 4#u64 := by unfold ISN_TICK_MICROS; rfl

theorem ISN_TICK_MICROS_val : ISN_TICK_MICROS.val = 4 := by rw [ISN_TICK_MICROS_eq]; rfl

end fictionet_layer_tcp
