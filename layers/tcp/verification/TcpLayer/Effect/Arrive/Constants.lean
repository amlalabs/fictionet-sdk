import FictionetLayerTcp

/-! # The constants of `arrive.rs`: the TCP header flag bits and the timestamp option length

Each constant has two lemmas: `C_eq` states its value as the translation
writes it, and `C_val` its value as a number. These are the only proofs that
unfold the constants; a change to a value in the Rust code changes this file
and the proofs that use the number.
-/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem arrive.FIN_eq : arrive.FIN = 1#u8 := by unfold arrive.FIN; rfl

theorem arrive.FIN_val : arrive.FIN.val = 1 := by rw [arrive.FIN_eq]; rfl

theorem arrive.SYN_eq : arrive.SYN = 2#u8 := by unfold arrive.SYN; rfl

theorem arrive.SYN_val : arrive.SYN.val = 2 := by rw [arrive.SYN_eq]; rfl

theorem arrive.RST_eq : arrive.RST = 4#u8 := by unfold arrive.RST; rfl

theorem arrive.RST_val : arrive.RST.val = 4 := by rw [arrive.RST_eq]; rfl

theorem arrive.PSH_eq : arrive.PSH = 8#u8 := by unfold arrive.PSH; rfl

theorem arrive.PSH_val : arrive.PSH.val = 8 := by rw [arrive.PSH_eq]; rfl

theorem arrive.ACK_eq : arrive.ACK = 16#u8 := by unfold arrive.ACK; rfl

theorem arrive.ACK_val : arrive.ACK.val = 16 := by rw [arrive.ACK_eq]; rfl

theorem arrive.URG_eq : arrive.URG = 32#u8 := by unfold arrive.URG; rfl

theorem arrive.URG_val : arrive.URG.val = 32 := by rw [arrive.URG_eq]; rfl

theorem arrive.ECE_eq : arrive.ECE = 64#u8 := by unfold arrive.ECE; rfl

theorem arrive.ECE_val : arrive.ECE.val = 64 := by rw [arrive.ECE_eq]; rfl

theorem arrive.CWR_eq : arrive.CWR = 128#u8 := by unfold arrive.CWR; rfl

theorem arrive.CWR_val : arrive.CWR.val = 128 := by rw [arrive.CWR_eq]; rfl

theorem arrive.TIMESTAMPS_LEN_eq : arrive.TIMESTAMPS_LEN = 12#u64 := by unfold arrive.TIMESTAMPS_LEN; rfl

theorem arrive.TIMESTAMPS_LEN_val : arrive.TIMESTAMPS_LEN.val = 12 := by rw [arrive.TIMESTAMPS_LEN_eq]; rfl

end fictionet_layer_tcp
