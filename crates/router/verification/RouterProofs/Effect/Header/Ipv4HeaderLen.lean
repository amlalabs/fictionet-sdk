import FictionetRouter.Groups.header_ipv4_header_len

/-! # IPv4 header length from the IHL nibble

`header.ipv4_header_len` computes `(p[0] & 15) * 4` on every non-empty slice. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

theorem ipv4_header_len_spec (p : Slice U8) (h : 0 < p.length) :
    header.ipv4_header_len p ⦃ n =>
      n.val = (p.val[0]!.val % 16) * 4 ∧ n.val ≤ 60 ⦄ := by
  unfold header.ipv4_header_len
  step as ⟨b0, hb0⟩
  have hb0_eq : b0 = p.val[0]! := by
    rw [hb0, getElem!_pos p.val 0 h]
  simp only [lift, bind_ok]
  have hand : (b0 &&& 15#u8).val = p.val[0]!.val % 16 := by
    rw [UScalar.val_and, hb0_eq, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hlt16 : (b0 &&& 15#u8).val < 16 := by rw [hand]; omega
  step as ⟨n, hn⟩
  exact ⟨by rw [hn, U8.cast_Usize_val_eq, hand], by rw [hn, U8.cast_Usize_val_eq]; omega⟩

end RouterProofs.Effect.Header
