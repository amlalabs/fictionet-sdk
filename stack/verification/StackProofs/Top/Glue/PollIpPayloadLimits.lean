import IpLayer.Lemmas.Host.IsDirect4Loop

/-! Payload bounds computed by the native IP host. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace StackGlue.Poll

/-- Native payload limits use saturating subtraction at every MTU up to 65535. -/
theorem poll_payload_limits_at_most_65535 (mtu : Usize) (hhi : mtu.val ≤ 65535) :
    payload_limits mtu ⦃ p => p.1.val = mtu.val - 20 ∧ p.2.val = mtu.val - 40 ⦄ := by
  unfold payload_limits v4.HEADER v6.HEADER LENGTH_MAX
    fictionet_proto_ip.ipv4.HEADER_MIN fictionet_proto_ip.ipv6.HEADER
    fictionet_interface_datagrams.length
  simp only [lift, bind_ok]
  generalize hfour : core.num.Usize.saturating_sub mtu 20#usize = four
  have hs4 : four.val = mtu.val - 20 := by
    rw [← hfour, CodecMeaning.usize_sat_sub_val]; rfl
  generalize hsix : core.num.Usize.saturating_sub mtu 40#usize = six
  have hs6 : six.val = mtu.val - 40 := by
    rw [← hsix, CodecMeaning.usize_sat_sub_val]; rfl
  step as ⟨i, hi⟩
  have hmax32 : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 4294967295 := by
    rw [UScalar.cast_val_eq]
    have h1 : core.num.U32.MAX.val = 4294967295 := rfl
    rw [h1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  set c4 : Usize := if four < i then four else i
  have hc4_eq : (if four < i then ok four else ok i) = ok c4 := by
    dsimp only [c4]; split_ifs <;> rfl
  have hc4_val : c4.val = mtu.val - 20 := by
    dsimp only [c4]; split_ifs with hlt
    · exact hs4
    · have : i.val ≤ four.val := by scalar_tac
      omega
  rw [hc4_eq, bind_ok]
  have hle4 : ¬ c4 > UScalar.cast UScalarTy.Usize core.num.U32.MAX := by
    show ¬ c4.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val; omega
  have hlt6 : six < 65535#usize := by scalar_tac
  have hle6 : ¬ six > UScalar.cast UScalarTy.Usize core.num.U32.MAX := by
    show ¬ six.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val; omega
  simp only [hle4, hlt6, hle6, ↓reduceIte, bind_ok, WP.spec_ok]
  refine ⟨?_, ?_⟩
  · rw [UScalar.cast_val_eq, hc4_val]
    exact Nat.mod_eq_of_lt (by have : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl; omega)
  · rw [UScalar.cast_val_eq, hs6]
    exact Nat.mod_eq_of_lt (by have : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl; omega)

#print axioms poll_payload_limits_at_most_65535

end StackGlue.Poll
