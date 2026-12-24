import UdpLayer.Effect.Holds

/-! # A host with no address holds none -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

/-- With no address of the interface, no entry in the two lists but zeros, and `any_ip` off, `holds` answers no. -/
theorem holds_none {AD : Type} {inst : memory.AddressList AD} {ad : AD} {lists : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs inst ad lists) (none4 : ∀ x ∈ lists.v4.val, x = 0#u32) (none6 : ∀ x ∈ lists.v6.val, x = 0#u128)
    (off : lists.any_ip = false) (x : fictionet_core.addresses.Address) :
    holds inst 0#u32 0#u128 ad x = ok false := by
  rw [UdpEffect.holds_eq reads]
  cases x with
  | V4 o =>
    have no : lists.v4.val.any (UdpEffect.heldTest4 (core.num.U32.from_be_bytes o)) = false := by
      rw [List.any_eq_false]
      intro y mem
      rw [none4 y mem, UdpEffect.heldTest4, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact fun both => both.1 both.2.symm
    simp only [UdpEffect.holdsOf, no, off, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.or_false]
  | V6 o =>
    have no : lists.v6.val.any (UdpEffect.heldTest6 (core.num.U128.from_be_bytes o)) = false := by
      rw [List.any_eq_false]
      intro y mem
      rw [none6 y mem, UdpEffect.heldTest6, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact fun both => both.1 both.2.symm
    simp only [UdpEffect.holdsOf, no, off, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.or_false]

end UdpLayerTop
