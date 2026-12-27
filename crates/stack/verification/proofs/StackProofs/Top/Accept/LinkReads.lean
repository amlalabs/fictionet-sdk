import Link.Spec.Wire
import RfcFormIpReading

/-! # The link rules and the IP rules read octets alike -/

open FictionetSpec.Ip

set_option autoImplicit false

namespace StackAccept

/-- The link rules read an octet as the IP rules do, and so a number of two or of four octets. -/
theorem link_byteAt (p : List UInt8) (i : Nat) : _root_.Link.byteAt p i = byteAt p i := by
  unfold _root_.Link.byteAt byteAt
  rw [List.getD_eq_getElem?_getD]
  cases p[i]? <;> rfl

theorem link_be16At (p : List UInt8) (i : Nat) : _root_.Link.be16At p i = be16 p i := by
  unfold be16 beNat _root_.Link.be16At
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.nil_append, Nat.zero_mul, Nat.zero_add, Nat.add_zero, link_byteAt]

theorem link_be32At (p : List UInt8) (i : Nat) : _root_.Link.be32At p i = be32 p i := by
  unfold be32 beNat _root_.Link.be32At
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.nil_append, Nat.zero_mul, Nat.zero_add, Nat.add_zero, link_byteAt]

end StackAccept
