import StackProofs.Top.Accept.CarriedRead

/-! # The numbers the text reads from a frame, and the octets Link writes

`word` and `long` read big-endian numbers. Read as Link's rules write them, the octets are those of the
number. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackAccept

/-- The two octets where the text reads `hi * 256 + lo`. That `lo` is not zero says they are there. -/
theorem octets_of_word {frame : List U8} {at_ hi lo : Nat} (read : word frame at_ = hi * 256 + lo) (small : lo < 256)
    (there : 0 < lo) :
    ((frame.map _root_.Link.ofWire).drop at_).take 2 = [UInt8.ofNat hi, UInt8.ofNat lo] := by
  have octet_ (b : U8) : _root_.Link.ofWire b = UInt8.ofNat b.val :=
    UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt b.hBounds).symm)
  have inside : at_ + 1 < frame.length := by
    by_contra past
    have none_ : octet frame (at_ + 1) = 0 := by simp [octet, List.getElem?_eq_none (Nat.le_of_not_lt past)]
    rw [word, none_] at read
    omega
  have first := Nat.lt_of_succ_lt inside
  have byte := frame[at_ + 1].hBounds
  simp only [UScalarTy.numBits] at byte
  simp only [word, octet, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem first, Option.map_some,
    Option.getD_some] at read
  rw [← List.map_drop, List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons inside]
  simp only [List.map_cons, List.take_succ_cons, List.take_zero, octet_]
  rw [show frame[at_].val = hi by omega, show frame[at_ + 1].val = lo by omega]

/-- The text reads an address where Link wrote its four octets. -/
theorem long_of_octets {frame : List U8} {at_ : Nat} {a : U32}
    (wrote : ((frame.map _root_.Link.ofWire).drop at_).take 4 = LinkLayerState.bytes4 a) : long frame at_ = a.val := by
  rw [LinkLayerState.bytes4, ← List.map_drop, ← List.map_take] at wrote
  have same := List.map_injective_iff.mpr ofWire_injective wrote
  have read (i : Nat) (small : i < 4) : frame[at_ + i]? = (Wire.beBytes 4 a.val)[i]? := by
    rw [← same, List.getElem?_take_of_lt small, List.getElem?_drop]
  have bound := a.hBounds
  simp only [UScalarTy.numBits] at bound
  have zero := read 0 (by omega)
  rw [Nat.add_zero] at zero
  simp only [long, word, octet, Nat.add_assoc, Nat.reduceAdd, zero, read 1 (by omega), read 2 (by omega),
    read 3 (by omega)]
  simp [Wire.beBytes, Wire.byte]
  omega

end StackAccept
