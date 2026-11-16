import LinkProtoSpec

namespace LinkWire

open Aeneas.Std Wire

@[simp] theorem ofWire_nat (x : U8) : (Link.ofWire x).toNat = x.val := rfl
@[simp] theorem toWire_ofWire (x : U8) : Link.toWire (Link.ofWire x) = x := rfl
@[simp] theorem ofWire_toWire (x : UInt8) : Link.ofWire (Link.toWire x) = x := rfl
@[simp] theorem toWire_ofNat (n : Nat) : Link.toWire (UInt8.ofNat n) = byte n := rfl

theorem arp_bytes (p : Link.Arp.Packet) :
    (Link.Arp.bytes p).map Link.toWire =
      beBytes 2 p.hrd ++ (beBytes 2 p.pro ++
        (beBytes 1 p.sha.length ++ (beBytes 1 p.spa.length ++
          (beBytes 2 p.op ++ (p.sha.map Link.toWire ++
            (p.spa.map Link.toWire ++ (p.tha.map Link.toWire ++ p.tpa.map Link.toWire))))))) := by
  simp [Link.Arp.bytes, Link.u16, List.append_assoc, beBytes]

theorem byteAt_map (l : Bytes) (i : Nat) :
    Link.byteAt (l.map Link.ofWire) i = (l.getD i 0#u8).val := by
  simp only [Link.byteAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem be16_drop (l : Bytes) (i : Nat) :
    Link.be16At (l.map Link.ofWire) i = Link.be16At ((l.drop i).map Link.ofWire) 0 := by
  simp only [Link.be16At, byteAt_map, List.getD_eq_getElem?_getD,
    List.getElem?_drop, Nat.add_zero]

theorem be16_take (l : Bytes) (hl : 2 ≤ l.length) :
    beNat (l.take 2) = Link.be16At (l.map Link.ofWire) 0 := by
  simp only [Link.be16At, byteAt_map]
  match l, hl with
  | a :: b :: _, _ => simp [beNat]

theorem be16_slice (l : Bytes) (i : Nat) (hi : i + 2 ≤ l.length) :
    beNat ((l.drop i).take 2) = Link.be16At (l.map Link.ofWire) i := by
  rw [be16_drop]
  exact be16_take _ (by simp; omega)

end LinkWire
