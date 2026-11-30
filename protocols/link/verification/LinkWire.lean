import Link.Facts.Core

namespace LinkWire

open Aeneas.Std Wire

@[simp] theorem ofWire_nat (x : U8) : (Link.ofWire x).toNat = x.val := rfl
@[simp] theorem toWire_ofWire (x : U8) : Link.toWire (Link.ofWire x) = x := rfl
@[simp] theorem ofWire_toWire (x : UInt8) : Link.ofWire (Link.toWire x) = x := rfl
@[simp] theorem toWire_ofNat (n : Nat) : Link.toWire (UInt8.ofNat n) = byte n := rfl

def ip6 (n : Nat) : Link.Nd.Ip6 :=
  ⟨((beBytes 16 n).map Link.ofWire).toArray, by simp⟩

@[simp] theorem ip6_bytes (n : Nat) :
    (ip6 n).toList.map Link.toWire = beBytes 16 n := by
  change (((beBytes 16 n).map Link.ofWire).toArray.toList).map Link.toWire = _
  rw [List.toList_toArray, List.map_map]
  exact List.map_id _

theorem ip6_value (n : Nat) (h : n < 2 ^ 128) :
    beNat ((ip6 n).toList.map Link.toWire) = n := by
  rw [ip6_bytes, beNat_beBytes]
  exact Nat.mod_eq_of_lt h

theorem ip6_byte_val (n i : Nat) (hi : i < 16) :
    ((ip6 n)[i]).toNat = (n / 256 ^ (15 - i)) % 256 := by
  have hd := beBytes_getElem? 16 n i hi
  rw [List.getElem?_eq_getElem (by simp; omega)] at hd
  have he := Option.some.inj hd
  simp only [ip6, Vector.getElem_mk, List.getElem_toArray, List.getElem_map, ofWire_nat]
  rw [he, byte_val]

theorem ip6_injective {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    ip6 a = ip6 b ↔ a = b := by
  constructor
  · intro he
    have values := congrArg (fun p : Link.Nd.Ip6 => beNat (p.toList.map Link.toWire)) he
    simpa only [ip6_value a ha, ip6_value b hb] using values
  · exact congrArg ip6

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

theorem be8_slice (l : Bytes) (i : Nat) (hi : i < l.length) :
    beNat ((l.drop i).take 1) = Link.byteAt (l.map Link.ofWire) i := by
  rw [byteAt_map]
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.take, beNat, List.foldl, Nat.zero_mul, Nat.zero_add]
  simp [List.getD_eq_getElem?_getD, hi]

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

theorem be32_drop (l : Bytes) (i : Nat) :
    Link.be32At (l.map Link.ofWire) i =
      Link.be32At ((l.drop i).map Link.ofWire) 0 := by
  simp only [Link.be32At, byteAt_map, List.getD_eq_getElem?_getD,
    List.getElem?_drop, Nat.add_zero]

theorem be32_take (l : Bytes) (hl : 4 ≤ l.length) :
    beNat (l.take 4) = Link.be32At (l.map Link.ofWire) 0 := by
  simp only [Link.be32At, byteAt_map]
  match l, hl with
  | a :: b :: c :: d :: _, _ => simp [beNat]

theorem be32_slice (l : Bytes) (i : Nat) (hi : i + 4 ≤ l.length) :
    beNat ((l.drop i).take 4) = Link.be32At (l.map Link.ofWire) i := by
  rw [be32_drop]
  exact be32_take _ (by simp; omega)

theorem be32_first_byte (l : Bytes) (i : Nat) :
    Link.be32At (l.map Link.ofWire) i / 16777216 =
      Link.byteAt (l.map Link.ofWire) i := by
  have bound (j : Nat) : Link.byteAt (l.map Link.ofWire) j < 256 := by
    rw [byteAt_map]
    scalar_tac
  have h1 := bound (i + 1)
  have h2 := bound (i + 2)
  have h3 := bound (i + 3)
  unfold Link.be32At
  omega

end LinkWire
