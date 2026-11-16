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

end LinkWire
