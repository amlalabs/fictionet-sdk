import IpLayer.Lemmas.Wire

/-! # The addresses of an IPv6 packet, as octets and as numbers -/

open IpLayerWire FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

theorem slice_natBytes16 (P : List UInt8) (a : Nat) (h : a + 16 ≤ P.length) :
    slice P a 16 = natBytes 16 (beNat P a 16) := by
  have hl : (slice P a 16).length = 16 := by simp [slice]; omega
  have hbe : beNat (slice P a 16) 0 16 = beNat P a 16 := by
    unfold beNat
    apply List.foldl_ext
    intro acc k hk
    have hk' := List.mem_range.mp hk
    have hb : byteAt (slice P a 16) k = byteAt P (a + k) := by
      unfold byteAt slice
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [Nat.zero_add, hb]
  rw [← hbe]
  exact (beNat_of_wire_length (slice P a 16) 16 hl).symm

theorem source6_eq (P : List UInt8) (h : 40 ≤ P.length) :
    source6 P = natBytes 16 (v6Src P) :=
  slice_natBytes16 P 8 (by omega)

theorem destination6_eq (P : List UInt8) (h : 40 ≤ P.length) :
    destination6 P = natBytes 16 (v6Dst P) :=
  slice_natBytes16 P 24 (by omega)

/-- The two readings of the traffic class agree where it is zero. -/
theorem trafficClass6_of_v6TrafficClass_zero (b : Bytes) (htc : v6TrafficClass b = 0) :
    trafficClass6 b = 0 := by
  unfold trafficClass6
  unfold v6TrafficClass be16 at htc
  have hbe : beNat b 0 2 = byteAt b 0 * 256 + byteAt b 1 := by simp [beNat, List.range_succ]
  rw [hbe] at htc
  have h0 : byteAt b 0 < 256 := by unfold byteAt; cases b[0]? with | none => simp | some x => simpa using x.toNat_lt
  have h1 : byteAt b 1 < 256 := by unfold byteAt; cases b[1]? with | none => simp | some x => simpa using x.toNat_lt
  omega

end IpLayerV6
