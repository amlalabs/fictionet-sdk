import IpLayer.Lemmas.V4.Reasm.Ipv4RejoinEqReassembledEcn4

/-! # The header of a rejoined IPv4 datagram, octet by octet -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV4

variable {raw hdr body : Bytes}

private theorem overwrite_getElem? {l x : Bytes} {off i : Nat} (fits : off + x.length ≤ l.length)
    (outside : i < off ∨ off + x.length ≤ i) : (overwrite l off x)[i]? = l[i]? := by
  unfold overwrite
  rcases outside with before | after
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt before]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1
    simp; omega

theorem withChecksum_length (long : 12 ≤ raw.length) : (withChecksum raw 10).length = raw.length := by
  simp [withChecksum, overwrite, natBytes]; omega

/-- The checksum changes no octet but its own two. -/
theorem withChecksum_getElem? (long : 12 ≤ raw.length) {i : Nat} (other : i ≠ 10 ∧ i ≠ 11) :
    (withChecksum raw 10)[i]? = raw[i]? := by
  have zeroed : (overwrite raw 10 [0, 0]).length = raw.length := by simp [overwrite]; omega
  unfold withChecksum
  rw [overwrite_getElem? (by simp [natBytes, zeroed]; omega) (by simp [natBytes]; omega),
    overwrite_getElem? (by simp; omega) (by simp; omega)]

theorem reassembledEcn4_eq (long : 12 ≤ hdr.length) (n code : Nat) :
    reassembledEcn4 hdr n code = withChecksum (((((hdr.set 2 (UInt8.ofNat ((hdr.length + n) / 256))).set 3
      (UInt8.ofNat (hdr.length + n))).set 6 (UInt8.ofNat (byteAt hdr 6 / 64 * 64))).set 7 0).set 1
        (UInt8.ofNat (byteAt hdr 1 / 4 * 4 + code))) 10 :=
  withChecksum_set1 _ _ (by simpa using long)

theorem reassembledEcn4_length (long : 12 ≤ hdr.length) (n code : Nat) :
    (reassembledEcn4 hdr n code).length = hdr.length := by
  rw [reassembledEcn4_eq long, withChecksum_length (by simpa using long)]
  simp

/-- Rejoining changes only the TOS, the total length, the fragment fields and the checksum. -/
theorem byteAt_reassembledEcn4 (long : 12 ≤ hdr.length) (n code : Nat) {i : Nat} (inside : i < hdr.length)
    (other : i ∉ [1, 2, 3, 6, 7, 10, 11]) :
    byteAt (reassembledEcn4 hdr n code ++ body) i = byteAt hdr i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  unfold byteAt
  rw [List.getElem?_append_left (by rwa [reassembledEcn4_length long]), reassembledEcn4_eq long,
    withChecksum_getElem? (by simpa using long) (by omega)]
  simp [List.getElem?_set_ne, other, Ne.symm]

end IpLayerV4
