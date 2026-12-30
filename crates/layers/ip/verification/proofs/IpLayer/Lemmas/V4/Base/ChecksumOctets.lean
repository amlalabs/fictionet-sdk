import IpLayer.Top.HostMessage

/-! # What a checksum leaves of the octets, and what a cut leaves of an ICMPv4 message -/

open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerTop

/-- A checksum changes only its own two octets. -/
theorem byteAt_withChecksum {m : List UInt8} (at_ i : Nat) (long : at_ + 2 ≤ m.length)
    (other : i < at_ ∨ at_ + 2 ≤ i) : byteAt (withChecksum m at_) i = byteAt m i := by
  have one : ∀ (b v : List UInt8), at_ + 2 ≤ b.length → v.length = 2 → (overwrite b at_ v)[i]? = b[i]? := by
    intro b v fits two
    unfold overwrite
    rcases other with before | after
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt before]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1; simp; omega
  have size : (overwrite m at_ [0, 0]).length = m.length := by simp [overwrite]; omega
  unfold byteAt withChecksum
  dsimp only
  rw [one _ _ (by omega) (by simp [natBytes]), one m _ long rfl]

/-- The start of a message of the host, with a new checksum, is one as well. -/
theorem OwnMessage4.cut {message : List UInt8} (own : OwnMessage4 message) {most : Nat}
    (long : 4 ≤ (message.take most).length) : OwnMessage4 (withChecksum (message.take most) 2) := by
  have same {i : Nat} (first : i < 2) : byteAt (withChecksum (message.take most) 2) i = byteAt message i := by
    rw [byteAt_withChecksum 2 i long (.inl first)]
    rw [List.length_take] at long
    unfold byteAt
    rw [List.getElem?_take_of_lt (by omega)]
  unfold OwnMessage4
  rwa [same (by omega), same (by omega)]

end IpLayerTop
