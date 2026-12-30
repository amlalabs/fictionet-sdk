import Ip.Spec.WireSpec

/-! # Octets written over others leave those outside them -/

namespace FictionetSpec.Ip.Witness

theorem overwrite_length {b v : Bytes} {off : Nat} (fits : off + v.length ≤ b.length) : (overwrite b off v).length = b.length := by
  simp [overwrite]; omega

theorem overwrite_outside {b v : Bytes} {off k : Nat} (fits : off + v.length ≤ b.length) (clear : k < off ∨ off + v.length ≤ k) :
    (overwrite b off v)[k]? = b[k]? := by
  unfold overwrite
  rcases clear with before | after
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt before]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1
    simp
    omega

end FictionetSpec.Ip.Witness
