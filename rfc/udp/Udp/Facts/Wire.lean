import Udp.Facts.ProtoSpec
import Udp.Spec.Wire

section

namespace Udp.Work
theorem sumWords_eq (b : Wire.Bytes) :
    (sumWords b).1 = (Wire.words16 b).sum ∧ (sumWords b).2 = b.length := by
  fun_induction sumWords b with
  | case1 => simp [Wire.words16]
  | case2 a => simp [Wire.words16]
  | case3 a b rest r ih =>
    change a.val * 256 + b.val + (sumWords rest).1 = _ ∧
      2 + (sumWords rest).2 = _
    rw [ih.1, ih.2]
    constructor
    · simp [Wire.words16]
    · simp only [List.length_cons]; omega

theorem wordSum_bound (b : Wire.Bytes) : (sumWords b).1 ≤ 65535 * b.length := by
  fun_induction sumWords b with
  | case1 => simp
  | case2 a =>
    have : a.val < 256 := by have := a.hmax; scalar_tac
    simp only [List.length_cons, List.length_nil]
    omega
  | case3 a b rest r ih =>
    have : a.val < 256 := by have := a.hmax; scalar_tac
    have : b.val < 256 := by have := b.hmax; scalar_tac
    change a.val * 256 + b.val + (sumWords rest).1 ≤ _
    simp only [List.length_cons]
    omega

theorem foldCount_bound (n : Nat) : foldCount n ≤ n / 65535 + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [foldCount]
    split
    · omega
    · rename_i hn
      have dec : n % 65536 + n / 65536 < n := by omega
      have := ih _ dec
      omega

theorem checksum_eq (b : Wire.Bytes) : (checksum b).1 = Wire.internetChecksum b := by
  simp [checksum, (sumWords_eq b).1, Wire.internetChecksum, Wire.onesSum]

theorem checksum_bound (b : Wire.Bytes) : (checksum b).2 ≤ 2 * b.length + 2 := by
  have hf := foldCount_bound (sumWords b).1
  have hs := wordSum_bound b
  simp only [checksum, (sumWords_eq b).2]
  omega

theorem pseudoHeader_length (a : IpAddrs) (n : Nat) : (pseudoHeader a n).length ≤ 40 := by
  cases a <;> simp_all [pseudoHeader]

theorem zeroChecksumField_length (b : Bytes) : (zeroChecksumField b).length ≤ b.length + 2 := by
  simp only [zeroChecksumField, List.length_append, List.length_cons, List.length_nil,
    List.length_take, List.length_drop]
  omega

theorem computed_eq (a : IpAddrs) (b : Bytes) : (computed a b).1 = computedChecksum a b :=
  checksum_eq _

theorem computed_bound (a : IpAddrs) (b : Bytes) :
    (computed a b).2 ≤ 8 * b.length + 234 := by
  have hp := pseudoHeader_length a b.length
  have hz := zeroChecksumField_length b
  have hc := checksum_bound (toWire (pseudoHeader a b.length ++ zeroChecksumField b))
  have len : (toWire (pseudoHeader a b.length ++ zeroChecksumField b)).length =
      (pseudoHeader a b.length).length + (zeroChecksumField b).length := by
    simp [toWire]
  rw [len] at hc
  simp only [computed, List.length_append]
  omega

theorem decode_bound (b : Bytes) : (decode b).1 = decodeHeader b ∧ (decode b).2 ≤ 9 := by
  exact ⟨rfl, by simp only [decode, headerLen]; omega⟩

end Udp.Work

end
