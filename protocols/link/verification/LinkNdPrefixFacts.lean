import LinkWire

namespace LinkNdPrefixFacts

open LinkWire

theorem maskPrefix_bit (address : Link.Nd.Ip6) (length : Nat)
    (j : Fin 16) (k : Nat) (small : k < 8) :
    ((Link.Nd.maskPrefix address length)[j]).toNat.testBit k =
      ((address[j]).toNat.testBit k && decide (8 * j.val + 7 - k < length)) := by
  let keep := if length ≥ 8 * (j.val + 1) then 8 else
    if length ≤ 8 * j.val then 0 else length - 8 * j.val
  change ((Link.Nd.maskPrefix address length)[j.val]).toNat.testBit k = _
  simp only [Link.Nd.maskPrefix, Vector.getElem_ofFn, UInt8.toNat_ofNat']
  change Nat.testBit (((address[j]).toNat / 2 ^ (8 - keep) * 2 ^ (8 - keep)) % 2 ^ 8) k = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  simp only [small, decide_true, Bool.true_and]
  by_cases retained : 8 - keep ≤ k
  · have index : k - (8 - keep) + (8 - keep) = k := Nat.sub_add_cancel retained
    have selected : 8 * j.val + 7 - k < length := by
      dsimp only [keep] at retained
      split_ifs at retained <;> omega
    simp [retained, index, selected]
  · have unselected : ¬ 8 * j.val + 7 - k < length := by
      dsimp only [keep] at retained
      split_ifs at retained <;> omega
    simp [retained, unselected]

theorem ip6_bit (n : Nat) (j : Fin 16) (k : Nat) (small : k < 8) :
    ((ip6 n)[j]).toNat.testBit k = n.testBit (8 * (15 - j.val) + k) := by
  change ((ip6 n)[j.val]).toNat.testBit k = _
  rw [ip6_byte_val n j.val j.isLt]
  have power : (256 : Nat) ^ (15 - j.val) = 2 ^ (8 * (15 - j.val)) := by
    simpa using (pow_mul (2 : Nat) 8 (15 - j.val)).symm
  rw [power]
  change Nat.testBit ((n / 2 ^ (8 * (15 - j.val))) % 2 ^ 8) k = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [small, Nat.add_comm]

theorem byte_high_bits (value : UInt8) (k : Nat) (large : 8 ≤ k) :
    value.toNat.testBit k = false := by
  apply Nat.testBit_lt_two_pow
  have power : (2 : Nat) ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) large
  exact (UInt8.toNat_lt_size value).trans_le power

/-- RFC 4861 section 4.6.2's bytewise prefix interpretation equals clearing
the low bits of the corresponding network-order integer. -/
theorem maskPrefix_ip6 (n length : Nat) (valid : length ≤ 128) :
    Link.Nd.maskPrefix (ip6 n) length =
      ip6 (n &&& (((2 ^ 128 - 1) <<< (128 - length)) % 2 ^ 128)) := by
  apply Vector.ext
  intro position inRange
  let j : Fin 16 := ⟨position, inRange⟩
  change (Link.Nd.maskPrefix (ip6 n) length)[j] =
    (ip6 (n &&& (((2 ^ 128 - 1) <<< (128 - length)) % 2 ^ 128)))[j]
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases small : k < 8
  · rw [maskPrefix_bit _ _ j k small, ip6_bit n j k small,
      ip6_bit _ j k small]
    rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one]
    have bound : 8 * (15 - j.val) + k < 128 := by omega
    have below : 8 * (15 - j.val) + k - (128 - length) < 128 := by omega
    have selected : 128 - length ≤ 8 * (15 - j.val) + k ↔
        8 * j.val + 7 - k < length := by omega
    simp [bound, below, selected]
  · rw [byte_high_bits _ k (by omega), byte_high_bits _ k (by omega)]

#print axioms maskPrefix_ip6

end LinkNdPrefixFacts
