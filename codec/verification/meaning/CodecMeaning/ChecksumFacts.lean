import WirePrelude

open Aeneas.Std

namespace Wire

theorem words16_pad_zero : ∀ (bytes : Bytes), bytes.length % 2 ≠ 0 →
    words16 (bytes ++ [0#u8]) = words16 bytes
  | [], h => by simp at h
  | [a], _ => by simp [words16]
  | a :: b :: bytes, h => by
    have htail : bytes.length % 2 ≠ 0 := by
      simp only [List.length_cons] at h
      omega
    simpa only [List.cons_append, words16, List.cons.injEq, true_and] using
      words16_pad_zero bytes htail

theorem words16_padded (bytes : Bytes) :
    words16 (bytes ++ (if bytes.length % 2 = 0 then [] else [0#u8])) = words16 bytes := by
  split_ifs with h
  · simp
  · exact words16_pad_zero bytes h

theorem padded_even (bytes : Bytes) :
    (bytes ++ (if bytes.length % 2 = 0 then [] else [0#u8])).length % 2 = 0 := by
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-- Whole checksum words can be placed before or after the data. Padding
keeps the final partial data word from changing the following word. -/
theorem checksum_words_after_data (head data tail : Bytes)
    (hh : head.length % 2 = 0) (ht : tail.length % 2 = 0) :
    onesSum (head ++ data ++ (if data.length % 2 = 0 then [] else [0#u8]) ++ tail) =
      onesSum (head ++ tail ++ data) := by
  have shape : head ++ data ++ (if data.length % 2 = 0 then [] else [0#u8]) ++ tail =
      head ++ ((data ++ (if data.length % 2 = 0 then [] else [0#u8])) ++ tail) := by
    simp only [List.append_assoc]
  rw [shape, List.append_assoc head tail data]
  simp only [onesSum, words16_sum_append head _ hh]
  rw [words16_sum_append _ tail (padded_even data), words16_padded,
    words16_sum_append tail data ht]
  congr 1
  omega

/-- The zero word in an IPv6 pseudo-header has no checksum effect; its
protocol and length words may be accumulated on either side of the data. -/
theorem checksum_pseudo_order (addresses data lengthBytes : Bytes)
    (ha : addresses.length % 2 = 0) (hl : lengthBytes.length % 2 = 0) :
    onesSum ((addresses ++ [0#u8, 58#u8]) ++ data ++
        (if data.length % 2 = 0 then [] else [0#u8]) ++ lengthBytes) =
      onesSum (addresses ++ lengthBytes ++ [0#u8, 0#u8, 0#u8, 58#u8] ++ data) := by
  have hh : (addresses ++ [0#u8, 58#u8]).length % 2 = 0 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [checksum_words_after_data _ _ _ hh hl]
  simp only [List.append_assoc, onesSum, words16_sum_append addresses _ ha,
    List.cons_append, List.nil_append, words16, List.sum_cons,
    words16_sum_append lengthBytes _ hl]
  congr 1
  simp
  omega

#print axioms words16_pad_zero
#print axioms words16_padded
#print axioms padded_even
#print axioms checksum_words_after_data
#print axioms checksum_pseudo_order

end Wire
