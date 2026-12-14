import Http1ProtoSpec
import Http1ProtoSpec.Tail3
import HttpSemantics.Spec.Framing

/-! RFC 9110 8.6: the HTTP/1 decimal grammar has the shared HTTP meaning.
The older HTTP/1 spec uses UInt8 while the shared prelude uses Aeneas U8.
The conversion preserves every octet and does no parsing or normalization. -/

namespace Http1Spec.Shared

def octet (b : Byte) : Wire.Byte := Wire.byte b.toNat

def bytes (s : Bytes) : Wire.Bytes := s.map octet

theorem octet_value (b : Byte) : (octet b).val = b.toNat := by
  rw [octet, Wire.byte_val]
  exact Nat.mod_eq_of_lt (UInt8.toNat_lt_size b)

theorem octet_injective : Function.Injective octet := by
  intro a b h
  apply UInt8.toNat_inj.mp
  simpa only [octet_value] using congrArg (fun b : Wire.Byte => b.val) h

theorem bytes_append (a b : Bytes) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp [bytes]

theorem bytes_injective : Function.Injective bytes := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hb, hs⟩ := List.cons.inj h
      have := octet_injective hb
      subst y
      have := ih hs
      subst ys
      rfl

theorem digit_agrees (b : Byte) : HttpSemantics.digit (octet b) = isDigit b := by
  simp [HttpSemantics.digit, octet_value, isDigit, UInt8.le_iff_toNat_le]

theorem decimal_fold (s : Bytes) (n : Nat) :
    (bytes s).foldl (fun n b => 10 * n + (b.val - 48)) n =
      s.foldl (fun n b => n * 10 + digitVal b) n := by
  induction s generalizing n with
  | nil => rfl
  | cons b s ih =>
    simpa only [bytes, List.map_cons, List.foldl_cons, octet_value, digitVal,
      Nat.mul_comm 10] using ih (n * 10 + digitVal b)

theorem numeral_iff (s : Bytes) : contentLengthValue s ↔ s ≠ [] ∧ s.all isDigit = true := by
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨?_, rep_oneOf_all isDigit n s h⟩
    intro he
    subst s
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, rest, he, ⟨b, rfl, _⟩, _⟩ := h
      cases he
  · rintro ⟨hne, hd⟩
    exact repMin1_oneOf isDigit s hne hd

theorem decimal_agrees (s : Bytes) (n : Nat) :
    HttpSemantics.decimal (bytes s) = some n ↔ contentLengthValue s ∧ n = decValue s := by
  classical
  have hg : (!(bytes s).isEmpty && (bytes s).all HttpSemantics.digit) = true ↔
      contentLengthValue s := by
    simp [bytes, List.all_map, Function.comp_def, digit_agrees, numeral_iff]
  simp only [HttpSemantics.decimal, decimal_fold]
  by_cases h : contentLengthValue s
  · rw [hg.mpr h]
    simp [decValue, h, eq_comm]
  · have hf : (!(bytes s).isEmpty && (bytes s).all HttpSemantics.digit) = false := by
      exact Bool.eq_false_iff.mpr (fun hh => h (hg.mp hh))
    simp [hf, h]

/-- RFC 9110 8.6: leading zeroes do not change the mathematical length. -/
theorem leading_zeroes_exact :
    HttpSemantics.decimal (bytes (str "00000000000000000000000042")) = some 42 := by
  exact (decimal_agrees _ _).mpr
    ⟨repMin1_oneOf _ _ (by decide) (by decide), by decide⟩

/-- RFC 9110 8.6: a numeral beyond u64 is still syntactically valid and exact. -/
theorem beyond_word_exact :
    HttpSemantics.decimal (bytes (str "18446744073709551616")) = some 18446744073709551616 := by
  exact (decimal_agrees _ _).mpr
    ⟨repMin1_oneOf _ _ (by decide) (by decide), by decide⟩

/-- RFC 9110 2.3 and 8.6: bounded processing reports capacity separately. -/
theorem beyond_capacity :
    HttpSemantics.ParseLength (some 65536) (.value 18446744073709551616) .exceedsCapacity ∧
    ¬ HttpSemantics.ParseLength (some 65536) (.value 18446744073709551616) .invalid := by
  simp [HttpSemantics.ParseLength]

/-- RFC 9110 8.6: empty, signed, whitespace-bearing and list spellings are not
single decimal numerals. HTTP/1 list recovery remains its separate grammar. -/
theorem invalid_decimal_spellings :
    ∀ s ∈ [str "", str "+42", str "4 2", str "42,42", [bNUL]],
      HttpSemantics.decimal (bytes s) = none := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms octet_injective
#print axioms bytes_injective
#print axioms decimal_agrees
#print axioms leading_zeroes_exact
#print axioms beyond_word_exact
#print axioms beyond_capacity
#print axioms invalid_decimal_spellings

end Http1Spec.Shared
