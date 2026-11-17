module

public import Http1ChunkLineFacts

@[expose] public section

namespace Http1FieldValueFacts

open Http1Spec

/-- RFC 9110 5.5: raw field values contain field-vchar and optional
whitespace. This is the rejecting control-character profile; trimming and
obs-fold replacement belong to the enclosing field-line reader. -/
def rawByte (x : Http1Spec.Byte) : Bool := isFieldVchar x || isWsp x

/-- The exact end of a run in the existing RFC field byte grammar. -/
def Prefix (s : Bytes) (n : Nat) : Prop :=
  n = (s.takeWhile rawByte).length

/-- The accepted prefix satisfies the grammar; if there is a next octet,
it is the first one outside that grammar. -/
theorem prefix_boundary {s : Bytes} {n : Nat} (h : Prefix s n) :
    n ≤ s.length ∧ star (oneOf rawByte) (s.take n) ∧
      ∀ x, s[n]? = some x → rawByte x = false := by
  obtain rfl := h
  induction s with
  | nil => exact ⟨by simp, ⟨0, rfl⟩, by simp⟩
  | cons x xs ih =>
    cases hx : rawByte x with
    | false =>
      simp only [List.takeWhile_cons, hx, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.take_zero]
      refine ⟨by simp, ⟨0, rfl⟩, ?_⟩
      intro y hy
      have he : x = y := by simpa using hy
      simpa [← he] using hx
    | true =>
      simp only [List.takeWhile_cons, hx, ↓reduceIte, List.length_cons,
        List.take_succ_cons, List.getElem?_cons_succ]
      refine ⟨by omega, ?_, ih.2.2⟩
      apply Http1ChunkLineFacts.all_iff_star rawByte _ |>.mpr
      have hall := Http1ChunkLineFacts.all_iff_star rawByte _ |>.mp ih.2.1
      simpa [hx] using hall

theorem raw_cr : rawByte bCR = false := by decide
theorem raw_lf : rawByte bLF = false := by decide
theorem raw_nul : rawByte bNUL = false := by decide
theorem raw_htab : rawByte bHTAB = true := by decide
theorem raw_obs (x : Http1Spec.Byte) (h : isObsText x = true) : rawByte x = true := by
  simp [rawByte, isFieldVchar, h]

#print axioms prefix_boundary
#print axioms raw_obs

end Http1FieldValueFacts
