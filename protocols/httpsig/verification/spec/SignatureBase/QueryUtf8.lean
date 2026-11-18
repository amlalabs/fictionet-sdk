module

public import SignatureBase.Query

@[expose] public section

namespace SignatureBase

private theorem utf8_tail_forward (first : Nat) (needed : Nat) :
    ∀ position tail, position ≤ (utf8TailExtent first position needed tail).1 := by
  induction needed with
  | zero => intro position tail; exact Nat.le_refl _
  | succ needed ih =>
    intro position tail
    cases tail with
    | nil => exact Nat.le_refl _
    | cons byte rest =>
      rw [utf8TailExtent]
      split
      · exact Nat.le_trans (Nat.le_succ _) (ih (position + 1) rest)
      · exact Nat.le_refl _

private theorem decode_utf8_tail (first : Nat) (needed : Nat) (more : 0 < needed) :
    ∀ (position value : Nat) (tail : List UInt8), 1 ≤ position →
      let limit := if position = 1 then utf8ContinuationBounds first else (128, 191)
      let extent := utf8TailExtent first position needed tail
      ∃ char, decodeUtf8 tail (.continuation needed value limit.1 limit.2) =
          char :: decodeUtf8 (tail.drop (extent.1 - position)) .initial ∧
        (extent.2 = .replacement → char = '�') := by
  induction needed with
  | zero => omega
  | succ needed ih =>
    intro position value tail initial limit extent
    cases tail with
    | nil => exact ⟨'�', by simp [decodeUtf8], fun _ => rfl⟩
    | cons byte rest =>
      have checks : utf8Continuation first position byte.toNat =
          (decide (limit.1 ≤ byte.toNat) && decide (byte.toNat ≤ limit.2)) := by
        simp [utf8Continuation, limit]
      by_cases accepted : limit.1 ≤ byte.toNat ∧ byte.toNat ≤ limit.2
      · have tracked : utf8Continuation first position byte.toNat = true := by
          simp [checks, accepted.1, accepted.2]
        cases needed with
        | zero =>
          refine ⟨Char.ofNat (value * 64 + (byte.toNat - 128)), ?_, ?_⟩
          · simp [decodeUtf8, accepted, extent, utf8TailExtent, tracked]
          · simp [extent, utf8TailExtent, tracked]
        | succ needed =>
          let nextValue := value * 64 + (byte.toNat - 128)
          let nextExtent := utf8TailExtent first (position + 1) (needed + 1) rest
          have nextPosition : position + 1 ≠ 1 := by omega
          obtain ⟨char, run, replacement⟩ := ih (by omega) (position + 1) nextValue rest (by omega)
          simp only [nextPosition, ite_false] at run
          have forward : position + 1 ≤ nextExtent.1 := utf8_tail_forward first (needed + 1) _ _
          have split : nextExtent.1 - position = (nextExtent.1 - (position + 1)) + 1 := by omega
          have same : extent = nextExtent := by simp [extent, nextExtent, utf8TailExtent, tracked]
          refine ⟨char, ?_, ?_⟩
          · rw [same, split, List.drop_succ_cons]
            simpa [decodeUtf8, accepted, nextValue] using run
          · rw [same]
            exact replacement
      · have tracked : utf8Continuation first position byte.toNat = false := by
          simpa [checks] using accepted
        refine ⟨'�', ?_, fun _ => rfl⟩
        simp [decodeUtf8, accepted, extent, utf8TailExtent, tracked]

private theorem decode_utf8_pending (first : UInt8) (tail : List UInt8) (needed value : Nat)
    (positive : 0 < needed)
    (leading : utf8Lead first.toNat = (none, .continuation needed value
      (utf8ContinuationBounds first.toNat).1 (utf8ContinuationBounds first.toNat).2)) :
    let extent := utf8TailExtent first.toNat 1 needed tail
    ∃ char, decodeUtf8 (first :: tail) .initial =
        char :: decodeUtf8 ((first :: tail).drop extent.1) .initial ∧
      (extent.2 = .replacement → char = '�') := by
  intro extent
  obtain ⟨char, run, replacement⟩ := decode_utf8_tail first.toNat needed positive 1 value tail (by decide)
  have forward : 1 ≤ extent.1 := utf8_tail_forward _ _ _ _
  have split : extent.1 = (extent.1 - 1) + 1 := by omega
  refine ⟨char, ?_, replacement⟩
  rw [split, List.drop_succ_cons]
  simpa [decodeUtf8, leading] using run

/-- An extent corresponds to exactly the first UTF-8 decoding result.
    Malformed subsequences emit one replacement and preserve the remaining
    input, including the first non-continuation octet. -/
theorem decode_utf8_unit (first : UInt8) (tail : List UInt8) :
    let extent := utf8UnitExtent first tail
    ∃ char, decodeUtf8 (first :: tail) .initial =
        char :: decodeUtf8 ((first :: tail).drop extent.1) .initial ∧
      (extent.2 = .replacement → char = '�') := by
  by_cases ascii : first.toNat < 128
  · refine ⟨Char.ofNat first.toNat, ?_, ?_⟩
    · simp [decodeUtf8, utf8Lead, utf8UnitExtent, ascii]
    · simp [utf8UnitExtent, ascii]
  · by_cases two : 194 ≤ first.toNat ∧ first.toNat ≤ 223
    · simpa [utf8UnitExtent, ascii, two] using
        decode_utf8_pending first tail 1 (first.toNat - 192) (by decide) (by simp [utf8Lead, ascii, two])
    · by_cases three : 224 ≤ first.toNat ∧ first.toNat ≤ 239
      · simpa [utf8UnitExtent, ascii, two, three] using decode_utf8_pending first tail 2
          (first.toNat - 224) (by decide) (by simp [utf8Lead, ascii, two, three])
      · by_cases four : 240 ≤ first.toNat ∧ first.toNat ≤ 244
        · simpa [utf8UnitExtent, ascii, two, three, four] using decode_utf8_pending first tail 3
            (first.toNat - 240) (by decide) (by simp [utf8Lead, ascii, two, three, four])
        · refine ⟨'�', ?_, fun _ => rfl⟩
          simp [decodeUtf8, utf8Lead, utf8UnitExtent, ascii, two, three, four]

end SignatureBase
