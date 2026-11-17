import Http3EngineSpec.SatisfiableCodec

namespace Qpack.Satisfiable

/-- Canonical representation encodings preserve their unread suffix under
one common decoder limit. This supplies a protocol body for retained syntax. -/
theorem rep_reads_suffix (r : Rep) (maximum : Nat) (bound : repSize r ≤ maximum) (rest : Bytes) :
    parseRep (wide maximum) (repBytes r ++ rest) = .ok (r, rest) := by
  cases r with
  | indexed ref =>
    cases ref with
    | static i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 6 0xC0 i (by decide) (by decide) maximum (by simpa only [repSize] using bound) .fieldIndex rest
      simp only [repBytes, enc, List.cons_append]
      unfold parseRep
      simp only [show b0.toNat ≥ 0x80 by omega, ite_true, read, show b0.toNat / 0x40 % 2 = 1 by omega]
      simp
    | relative i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 6 0x80 i (by decide) (by decide) maximum (by simpa only [repSize] using bound) .fieldIndex rest
      simp only [repBytes, enc, List.cons_append]
      unfold parseRep
      simp only [show b0.toNat ≥ 0x80 by omega, ite_true, read, show b0.toNat / 0x40 % 2 = 0 by omega]
      simp
    | postBase i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 4 0x10 i (by decide) (by decide) maximum (by simpa only [repSize] using bound) .fieldIndex rest
      simp only [repBytes, enc, List.cons_append]
      unfold parseRep
      simp only [show ¬ b0.toNat ≥ 0x80 by omega, show ¬ b0.toNat ≥ 0x40 by omega,
        show ¬ b0.toNat ≥ 0x20 by omega, show b0.toNat ≥ 0x10 by omega, ite_true, ite_false, read]
  | literalRef never ref value =>
    cases ref with
    | static i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 4 (if never then 0x70 else 0x50) i (by cases never <;> decide)
          (by cases never <;> decide) maximum (by simp only [repSize] at bound; omega) .fieldIndex
          (strEncode 8 0 false value ++ rest)
      simp only [repBytes, enc, List.append_assoc, List.cons_append]
      unfold parseRep
      have flags : b0.toNat / 0x10 % 2 = 1 ∧ (b0.toNat / 0x20 % 2 == 1) = never := by
        cases never <;> simp at lo hi <;> simp <;> omega
      simp only [show ¬ b0.toNat ≥ 0x80 by cases never <;> simp at hi <;> omega,
        show b0.toNat ≥ 0x40 by cases never <;> simp at lo <;> omega, ite_true, ite_false, read,
        readStr8_wide value maximum (by simp only [repSize] at bound; omega) rest, flags.1, flags.2]
      simp
    | relative i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 4 (if never then 0x60 else 0x40) i (by cases never <;> decide)
          (by cases never <;> decide) maximum (by simp only [repSize] at bound; omega) .fieldIndex
          (strEncode 8 0 false value ++ rest)
      simp only [repBytes, enc, List.append_assoc, List.cons_append]
      unfold parseRep
      have flags : b0.toNat / 0x10 % 2 = 0 ∧ (b0.toNat / 0x20 % 2 == 1) = never := by
        cases never <;> simp at lo hi <;> simp <;> omega
      simp only [show ¬ b0.toNat ≥ 0x80 by cases never <;> simp at hi <;> omega,
        show b0.toNat ≥ 0x40 by cases never <;> simp at lo <;> omega, ite_true, ite_false, read,
        readStr8_wide value maximum (by simp only [repSize] at bound; omega) rest, flags.1, flags.2]
      simp
    | postBase i =>
      obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
        readInt_wide 3 (if never then 0x08 else 0) i (by cases never <;> decide)
          (by cases never <;> decide) maximum (by simp only [repSize] at bound; omega) .fieldIndex
          (strEncode 8 0 false value ++ rest)
      simp only [repBytes, enc, List.append_assoc, List.cons_append]
      unfold parseRep
      have flag : (b0.toNat / 0x08 % 2 == 1) = never := by
        cases never <;> simp at lo hi <;> simp <;> omega
      have low : b0.toNat < 0x10 := by cases never <;> simp at hi <;> omega
      simp only [show ¬ b0.toNat ≥ 0x80 by omega, show ¬ b0.toNat ≥ 0x40 by omega,
        show ¬ b0.toNat ≥ 0x20 by omega, show ¬ b0.toNat ≥ 0x10 by omega, ite_false, read,
        readStr8_wide value maximum (by simp only [repSize] at bound; omega) rest, flag]
  | literal never name value =>
    obtain ⟨b0, r0, enc, lo, hi, read⟩ :=
      readStr_wide 4 (if never then 0x30 else 0x20) name (by cases never <;> decide)
        (by cases never <;> decide) (by cases never <;> decide) maximum
        (by simp only [repSize] at bound; omega) (strEncode 8 0 false value ++ rest)
    simp only [repBytes, enc, List.append_assoc, List.cons_append]
    unfold parseRep
    have flag : (b0.toNat / 0x10 % 2 == 1) = never := by
      cases never <;> simp at lo hi <;> simp <;> omega
    simp only [show ¬ b0.toNat ≥ 0x80 by cases never <;> simp at hi <;> omega,
      show ¬ b0.toNat ≥ 0x40 by cases never <;> simp at hi <;> omega,
      show b0.toNat ≥ 0x20 by cases never <;> simp at lo <;> omega, ite_true, ite_false, read,
      readStr8_wide value maximum (by simp only [repSize] at bound; omega) rest, flag]

theorem rep_bytes_nonempty (rep : Rep) : repBytes rep ≠ [] := by
  intro empty
  have parsed := rep_reads rep
  rw [empty] at parsed
  cases parsed

theorem reps_bytes_length (lines : List Rep) : lines.length ≤ (repsBytes lines).length := by
  induction lines with
  | nil => exact Nat.le_refl _
  | cons rep rest ih =>
    have positive : 0 < (repBytes rep).length := by
      cases encoded : repBytes rep with
      | nil => exact False.elim (rep_bytes_nonempty rep encoded)
      | cons first tail => simp
    simp only [repsBytes, List.length_append, List.length_cons]
    omega

theorem reps_read_aux (maximum : Nat) (lines : List Rep) (fuel : Nat)
    (bounded : ∀ rep ∈ lines, repSize rep ≤ maximum) (enough : lines.length ≤ fuel) :
    Interface.readRepsAux (wide maximum) fuel (repsBytes lines) = .ok lines := by
  induction lines generalizing fuel with
  | nil => simp [repsBytes, Interface.readRepsAux]
  | cons rep rest ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have head := rep_reads_suffix rep maximum (bounded rep (by simp)) (repsBytes rest)
      cases encoded : repBytes rep with
      | nil => exact False.elim (rep_bytes_nonempty rep encoded)
      | cons first tail =>
        rw [encoded, List.cons_append] at head
        simp only [repsBytes, encoded, List.cons_append, Interface.readRepsAux, head]
        rw [ih fuel (fun item member => bounded item (by simp [member])) (by simpa using enough)]

def repsLimit : List Rep → Nat
  | [] => 0
  | rep :: rest => max (repSize rep) (repsLimit rest)

theorem reps_limit_bound (lines : List Rep) : ∀ rep ∈ lines, repSize rep ≤ repsLimit lines := by
  induction lines with
  | nil => simp
  | cons first rest ih =>
    intro rep member
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih rep member) (Nat.le_max_right _ _)

/-- Every retained representation list has a whole-body parse under one
decoder limit. This is used for internal resumption, not to replace the actual
source octets of a newly consumed peer event. -/
theorem reps_read_body (lines : List Rep) :
    Interface.readReps (wide (repsLimit lines)) (repsBytes lines) = .ok lines :=
  reps_read_aux _ lines _ (reps_limit_bound lines) (reps_bytes_length lines)

#print axioms rep_reads_suffix
#print axioms reps_read_body

end Qpack.Satisfiable
