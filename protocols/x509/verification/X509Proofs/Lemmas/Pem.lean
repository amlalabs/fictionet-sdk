import X509Proofs.Effect.Pem
import X509.Facts.PemPart

/-!
# The translated PEM label check meets RFC 7468

`x509::valid_label` is what `PemBlock::emitter` checks before it writes a
label into the boundaries. The theorem below says it accepts exactly the
labels of the RFC 7468 section 3 grammar (`X509Spec.Pem.Label`).
-/

open Aeneas Aeneas.Std Result fictionet_proto_x509 X509Spec.Pem
open X509Proofs.Effect

set_option linter.unusedSimpArgs false

namespace X509CodecPem

/-- A hyphen-minus or space, which may join two label characters. -/
def joins (c : UInt8) : Bool := isJoinByte c

/-- The automaton the Rust loop runs over the label: `s` holds at the start
and right after a joining character. -/
def run : Bool → List UInt8 → Bool
  | s, [] => !s
  | s, c :: r =>
    if decide (LabelChar c) then run false r else if joins c && !s then run true r else false

theorem run_cons (s : Bool) (c : UInt8) (r : List UInt8) :
    run s (c :: r) =
      if decide (LabelChar c) then run false r else if joins c && !s then run true r else false :=
  rfl

theorem labelTail_cons_cons (c d : UInt8) (rest : List UInt8) :
    labelTail (c :: d :: rest) =
      ((decide (LabelChar c) && labelTail (d :: rest)) ||
        (joins c && decide (LabelChar d) && labelTail rest)) :=
  rfl

theorem joins_not_label (c : UInt8) (h : joins c = true) : ¬ LabelChar c := by
  simp only [joins, isJoinByte, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> subst h <;> decide

theorem run_true_cons (c : UInt8) (r : List UInt8) :
    run true (c :: r) = (decide (LabelChar c) && run false r) := by
  by_cases h : LabelChar c <;> simp [run, h]

theorem run_false : ∀ r : List UInt8, run false r = labelTail r
  | [] => rfl
  | [c] => by
    by_cases h : LabelChar c <;> simp [run, labelTail, h]
  | c :: d :: rest => by
    have ih1 := run_false (d :: rest)
    have ih2 := run_false rest
    rw [run_cons, labelTail_cons_cons]
    by_cases hc : LabelChar c
    · have hj : joins c = false := by
        cases hj : joins c
        · rfl
        · exact absurd hc (joins_not_label c hj)
      simp only [hc, decide_true, ↓reduceIte, ih1, Bool.true_and, hj, Bool.false_and,
        Bool.or_false]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.and_true, Bool.false_and, Bool.false_or]
      cases hj : joins c
      · simp
      · simp only [↓reduceIte, run_true_cons, ih2, Bool.true_and]

theorem label_iff (l : List UInt8) : Label l ↔ l = [] ∨ run true l = true := by
  cases l with
  | nil => simp [Label]
  | cons c r => simp [Label, run_true_cons, run_false]

theorem toNat_u8 (b : U8) : (UInt8.ofNat b.val).toNat = b.val :=
  X509Proofs.Effect.toNat_u8 b

theorem isLabelCharByte_iff (c : UInt8) : isLabelCharByte c ↔ LabelChar c := by
  simp only [isLabelCharByte, LabelChar]
  omega

theorem labelRun_eq_run : ∀ (s : Bool) (l : List UInt8), labelRun s l = run s l
  | _, [] => rfl
  | s, c :: r => by
    simp only [labelRun, run, isLabelCharByte_iff, joins]
    by_cases hc : LabelChar c
    · simp only [hc, decide_true, ↓reduceIte, labelRun_eq_run]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : isJoinByte c = true <;> cases s <;> simp [hj, labelRun_eq_run]

/-- The label's bytes as the spec reads them. -/
def bytes (l : Slice U8) : List UInt8 := sliceBytes l

/-- RFC 7468 section 3 (`label = [ labelchar *( ["-" / SP] labelchar ) ]`,
`labelchar = %x21-2C / %x2E-7E`), section 2 (no consecutive, leading or
trailing spaces or hyphen-minuses): the translated label check accepts a
label exactly when it is an RFC 7468 label. -/
theorem pem_label_rfc (l : Slice U8) :
    x509.valid_label l = ok true ↔ Label (l.val.map fun b => UInt8.ofNat b.val) := by
  rw [valid_label_effect, labelRun_eq_run, label_iff]
  change (ok (if l.val = [] then true else run true (bytes l)) = ok true) ↔
    bytes l = [] ∨ run true (bytes l) = true
  by_cases he : l.val = [] <;> simp [he, bytes, sliceBytes]

/-- A single hyphen-minus, which is no label. -/
def dash : Slice U8 := Slice.from [45#u8] (by scalar_tac)

theorem dash_not_label : ¬ Label (dash.val.map fun b => UInt8.ofNat b.val) := by
  rw [show dash.val = [45#u8] from Slice.from_val _ _]
  decide

end X509CodecPem
