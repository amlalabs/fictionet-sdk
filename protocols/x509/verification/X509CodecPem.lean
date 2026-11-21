import Library
import X509Pem
import FictionetProtoX509.Groups.x509_valid_label_loop

/-!
# The translated PEM label check meets RFC 7468

`x509::valid_label` is what `PemBlock::emitter` checks before it writes a
label into the boundaries. The theorem below says it accepts exactly the
labels of the RFC 7468 section 3 grammar (`X509Spec.Pem.Label`) of at most
64 bytes, the crate's label limit (`MAX_PEM_LABEL`).
-/

open Aeneas Aeneas.Std Result fictionet_proto_x509 X509Spec.Pem

set_option linter.unusedSimpArgs false

namespace X509CodecPem

/-- A hyphen-minus or space, which may join two label characters. -/
def joins (c : UInt8) : Bool := c == 0x2D || c == 0x20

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
  simp only [joins, Bool.or_eq_true, beq_iff_eq] at h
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

theorem toNat_u8 (b : U8) : (UInt8.ofNat b.val).toNat = b.val := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- The Rust label character test is RFC 7468 `labelchar`. -/
theorem character_eq (b : U8) :
    (((b >= 33#u8) && (b <= 126#u8)) && (b != 45#u8)) = decide (LabelChar (UInt8.ofNat b.val)) := by
  have hb : b.val < 256 := by scalar_tac
  have e1 : (33#u8 ≤ b) ↔ 33 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e2 : (b ≤ 126#u8) ↔ b.val ≤ 126 := by constructor <;> intro h <;> scalar_tac
  have e3 : (b = 45#u8) ↔ b.val = 45 :=
    ⟨fun h => by subst h; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, e1, e2, e3,
    LabelChar, toNat_u8]
  omega

/-- The Rust joining character test is RFC 7468's `"-" / SP`. -/
theorem joins_eq (b : U8) :
    ((b = 32#u8) || (b = 45#u8)) = joins (UInt8.ofNat b.val) := by
  have h32 : b = 32#u8 ↔ b.val = 32 :=
    ⟨fun h => by subst h; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  have h45 : b = 45#u8 ↔ b.val = 45 :=
    ⟨fun h => by subst h; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  have u32 : UInt8.ofNat b.val = 32 ↔ b.val = 32 := by
    rw [← UInt8.toNat_inj, toNat_u8]
    exact Iff.rfl
  have u45 : UInt8.ofNat b.val = 45 ↔ b.val = 45 := by
    rw [← UInt8.toNat_inj, toNat_u8]
    exact Iff.rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, joins, beq_iff_eq, h32, h45, u32, u45]
  constructor <;> intro h <;> omega

/-- The label's bytes as the spec reads them. -/
def bytes (l : Slice U8) : List UInt8 := l.val.map fun b => UInt8.ofNat b.val

theorem loop_spec (l : Slice U8) (i : Usize) (s : Bool) (hi : i.val ≤ l.val.length) :
    x509.valid_label_loop i l s =
      ok (if l.val = [] then true else run s ((bytes l).drop i.val)) := by
  generalize hk : l.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i s with
  | _ k ih =>
    rw [x509.valid_label_loop]
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
    by_cases h : i.val < l.val.length
    · rw [List.getElem?_eq_getElem h]
      have hne : l.val ≠ [] := by
        intro e
        simp [e] at h
      have hdrop : (bytes l).drop i.val =
          UInt8.ofNat l.val[i.val].val :: (bytes l).drop (i.val + 1) := by
        have hl : i.val < (bytes l).length := by simp [bytes, h]
        rw [List.drop_eq_getElem_cons hl]
        simp [bytes]
      have hj : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
        have := Library.usize_sat_add_val i 1#usize
        have : l.val.length ≤ Usize.max := Slice.property l
        scalar_tac
      have next (s' : Bool) :
          x509.valid_label_loop (core.num.Usize.saturating_add i 1#usize) l s' =
            ok (run s' ((bytes l).drop (i.val + 1))) := by
        rw [ih (l.val.length - (core.num.Usize.saturating_add i 1#usize).val) (by omega) _ s'
          (by omega) rfl, hj]
        simp [hne]
      simp only [hne, ↓reduceIte, hdrop, character_eq, joins_eq, lift, bind_ok]
      by_cases hc : LabelChar (UInt8.ofNat l.val[i.val].val)
      · simp only [hc, decide_true, ↓reduceIte, decide_false, not_true_eq_false, next, run]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, run]
        cases hjn : joins (UInt8.ofNat l.val[i.val].val) <;> cases s <;>
          simp [hjn, next]
    · have hz : i.val = l.val.length := by omega
      have hd : (bytes l).drop i.val = [] := by simp [bytes, hz]
      simp only [List.getElem?_eq_none (by omega : l.val.length ≤ i.val), hd, run,
        core.slice.Slice.is_empty, Slice.length, bind_ok]
      by_cases he : l.val = [] <;> simp [he]

/-- RFC 7468 section 3 (`label = [ labelchar *( ["-" / SP] labelchar ) ]`,
`labelchar = %x21-2C / %x2E-7E`), section 2 (no consecutive, leading or
trailing spaces or hyphen-minuses): the translated label check accepts a
label exactly when it is an RFC 7468 label of at most 64 bytes, the crate's
label limit. -/
theorem pem_label_rfc (l : Slice U8) :
    x509.valid_label l = ok true ↔
      l.val.length ≤ 64 ∧ Label (l.val.map fun b => UInt8.ofNat b.val) := by
  simp only [x509.valid_label, x509.MAX_PEM_LABEL]
  by_cases hlen : l.val.length ≤ 64
  · have hn : ¬ Slice.len l > 64#usize := by scalar_tac
    simp only [hn, ↓reduceIte, loop_spec l 0#usize true (by simp), hlen, true_and, label_iff]
    change _ ↔ bytes l = [] ∨ run true (bytes l) = true
    by_cases he : l.val = [] <;> simp [he, bytes]
  · have hn : Slice.len l > 64#usize := by scalar_tac
    simp [hn, hlen]

/-- A single hyphen-minus, which is no label. -/
def dash : Slice U8 := Slice.from [45#u8] (by scalar_tac)

theorem dash_not_label : ¬ Label (dash.val.map fun b => UInt8.ofNat b.val) := by
  rw [show dash.val = [45#u8] from Slice.from_val _ _]
  decide

end X509CodecPem
