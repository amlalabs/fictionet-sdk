import FictionetEngineDns

/-! # `names::Name::valid` and `names::valid_from`, the one place proofs read them

`valid_from wire len start` reads the octets `wire[start..len]` as a
sequence of labels in wire form: each label is a length octet (1 to 63)
followed by that many octets, and the sequence ends with a zero octet that
is the last octet before `len` (RFC 1035 3.1). Its value is
`nameLabelsValid` of those octets. `Name::valid` is `valid_from` over the
whole name (`nameValid`). `valid_from_eq` and `name_valid_eq` are the only
proofs that unfold these functions or name their loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Names

/-- Whether octets are a sequence of labels in wire form ending with the
zero octet as their last octet: a zero octet ends the name (and must be
last), a length over 63 is refused, and any other length skips that label. -/
def nameLabelsValid : List U8 → Bool
  | [] => false
  | t :: rest =>
    if t.val = 0 then rest.isEmpty
    else if 63 < t.val then false
    else nameLabelsValid (rest.drop t.val)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem nameLabelsValid_nil : nameLabelsValid [] = false := by
  rw [nameLabelsValid]

theorem nameLabelsValid_cons (t : U8) (rest : List U8) :
    nameLabelsValid (t :: rest) =
      if t.val = 0 then rest.isEmpty
      else if 63 < t.val then false
      else nameLabelsValid (rest.drop t.val) := by
  rw [nameLabelsValid]

/-- Whether a name's octets are a valid name in wire form. -/
def nameValid (n : names.Name) : Bool := nameLabelsValid (n.wire.val.take n.len.val)

private theorem name_valid_index (wire : Array U8 255#usize) (i : Usize) (h : i.val < 255) :
    Array.index_usize wire i = ok (wire.val[i.val]'(by rw [wire.property]; exact h)) := by
  simp [Array.index_usize, Slice.index_usize,
    List.getElem?_eq_getElem (by rw [wire.property]; exact h : i.val < wire.val.length)]

private theorem name_valid_add (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  have hs := UScalar.add_spec (x := a) (y := b) (by scalar_tac)
  revert hs
  cases a + b <;> simp_all

/-- The loop of `valid_from`: from `at_`, it reads the labels of
`wire[at_..len]`. -/
private theorem name_valid_from_loop_eq (wire : Array U8 255#usize) (len : Usize)
    (hlen : len.val ≤ 255) :
    ∀ (k : Nat) (at_ : Usize), len.val - at_.val = k →
      names.valid_from_loop wire len at_ =
        ok (nameLabelsValid ((wire.val.take len.val).drop at_.val)) := by
  have hw : wire.val.length = 255 := wire.property
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
  intro at_ hk
  by_cases hlt : at_ < len
  · have hlt' : at_.val < len.val := by scalar_tac
    have hat : at_.val < (wire.val.take len.val).length := by rw [List.length_take]; omega
    have hidx := name_valid_index wire at_ (by omega)
    rw [List.drop_eq_getElem_cons hat, List.getElem_take, nameLabelsValid_cons]
    have htv : (UScalar.cast .Usize (wire.val[at_.val]'(by omega))).val =
        (wire.val[at_.val]'(by omega)).val := by scalar_tac
    by_cases hz : (wire.val[at_.val]'(by omega)).val = 0
    · have hcast : UScalar.cast .Usize (wire.val[at_.val]'(by omega)) = 0#usize :=
        UScalar.eq_of_val_eq (by rw [htv, hz]; rfl)
      obtain ⟨at1, hat1, hat1v⟩ := name_valid_add at_ 1#usize (by scalar_tac)
      have hend : (at1 = len) ↔ ((wire.val.take len.val).drop (at_.val + 1)).isEmpty = true := by
        rw [List.isEmpty_iff, List.drop_eq_nil_iff, List.length_take]
        constructor
        · intro h; rw [← h]; simp at hat1v; omega
        · intro h; apply UScalar.eq_of_val_eq; simp at hat1v; omega
      unfold names.valid_from_loop
      simp only [hlt, ↓reduceIte, hidx, lift, bind_ok, hcast, hat1, hz]
      congr 1
      cases hb : ((wire.val.take len.val).drop (at_.val + 1)).isEmpty
      · exact decide_eq_false (fun h => by rw [hend.mp h] at hb; cases hb)
      · exact decide_eq_true (hend.mpr hb)
    · have hcast : ¬ UScalar.cast .Usize (wire.val[at_.val]'(by omega)) = 0#usize := by
        intro h; apply hz; rw [← htv, h]; rfl
      by_cases hbig : 63 < (wire.val[at_.val]'(by omega)).val
      · have hgt : UScalar.cast .Usize (wire.val[at_.val]'(by omega)) > 63#usize := by
          scalar_tac
        unfold names.valid_from_loop
        simp only [hlt, ↓reduceIte, hidx, lift, bind_ok, hcast, hgt, hz, hbig]
      · have hgt : ¬ UScalar.cast .Usize (wire.val[at_.val]'(by omega)) > 63#usize := by
          scalar_tac
        obtain ⟨i1, hi1, hi1v⟩ := name_valid_add
          (UScalar.cast .Usize (wire.val[at_.val]'(by omega))) 1#usize (by scalar_tac)
        obtain ⟨at1, hat1, hat1v⟩ := name_valid_add at_ i1 (by scalar_tac)
        have hsum : at1.val = at_.val + 1 + (wire.val[at_.val]'(by omega)).val := by
          simp at hi1v; omega
        have hnext := ih (len.val - at1.val) (by omega) at1 rfl
        unfold names.valid_from_loop
        simp only [hlt, ↓reduceIte, hidx, lift, bind_ok, hcast, hgt, hz, hbig, hi1, hat1, hnext,
          List.drop_drop]
        rw [hsum]
  · have hge : len.val ≤ at_.val := by scalar_tac
    have hnil : (wire.val.take len.val).drop at_.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    unfold names.valid_from_loop
    simp only [hlt, ↓reduceIte, hnil, nameLabelsValid_nil]

/-- The effect lemma of `names::valid_from` (a name of at most 255 octets). -/
theorem valid_from_eq (wire : Array U8 255#usize) (len start : Usize)
    (hlen : len.val ≤ 255) :
    names.valid_from wire len start =
      ok (nameLabelsValid ((wire.val.take len.val).drop start.val)) :=
  name_valid_from_loop_eq wire len hlen _ start rfl

/-- The effect lemma of `names::Name::valid`. -/
theorem name_valid_eq (n : names.Name) : names.Name.valid n = ok (nameValid n) := by
  have hlen : (UScalar.cast .Usize n.len).val = n.len.val := by scalar_tac
  unfold names.Name.valid
  simp only [lift, bind_ok]
  rw [valid_from_eq n.wire (UScalar.cast .Usize n.len) 0#usize (by rw [hlen]; scalar_tac)]
  simp [nameValid, hlen]

end DnsEffect.Names
