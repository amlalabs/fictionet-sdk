import FictionetEngineDns

/-! # `zones::same_label`, the one place proofs read it

`same_label x here y there` compares the label at `here` in `x` with the one
at `there` in `y`, both of the length octet `x[here]`: false when either
position or either label runs past its octets, else `case_equal` of the two
labels' octets. `SameLabel` states each outcome; `same_label_effect` is the
only proof that reads the function. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Zones

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

private theorem index_iff (x : Slice Std.U8) (here : Std.Usize) (t : Std.U8) :
    Slice.index_usize x here = ok t ↔ x.val[here.val]? = some t := by
  unfold Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  cases x.val[here.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result Std.U8) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]


private theorem sub_iff (a b r : Std.Usize) : a - b = ok r ↔ b.val ≤ a.val ∧ r.val = a.val - b.val := by
  constructor
  · intro e
    have h := UScalar.sub_equiv a b
    rw [e] at h
    simp at h
    omega
  · rintro ⟨hle, e⟩
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

private theorem range_index (x : Slice Std.U8) (a e : Std.Usize) (h1 : a.val ≤ e.val)
    (h2 : e.val ≤ x.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) x
        { start := a, «end» := e } = ok s ∧ s.val = (x.val.drop a.val).take (e.val - a.val) := by
  have hle1 : a ≤ e := by scalar_tac
  have hle2 : e.val ≤ x.val.length := h2
  refine ⟨Slice.from (List.slice a.val e.val x.val)
    (by simp only [List.slice, List.length_take, List.length_drop]; scalar_tac), ?_, ?_⟩
  · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, hle1, hle2]
  · simp only [Slice.from, Slice.val, List.slice]
    exact Data.ListN.ListN.from_to_inverse

/-- What `same_label x here y there` answers. -/
inductive SameLabel (x : Slice Std.U8) (here : Std.Usize) (y : Slice Std.U8) (there : Std.Usize) :
    Bool → Prop
  /-- `here` is at or past the end of `x`. -/
  | outX (out : x.length ≤ here.val) : SameLabel x here y there false
  /-- `there` is at or past the end of `y`. -/
  | outY (inX : here.val < x.length) (out : y.length ≤ there.val) : SameLabel x here y there false
  /-- The label of `tag` octets runs past the end of `x`. -/
  | longX {tag : Std.U8} (read : x.val[here.val]? = some tag) (inY : there.val < y.length)
      (over : x.length < here.val + 1 + tag.val) : SameLabel x here y there false
  /-- It fits in `x` but runs past the end of `y`. -/
  | longY {tag : Std.U8} (read : x.val[here.val]? = some tag) (inY : there.val < y.length)
      (fitsX : here.val + 1 + tag.val ≤ x.length) (over : y.length < there.val + 1 + tag.val) :
      SameLabel x here y there false
  /-- Both labels fit: `case_equal` of their octets. -/
  | compare {tag : Std.U8} {sx sy : Slice Std.U8} {b : Bool} (read : x.val[here.val]? = some tag)
      (fitsX : here.val + 1 + tag.val ≤ x.length) (fitsY : there.val + 1 + tag.val ≤ y.length)
      (labelX : sx.val = (x.val.drop (here.val + 1)).take tag.val)
      (labelY : sy.val = (y.val.drop (there.val + 1)).take tag.val)
      (equal : fictionet_proto_domain_names.case_equal sx sy = ok b) : SameLabel x here y there b

/-- The effect lemma of `zones::same_label`. -/
theorem same_label_effect (x : Slice Std.U8) (here : Std.Usize) (y : Slice Std.U8)
    (there : Std.Usize) (b : Bool) :
    zones.same_label x here y there = ok b ↔ SameLabel x here y there b := by
  unfold zones.same_label
  by_cases hx : here >= Slice.len x
  · simp only [hx, ↓reduceIte, ok.injEq]
    have hout : x.length ≤ here.val := by scalar_tac
    constructor
    · intro e; subst e; exact .outX hout
    · intro w
      cases w with
      | outX _ => rfl
      | outY inX _ => exact absurd inX (by omega)
      | longX read _ _ => have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
      | longY read _ _ _ => have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
      | compare read _ _ _ _ _ => have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
  simp only [hx, ↓reduceIte]
  have hinX : here.val < x.length := by scalar_tac
  by_cases hy : there >= Slice.len y
  · simp only [hy, ↓reduceIte, ok.injEq]
    have hout : y.length ≤ there.val := by scalar_tac
    constructor
    · intro e; subst e; exact .outY hinX hout
    · intro w
      cases w with
      | outX out => exact absurd out (by omega)
      | outY _ _ => rfl
      | longX _ inY _ => exact absurd inY (by omega)
      | longY _ inY _ _ => exact absurd inY (by omega)
      | compare _ _ fitsY _ _ _ => exfalso; omega
  simp only [hy, ↓reduceIte]
  have hinY : there.val < y.length := by scalar_tac
  have hl : here.val < x.val.length := hinX
  have hread : x.val[here.val]? = some (x.val[here.val]'hl) := List.getElem?_eq_getElem hl
  have hidx : Slice.index_usize x here = ok (x.val[here.val]'hl) := (index_iff x here _).mpr hread
  have hcast : (UScalar.cast .Usize (x.val[here.val]'hl)).val = (x.val[here.val]'hl).val := by
    scalar_tac
  obtain ⟨aU, haU, haUv⟩ := ok_of_spec (UScalar.add_spec (x := here) (y := 1#usize) (by scalar_tac))
  obtain ⟨bU, hbU, hbUv⟩ := ok_of_spec (UScalar.add_spec (x := there) (y := 1#usize) (by scalar_tac))
  simp at haUv hbUv
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len x) (y := aU) (by scalar_tac))
  simp only [hidx, lift, bind_ok, haU, hbU, hi4]
  -- tag of the label at `here`
  generalize htag : x.val[here.val]'hl = tag at hread hcast
  have readEq : ∀ {t : Std.U8}, x.val[here.val]? = some t → t = tag := by
    intro t h; rw [hread, Option.some.injEq] at h; exact h.symm
  by_cases hn1 : UScalar.cast .Usize tag > i4
  · simp only [hn1, ↓reduceIte, ok.injEq]
    have hover : x.length < here.val + 1 + tag.val := by scalar_tac
    constructor
    · intro e; subst e; exact .longX hread hinY hover
    · intro w
      cases w with
      | outX out => exact absurd out (by omega)
      | outY inX out => exact absurd out (by omega)
      | longX _ _ _ => rfl
      | longY read _ fitsX _ => exfalso; rw [readEq read] at fitsX; omega
      | compare read fitsX _ _ _ _ => exfalso; rw [readEq read] at fitsX; omega
  simp only [hn1, ↓reduceIte]
  have hfitsX : here.val + 1 + tag.val ≤ x.length := by scalar_tac
  obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len y) (y := bU) (by scalar_tac))
  simp only [hi6, bind_ok]
  by_cases hn2 : UScalar.cast .Usize tag > i6
  · simp only [hn2, ↓reduceIte, ok.injEq]
    have hover : y.length < there.val + 1 + tag.val := by scalar_tac
    constructor
    · intro e; subst e; exact .longY hread hinY hfitsX hover
    · intro w
      cases w with
      | outX out => exact absurd out (by omega)
      | outY inX out => exact absurd out (by omega)
      | longX read _ over => exfalso; rw [readEq read] at over; omega
      | longY _ _ _ _ => rfl
      | compare read _ fitsY _ _ _ => exfalso; rw [readEq read] at fitsY; omega
  simp only [hn2, ↓reduceIte]
  have hfitsY : there.val + 1 + tag.val ≤ y.length := by scalar_tac
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (UScalar.add_spec (x := aU) (y := UScalar.cast .Usize tag)
    (by scalar_tac))
  obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (UScalar.add_spec (x := bU) (y := UScalar.cast .Usize tag)
    (by scalar_tac))
  simp at hi7v hi8v
  obtain ⟨sx, hsx, hsxv⟩ := range_index x aU i7 (by omega) (by omega)
  obtain ⟨sy, hsy, hsyv⟩ := range_index y bU i8 (by omega) (by omega)
  have hsxv' : sx.val = (x.val.drop (here.val + 1)).take tag.val := by
    rw [hsxv, haUv, show i7.val - (here.val + 1) = tag.val by omega]
  have hsyv' : sy.val = (y.val.drop (there.val + 1)).take tag.val := by
    rw [hsyv, hbUv, show i8.val - (there.val + 1) = tag.val by omega]
  simp only [hi7, hsx, hi8, hsy, bind_ok]
  constructor
  · intro e; exact .compare hread hfitsX hfitsY hsxv' hsyv' e
  · intro w
    cases w with
    | outX out => exact absurd out (by omega)
    | outY inX out => exact absurd out (by omega)
    | longX read _ over => exfalso; rw [readEq read] at over; omega
    | longY read _ _ over => exfalso; rw [readEq read] at over; omega
    | compare read _ _ labelX labelY equal =>
      have ht := readEq read
      subst ht
      have ex := (Slice.eq_iff _ _).mpr (hsxv'.trans labelX.symm)
      have ey := (Slice.eq_iff _ _).mpr (hsyv'.trans labelY.symm)
      rw [ex, ey]; exact equal

end DnsEffect.Zones
