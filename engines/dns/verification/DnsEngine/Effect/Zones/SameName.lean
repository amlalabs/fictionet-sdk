import FictionetEngineDns

/-! # `zones::same_name`, the one place proofs read it

`same_name x a y b` walks the names at `a` in `x` and at `b` in `y` side by
side: the same length octets, each label equal by `zones::same_label`, until
both reach the root octet. `SameName x y here there r` is that walk;
`same_name_effect` is the only proof that reads the loop. -/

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


/-- The walk of `same_name` from `here` in `x` and `there` in `y`. -/
inductive SameName (x y : Slice Std.U8) : Std.Usize → Std.Usize → Bool → Prop
  /-- `here` is at or past the end of `x`. -/
  | outX {here there : Std.Usize} (out : x.length ≤ here.val) : SameName x y here there false
  /-- `there` is at or past the end of `y`. -/
  | outY {here there : Std.Usize} {tag : Std.U8} (read : x.val[here.val]? = some tag)
      (out : y.length ≤ there.val) : SameName x y here there false
  /-- The length octets differ. -/
  | differ {here there : Std.Usize} {tag other : Std.U8} (read : x.val[here.val]? = some tag)
      (readY : y.val[there.val]? = some other) (ne : other ≠ tag) : SameName x y here there false
  /-- Both at a root octet: the same name. -/
  | root {here there : Std.Usize} (read : x.val[here.val]? = some 0#u8)
      (readY : y.val[there.val]? = some 0#u8) : SameName x y here there true
  /-- Labels of the same length that `same_label` finds different. -/
  | labelDiffer {here there : Std.Usize} {tag : Std.U8} (read : x.val[here.val]? = some tag)
      (readY : y.val[there.val]? = some tag) (nonzero : tag ≠ 0#u8)
      (label : zones.same_label x here y there = ok false) : SameName x y here there false
  /-- Equal labels: the walk goes on after both. -/
  | label {here there next next' : Std.Usize} {tag : Std.U8} {r : Bool}
      (read : x.val[here.val]? = some tag) (readY : y.val[there.val]? = some tag)
      (nonzero : tag ≠ 0#u8) (label : zones.same_label x here y there = ok true)
      (skipX : next.val = here.val + tag.val + 1) (skipY : next'.val = there.val + tag.val + 1)
      (rest : SameName x y next next' r) : SameName x y here there r

private theorem loop_iff (x y : Slice Std.U8) :
    ∀ (n : Nat) (here : Std.Usize), x.length - here.val = n →
      ∀ there r, zones.same_name_loop x y here there = ok r ↔ SameName x y here there r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro here hn there r
  unfold zones.same_name_loop
  by_cases hlt : here < Slice.len x
  · have hl : here.val < x.val.length := by scalar_tac
    have hread : x.val[here.val]? = some (x.val[here.val]'hl) := List.getElem?_eq_getElem hl
    have hidx : Slice.index_usize x here = ok (x.val[here.val]'hl) := (index_iff x here _).mpr hread
    simp only [hlt, ↓reduceIte, hidx, bind_ok]
    generalize x.val[here.val]'hl = tag at hread
    have readEq : ∀ {t : Std.U8}, x.val[here.val]? = some t → t = tag := by
      intro t h; rw [hread, Option.some.injEq] at h; exact h.symm
    by_cases hy : there >= Slice.len y
    · simp only [hy, ↓reduceIte, ok.injEq]
      have hout : y.length ≤ there.val := by scalar_tac
      constructor
      · intro e; subst e; exact .outY hread hout
      · intro w
        cases w with
        | outX out => exact absurd out (by scalar_tac)
        | outY _ _ => rfl
        | differ _ readY _ => have := (List.getElem?_eq_some_iff.mp readY).1; scalar_tac
        | root _ readY => have := (List.getElem?_eq_some_iff.mp readY).1; scalar_tac
        | labelDiffer _ readY _ _ => have := (List.getElem?_eq_some_iff.mp readY).1; scalar_tac
        | label _ readY _ _ _ _ _ => have := (List.getElem?_eq_some_iff.mp readY).1; scalar_tac
    simp only [hy, ↓reduceIte]
    have hly : there.val < y.val.length := by scalar_tac
    have hreadY : y.val[there.val]? = some (y.val[there.val]'hly) := List.getElem?_eq_getElem hly
    have hidxY : Slice.index_usize y there = ok (y.val[there.val]'hly) :=
      (index_iff y there _).mpr hreadY
    simp only [hidxY, bind_ok]
    generalize y.val[there.val]'hly = other at hreadY
    have readYEq : ∀ {t : Std.U8}, y.val[there.val]? = some t → t = other := by
      intro t h; rw [hreadY, Option.some.injEq] at h; exact h.symm
    by_cases hne : other = tag
    · subst hne
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : other = 0#u8
      · subst h0
        simp only [↓reduceIte, ok.injEq]
        constructor
        · intro e; subst e; exact .root hread hreadY
        · intro w
          cases w with
          | outX out => exact absurd out (by scalar_tac)
          | outY _ out => exact absurd out (by scalar_tac)
          | differ read readY ne =>
            exact absurd ((readYEq readY).trans (readEq read).symm) ne
          | root _ _ => rfl
          | labelDiffer read _ nonzero _ => exact absurd (readEq read) nonzero
          | label read _ nonzero _ _ _ _ => exact absurd (readEq read) nonzero
      · simp only [h0, ↓reduceIte]
        have hcast : (UScalar.cast .Usize other).val = other.val := by scalar_tac
        constructor
        · intro e
          obtain ⟨b, hb, e⟩ := bind_eq_ok.mp e
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at e
            subst e; exact .labelDiffer hread hreadY h0 hb
          | true =>
            simp only [↓reduceIte, lift, bind_ok] at e
            obtain ⟨i4, hi4, e⟩ := bind_eq_ok.mp e
            obtain ⟨next, hnext, e⟩ := bind_eq_ok.mp e
            obtain ⟨i6, hi6, e⟩ := bind_eq_ok.mp e
            obtain ⟨next', hnext', e⟩ := bind_eq_ok.mp e
            have h4 := (add_iff _ _ _).mp hi4
            have hn := (add_iff _ _ _).mp hnext
            have h6 := (add_iff _ _ _).mp hi6
            have hn' := (add_iff _ _ _).mp hnext'
            simp at h4 h6
            exact .label hread hreadY h0 hb (by omega) (by omega)
              ((ih (x.length - next.val) (by scalar_tac) next rfl next' r).mp e)
        · intro w
          cases w with
          | outX out => exact absurd out (by scalar_tac)
          | outY _ out => exact absurd out (by scalar_tac)
          | differ read readY ne =>
            exact absurd ((readYEq readY).trans (readEq read).symm) ne
          | root read _ => exact absurd (readEq read).symm h0
          | labelDiffer _ _ _ label =>
            rw [label, bind_ok]; rfl
          | @label _ _ next next' tag _ read _ _ label skipX skipY rest =>
            rw [readEq read] at skipX skipY
            rw [label, bind_ok]
            simp only [↓reduceIte, lift, bind_ok]
            obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec
              (x := UScalar.cast .Usize other) (y := 1#usize) (by scalar_tac))
            simp at hi4v
            rw [bind_eq_ok]; refine ⟨i4, hi4, ?_⟩
            rw [bind_eq_ok]; refine ⟨next, (add_iff _ _ _).mpr (by omega), ?_⟩
            rw [bind_eq_ok]; refine ⟨i4, hi4, ?_⟩
            rw [bind_eq_ok]; refine ⟨next', (add_iff _ _ _).mpr (by omega), ?_⟩
            exact (ih (x.length - next.val) (by scalar_tac) next rfl next' r).mpr rest
    · have hbne : (other != tag) = true := by simp [bne, hne]
      simp only [hbne, ↓reduceIte, ok.injEq]
      constructor
      · intro e; subst e; exact .differ hread hreadY hne
      · intro w
        cases w with
        | outX out => exact absurd out (by scalar_tac)
        | outY _ out => exact absurd out (by scalar_tac)
        | differ _ _ _ => rfl
        | root read readY => exact absurd ((readYEq readY).symm.trans (readEq read)) hne
        | labelDiffer read readY _ _ => exact absurd ((readYEq readY).symm.trans (readEq read)) hne
        | label read readY _ _ _ _ _ => exact absurd ((readYEq readY).symm.trans (readEq read)) hne
  · simp only [hlt, ↓reduceIte, ok.injEq]
    have hout : x.length ≤ here.val := by scalar_tac
    constructor
    · intro e; subst e; exact .outX hout
    · intro w
      cases w with
      | outX _ => rfl
      | outY read _ => have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
      | differ read _ _ => have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
      | root read _ => have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
      | labelDiffer read _ _ _ => have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
      | label read _ _ _ _ _ _ => have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac

/-- The effect lemma of `zones::same_name`: it answers `r` exactly when the
walk from `a` in `x` and `b` in `y` does. -/
theorem same_name_effect (x : Slice Std.U8) (a : Std.Usize) (y : Slice Std.U8) (b : Std.Usize)
    (r : Bool) : zones.same_name x a y b = ok r ↔ SameName x y a b r :=
  loop_iff x y _ a rfl b r

end DnsEffect.Zones
