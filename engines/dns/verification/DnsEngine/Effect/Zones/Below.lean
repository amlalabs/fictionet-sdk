import FictionetEngineDns

/-! # `zones::below`, the one place proofs read it

`below x a y b` answers whether the name at `a` in `x` ends in the name at
`b` in `y`: false when it has fewer labels (`zones::labels`), else
`zones::same_name` of the name after skipping (`zones::skip`) the labels it
has in excess. `Below` states both outcomes; `below_effect` is the only proof
that reads the function. -/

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

/-- What `below x a y b` answers. -/
inductive Below (x : Slice Std.U8) (a : Std.Usize) (y : Slice Std.U8) (b : Std.Usize) :
    Bool → Prop
  /-- The name at `a` has fewer labels than the one at `b`. -/
  | fewer {mine theirs : Std.Usize} (labelsX : zones.labels x a = ok mine)
      (labelsY : zones.labels y b = ok theirs) (more : mine.val < theirs.val) : Below x a y b false
  /-- Its last `theirs` labels compared with the name at `b`. -/
  | compare {mine theirs excess start : Std.Usize} {r : Bool} (labelsX : zones.labels x a = ok mine)
      (labelsY : zones.labels y b = ok theirs) (enough : theirs.val ≤ mine.val)
      (diff : excess.val = mine.val - theirs.val) (skip : zones.skip x a excess = ok start)
      (same : zones.same_name x start y b = ok r) : Below x a y b r

/-- The effect lemma of `zones::below`. -/
theorem below_effect (x : Slice Std.U8) (a : Std.Usize) (y : Slice Std.U8) (b : Std.Usize)
    (r : Bool) : zones.below x a y b = ok r ↔ Below x a y b r := by
  unfold zones.below
  constructor
  · intro e
    obtain ⟨mine, lx, e⟩ := bind_eq_ok.mp e
    obtain ⟨theirs, ly, e⟩ := bind_eq_ok.mp e
    by_cases hgt : theirs > mine
    · simp only [hgt, ↓reduceIte, ok.injEq] at e
      subst e
      exact .fewer lx ly (by scalar_tac)
    · simp only [hgt, ↓reduceIte] at e
      obtain ⟨excess, hd, e⟩ := bind_eq_ok.mp e
      obtain ⟨start, hs, e⟩ := bind_eq_ok.mp e
      obtain ⟨hle, hdv⟩ := (sub_iff _ _ _).mp hd
      exact .compare lx ly hle hdv hs e
  · intro w
    cases w with
    | @fewer mine theirs labelsX labelsY more =>
      have hgt : theirs > mine := by scalar_tac
      rw [labelsX, bind_ok, labelsY, bind_ok]
      simp only [hgt, ↓reduceIte]
    | @compare mine theirs _ _ _ labelsX labelsY enough diff skip same =>
      have hgt : ¬ theirs > mine := by scalar_tac
      rw [labelsX, bind_ok, labelsY, bind_ok]
      simp only [hgt, ↓reduceIte]
      rw [(sub_iff _ _ _).mpr ⟨enough, diff⟩, bind_ok, skip, bind_ok, same]

end DnsEffect.Zones
